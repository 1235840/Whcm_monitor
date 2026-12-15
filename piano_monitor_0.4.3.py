"""
Piano room monitor (新校区琴房) - auto tabs, auto setup, staggered checks, auto time shift.

What it does:
  * Paste the booking link -> it opens 5 tabs for you.
  * On every tab it sets, in this order: 预计使用时段 = 2 hours long
    (e.g. 10:00-11:00 -> 10:00-12:00), then 预约时长 = 2小时, then 预约琴型 = 公用琴房.
  * Checks are staggered: a new check starts on the next tab every
    (check time / number of tabs) seconds.
  * Each check: click 自动分配查询 -> read 剩余可用数
      - remaining == TARGET (exactly): click 开始自动分配 and stop everything
      - otherwise: click 关闭
  * If the page says "预计开始时间不能小于当前日期", that tab opens the time
    picker and moves start and end time 5 minutes forward, then carries on.

Run (Mac):
  python3 piano_monitor.py
It opens its own Chrome window (close your normal Chrome first). The first time,
log in to the school site in that window; the login is remembered next time.
"""

import asyncio
import contextlib
import contextvars
import json
import os
import re
import subprocess
import sys
import threading
import time
import traceback
from datetime import datetime, timedelta

from playwright.async_api import async_playwright

# ====== texts on the page (change only if the wording changes) ======
FIND_BUTTON = "text=自动分配查询"
CLOSE_BUTTON = "text=关闭"
BOOK_BUTTON = "text=开始自动分配"
REMAINING_LABEL = "剩余可用数"
EXPIRED_TEXT = "预计开始时间不能小于当前日期"
TIME_FIELD = "text=预计使用时段"
PICKER_TITLE = "请选择预计使用时段"
PICKER_OK = "text=确定"
PICKER_CANCEL = "text=取消"
LABEL_TIME = "预计使用时段"
LABEL_DURATION = "预约时长"
LABEL_TYPE = "预约琴型"
LATEST_END = "22:00"         # a booking must end by this time
DURATION_OPTIONS = [2, 1.5, 1, 0.5]   # hours, longest first (the options of 预约时长)
SETUP_BUFFER_SECONDS = 60    # setting up takes a while, so start slots a little in the future
WANT_TYPE = "公用琴房"
SHIFT_MINUTES = 5
SHIFT_LEAD_SECONDS = 10      # start moving a tab's time this many seconds BEFORE its start time
DEFAULT_TABS = 5
PROFILE_DIR = os.path.expanduser("~/piano-chrome-profile")             # Google Chrome: keeps your login
PROFILE_DIR_CHROMIUM = os.path.expanduser("~/piano-chromium-profile")  # built-in browser: keeps your login
VERSION = "0.4.3"
MAX_ROOM_RETRIES = 6          # wrong room this many times in a row -> cancel and pause
SETTINGS_FILE = os.path.expanduser("~/.piano-monitor/settings.json")   # your answers, remembered for next time
PEAK_AUTO_ZEROS = 2          # remaining number 0 this many times in a row -> peak mode is switched on by itself
PEAK_AUTO_OFF_AT = 10        # peak mode that was switched on by itself ends when this many rooms (or more) are free
DEFAULT_FLOOR = "18"         # you only want rooms on this floor (rooms 1800-1899)
ROOM_DIGITS = 4              # room numbers like 1841
CONFIRM_SECONDS = 60         # time you have to confirm a room that is on your floor but has a higher number
RELEASE_STEP = 5             # peak mode: rooms are released every 5 minutes (at :00, :05, ...)
RELEASE_WINDOW_SECONDS = 120   # peak mode: check for this long after each release (15:05 -> 15:07)
RELEASE_EARLY_SECONDS = 3    # peak mode: start checking this many seconds before the release
PEAK_PRESHIFT_SECONDS = 150  # peak mode: change the tabs' start times this long BEFORE a release (15:22:30 for 15:25),
                             # so that no tab has to change its time while the release window is open
ROOM_WAIT_SECONDS = 45       # how long to wait for the room number in the notification (the site can be slow)
CHECK_TIMEOUT_SECONDS = 60   # how long a check waits for the site's answer before it gives up (be patient)
FIRST_GUESS_CYCLE = 5.0      # seconds; only used until the first check has been measured
BOOST_MAX_GAP = 0.8          # boost: the gap between the starts of two checks is never longer than this
BOOST_MIN_GAP = 0.1          # boost: ... and never shorter than this
PICKER_PARALLEL = 5          # how many tabs are set up / changed at the same time (1 = one after the other)
ROLLING_CHECKS = 10          # boost: the interval is calculated from the average of the last 10 checks
MIN_STEP = 0.05              # (not used any more)
# Checking speed. Three speeds:
#   slow  : ONE tab, one check every SLOW_INTERVAL seconds
#   normal: ONE tab after another (no pause)
#   boost : ALL tabs, staggered
# In AUTO mode the tool picks the speed from the distance to your target AND from how fast the
# remaining number has been falling (a quickly falling number needs fast checks earlier).
SLOW_MARGIN = 10             # auto: less than target + 10 away -> at least normal
BOOST_MARGIN = 5             # auto: less than target + 5  away -> boost
AUTO_SEQ_ETA = 180           # auto: target reached in under 3 minutes (at the current speed of falling) -> normal
AUTO_BOOST_ETA = 45          # auto: target reached in under 45 seconds -> boost
RATE_WINDOW = 180            # seconds of readings used to measure how fast the number falls
MODE_MIN_SECONDS = 30        # auto: stay at least this long in a faster speed before slowing down
SLOW_INTERVAL = 60           # seconds between two checks in the slow speed
# =====================================================================

TIME_PATTERN = r"^(\d{2}|:)$"
DURATION_PATTERN = r"^([\d.]+\s*(小时)?|小时)$"
TYPE_PATTERN = r".+"

MODES = ["click", "locator", "scrolltop", "jsevents", "mouse", "touch", "wheel"]   # ways of moving a picker wheel
WORKING_MODE = None                            # remembered once one works
DEBUG_PICKER = False                           # prints what the picker code sees (setup only)
PICKER_LOCK = None                             # created in main()

# Lists the options of the open picker (position, text, orange = currently selected).
GATHER_JS = r"""
([title, pattern, visibleOnly]) => {
  const re = new RegExp(pattern);
  document.querySelectorAll('[data-pm]').forEach(x => x.removeAttribute('data-pm'));
  const leaves = [...document.querySelectorAll('body *')].filter(e =>
    e.children.length === 0 && (e.textContent || '').trim() !== '');
  const titles = leaves.filter(e => (e.textContent || '').trim().includes(title));
  if (!titles.length) return null;
  const titleEl = titles[titles.length - 1];
  let root = titleEl;
  while (root && root !== document.body) {
    const t = root.textContent || '';
    if (t.includes('取消') && t.includes('确定') && root.getBoundingClientRect().height > 200) break;
    root = root.parentElement;
  }
  if (!root) root = document.body;
  const ty = titleEl.getBoundingClientRect().bottom;
  const out = [];
  for (const e of leaves) {
    if (!root.contains(e)) continue;
    const text = (e.textContent || '').trim();
    if (text === '取消' || text === '确定') continue;
    if (!re.test(text)) continue;
    const r = e.getBoundingClientRect();
    if (r.width === 0 || r.height === 0 || r.top <= ty) continue;
    if (visibleOnly) {
      const top = document.elementFromPoint(r.left + r.width / 2, r.top + r.height / 2);
      if (!top || !(e.contains(top) || top.contains(e))) continue;
    }
    const c = (getComputedStyle(e).color.match(/\d+/g) || [0, 0, 0]).map(Number);
    const orange = c[0] > 170 && c[1] > 60 && c[1] < 175 && c[2] < 115 && (c[0] - c[2]) > 90;
    const id = out.length;
    e.setAttribute('data-pm', String(id));
    out.push({id: id, t: text, x: r.left + r.width / 2, y: r.top + r.height / 2, h: r.height, orange: orange});
  }
  return out;
}
"""


# Scrolls the wheel's scrollable container so option `id` sits on the highlighted row (if it scrolls).
SCROLL_JS = r"""
(arg) => {
  const el = document.querySelector('[data-pm="' + arg.id + '"]');
  if (!el) return 'no-element';
  let c = el.parentElement;
  while (c && c !== document.body) {
    const oy = getComputedStyle(c).overflowY;
    if (c.scrollHeight > c.clientHeight + 4 && (oy === 'auto' || oy === 'scroll' || oy === 'hidden')) break;
    c = c.parentElement;
  }
  if (!c || c === document.body) return 'no-scroll-container';
  const r = el.getBoundingClientRect();
  const delta = (r.top + r.height / 2) - arg.ys;
  c.scrollTop += delta;
  c.dispatchEvent(new Event('scroll', {bubbles: true}));
  return 'scrolled ' + Math.round(delta);
}
"""

# Sends a full mouse/pointer click sequence to option `id` (works even if it is off screen).
EVENT_JS = r"""
(id) => {
  const el = document.querySelector('[data-pm="' + id + '"]');
  if (!el) return 'no-element';
  const r = el.getBoundingClientRect();
  const o = {bubbles: true, cancelable: true, view: window,
             clientX: r.left + r.width / 2, clientY: r.top + r.height / 2};
  for (const t of ['pointerdown', 'mousedown', 'pointerup', 'mouseup', 'click']) {
    const E = t.startsWith('pointer') && window.PointerEvent ? PointerEvent : MouseEvent;
    el.dispatchEvent(new E(t, o));
  }
  return 'sent';
}
"""


NOTIFY = {"bark": "", "bark_server": "https://api.day.app", "ntfy": "", "last": {}}


def parse_notify(raw):
    """What you typed for the iPhone notification -> (Bark key, ntfy topic).
    'abc123' or the whole Bark link 'https://api.day.app/abc123/...' -> Bark key;  'ntfy:mytopic' -> ntfy topic."""
    raw = raw.strip()
    if not raw:
        return "", ""
    if raw.lower().startswith("ntfy:"):
        return "", raw[5:].strip()
    m = re.search(r"api\.day\.app/([^/\s?]+)", raw)
    return (m.group(1) if m else raw), ""


def _send_notification(title, body, level):
    import urllib.parse
    import urllib.request
    try:
        if NOTIFY["bark"]:                                   # Bark: the iPhone app (App Store, free)
            q = lambda text: urllib.parse.quote(text, safe="")
            lv = "timeSensitive" if level == "critical" else level
            extra = "&call=1" if level == "critical" else ""    # call=1: the ringtone repeats
            url = (f"{NOTIFY['bark_server']}/{q(NOTIFY['bark'])}/{q(title)}/{q(body)}"
                   f"?level={lv}&sound=alarm&group=piano{extra}")
            urllib.request.urlopen(url, timeout=8).read()
    except Exception as e:
        print(f"(the Bark notification could not be sent: {str(e)[:80]})")
    try:
        if NOTIFY["ntfy"]:                                   # ntfy: another free iPhone app
            data = json.dumps({"topic": NOTIFY["ntfy"], "title": title, "message": body,
                               "priority": 3 if level == "passive" else 5,
                               "tags": ["musical_keyboard"]}).encode("utf-8")
            req = urllib.request.Request("https://ntfy.sh/", data=data,
                                         headers={"Content-Type": "application/json"})
            urllib.request.urlopen(req, timeout=8).read()
    except Exception as e:
        print(f"(the ntfy notification could not be sent: {str(e)[:80]})")


def notify(title, body="", level="timeSensitive"):
    """Push a message to the iPhone. levels: passive (quiet), timeSensitive, critical (rings repeatedly).
    Never blocks and never raises; the same message is not sent twice within 20 seconds."""
    if not (NOTIFY["bark"] or NOTIFY["ntfy"]):
        return
    key = (title, body)
    now = time.monotonic()
    if now - NOTIFY["last"].get(key, -1e9) < 20:
        return
    NOTIFY["last"][key] = now
    threading.Thread(target=_send_notification, args=(title, body, level), daemon=True).start()


def alert(title=None, body="", level="timeSensitive"):
    """A sound on the Mac - and, if a title is given, a message on the iPhone."""
    if os.system("afplay /System/Library/Sounds/Glass.aiff >/dev/null 2>&1") != 0:
        print("\a\a\a")
    if title:
        notify(title, body, level)


def add_minutes(hhmm, minutes):
    h, m = map(int, hhmm.split(":"))
    total = (h * 60 + m + minutes) % (24 * 60)
    return f"{total // 60:02d}:{total % 60:02d}"


def median(values):
    v = sorted(values)
    return v[len(v) // 2]


def to_min(hhmm):
    h, m = map(int, hhmm.split(":"))
    return h * 60 + m


def from_min(total):
    total %= 24 * 60
    return f"{total // 60:02d}:{total % 60:02d}"


LATEST_END_MIN = to_min(LATEST_END)
LAST_START_MIN = LATEST_END_MIN - int(round(min(DURATION_OPTIONS) * 60))     # 21:30


def next_slot_start(dt):
    """The next 5-minute mark strictly after `dt`  (20:00 -> 20:05, 20:32 -> 20:35)."""
    return from_min((dt.hour * 60 + dt.minute) // 5 * 5 + 5)


def plan_for_start(start):
    """(start, end, duration text) with the LONGEST duration that still ends by 22:00,
    e.g. 20:05 -> 21:35 (1.5小时), 20:35 -> 21:35 (1小时), 21:05 -> 21:35 (0.5小时).
    None if not even the shortest duration fits."""
    s0 = to_min(start)
    for d in DURATION_OPTIONS:
        minutes = int(round(d * 60))
        if s0 + minutes <= LATEST_END_MIN:
            return start, from_min(s0 + minutes), f"{d:g}"
    return None


def parse_clock(text):
    """'15:30', '1530', '15.30', '15：30' -> '15:30'  (None if it is not a time)."""
    t = text.strip().replace("：", ":").replace(".", ":")
    if re.fullmatch(r"\d{1,2}:\d{2}", t):
        h, m = t.split(":")
    elif re.fullmatch(r"\d{3,4}", t):
        h, m = t[:-2], t[-2:]
    else:
        return None
    h, m = int(h), int(m)
    if not (0 <= h < 24 and 0 <= m < 60):
        return None
    return f"{h:02d}:{m:02d}"


def check_start_choice(text, now):
    """Check a start time typed by the user. Returns (start, None) or (None, reason)."""
    start = parse_clock(text)
    if start is None:
        return None, "Please type a time like 15:30."
    if to_min(start) % 5 != 0:
        return None, "The minutes must be a multiple of 5 (for example 15:30)."
    earliest = next_slot_start(now + timedelta(seconds=SETUP_BUFFER_SECONDS))
    if to_min(start) < to_min(earliest):
        return None, f"That is too early - the earliest possible start is {earliest}."
    if plan_for_start(start) is None:
        return None, f"That is too late - the last possible start is {from_min(LAST_START_MIN)}."
    return start, None


def as_number(text):
    m = re.match(r"\d+(\.\d+)?", text.strip())
    return float(m.group()) if m else None


class Superseded(BaseException):
    """You typed a NEW start time while tabs were still being set up for the old one: the old work stops
    at once. (A BaseException on purpose, so that the many 'except Exception' blocks cannot swallow it.)"""


START_EPOCH = {"n": 0}                       # +1 every time you type a new start time
JOB_EPOCH = contextvars.ContextVar("job_epoch", default=None)
PICKER_STATE = {"serial": False, "fast_failures": 0}
SERIAL_LOCK = None                           # created in main()
OPEN_BEST = {}                               # which way of opening a picker worked (the slow ways are not tried again)


def checkpoint():
    """Called all the time during tab set-up: stops the work (Superseded) if a new start time was typed."""
    epoch = JOB_EPOCH.get()
    if epoch is not None and epoch != START_EPOCH["n"]:
        raise Superseded()


async def nap(seconds):
    """Sleep - but stop at once if a new start time has been typed."""
    end = time.monotonic() + seconds
    while True:
        checkpoint()
        left = end - time.monotonic()
        if left <= 0:
            return
        await asyncio.sleep(min(0.08, left))


async def wait_until(condition, timeout, step=0.08):
    """Poll an async condition until it is true or `timeout` seconds have passed (True/False).
    Much faster than a fixed sleep: it goes on the moment the page is ready."""
    end = time.monotonic() + timeout
    while True:
        checkpoint()
        if await condition():
            return True
        if time.monotonic() >= end:
            return False
        await asyncio.sleep(step)


@contextlib.asynccontextmanager
async def picker_access(serial):
    """Several tabs may use their pickers at the same time (fast). In careful mode only one at a time."""
    async with PICKER_LOCK:
        if serial:
            async with SERIAL_LOCK:
                yield
        else:
            yield


def note_fast_failure():
    """A tab needed the careful way after the fast way failed. Twice -> careful mode for everything."""
    PICKER_STATE["fast_failures"] += 1
    if PICKER_STATE["fast_failures"] >= 2 and not PICKER_STATE["serial"]:
        PICKER_STATE["serial"] = True
        print("   (changing several tabs at the same time is not reliable here - from now on one tab after the other)")


async def run_tab_jobs(jobs, epoch):
    """jobs: [(tab_no, page, async function)]. Runs up to PICKER_PARALLEL at the same time (one at a time in
    careful mode). A job stops at once when a new start time is typed. Returns the tabs that were stopped."""
    sem = asyncio.Semaphore(1 if PICKER_STATE["serial"] else PICKER_PARALLEL)
    stopped = []

    async def one(n, pg, fn):
        async with sem:
            JOB_EPOCH.set(epoch)                 # (this task has its own copy of the variable)
            try:
                checkpoint()
                await fn()
            except Superseded:
                JOB_EPOCH.set(None)
                await close_picker_if_open(pg)
                stopped.append(n)

    await asyncio.gather(*(one(n, pg, fn) for n, pg, fn in jobs))
    return stopped


async def close_picker_if_open(page):
    """Close a picker that is still open (when work is stopped half-way)."""
    try:
        if await page.locator(f"{PICKER_OK} >> visible=true").count() > 0:
            await page.locator(PICKER_CANCEL).last.click(timeout=1500)
            await asyncio.sleep(0.15)
    except Exception:
        pass


async def wheel_rest(page, title, pattern, visible_only):
    """After a click on a wheel: wait only until the wheels have stopped moving (two equal snapshots in a row)."""
    await nap(0.1)
    last = None
    end = time.monotonic() + 0.9
    while time.monotonic() < end:
        items = await page.evaluate(GATHER_JS, [title, pattern, visible_only]) or []
        sig = tuple((i["t"], round(i["y"]), i["orange"]) for i in items)
        if sig == last:
            return
        last = sig
        await nap(0.08)


async def dump_html(page, tab_no):
    name = f"debug_tab{tab_no}.html"
    with open(name, "w", encoding="utf-8") as f:
        f.write(await page.content())
    print(f"tab {tab_no}: saved {name} (page HTML, for debugging)")


async def close_picker(page):
    try:
        await page.locator(PICKER_CANCEL).last.click(timeout=1500)
    except Exception:
        pass


# ---------------------------------------------------------------- wheel pickers

def build_columns(items):
    """Group picker options into columns by x position; keep columns with 2+ different options."""
    items = sorted(items, key=lambda i: i["x"])
    cols = []
    for it in items:
        if cols and abs(it["x"] - cols[-1][-1]["x"]) < 40:
            cols[-1].append(it)
        else:
            cols.append([it])
    return [sorted(c, key=lambda i: i["y"]) for c in cols if len({i["t"] for i in c}) >= 2]


def row_height(col):
    ys = [i["y"] for i in col]
    diffs = [b - a for a, b in zip(ys, ys[1:]) if b - a > 5]
    return median(diffs) if diffs else 44.0


def selection_y(items, col, cols):
    """y of the highlighted row: the orange option, or a lone item like ':' / '小时'."""
    orange = [i["y"] for i in col if i["orange"]] or [i["y"] for i in items if i["orange"]]
    if orange:
        return median(orange)
    in_cols = set(id(i) for c in cols for i in c)
    singles = [i["y"] for i in items if id(i) not in in_cols]
    return median(singles) if singles else None


def matches(text, target):
    return re.fullmatch(rf"{re.escape(target)}\s*(小时)?", text) is not None


async def drag(page, mode, x, y0, y1):
    steps = 12
    if mode == "mouse":
        await page.mouse.move(x, y0)
        await page.mouse.down()
        for i in range(1, steps + 1):
            await page.mouse.move(x, y0 + (y1 - y0) * i / steps)
            await asyncio.sleep(0.02)
        await asyncio.sleep(0.25)          # hold still so there is no flick momentum
        await page.mouse.up()
    elif mode == "touch":
        cdp = await page.context.new_cdp_session(page)
        try:
            await cdp.send("Emulation.setTouchEmulationEnabled", {"enabled": True, "maxTouchPoints": 1})
            await cdp.send("Input.dispatchTouchEvent",
                           {"type": "touchStart", "touchPoints": [{"x": x, "y": y0}]})
            for i in range(1, steps + 1):
                await cdp.send("Input.dispatchTouchEvent",
                               {"type": "touchMove",
                                "touchPoints": [{"x": x, "y": y0 + (y1 - y0) * i / steps}]})
                await asyncio.sleep(0.02)
            await asyncio.sleep(0.25)
            await cdp.send("Input.dispatchTouchEvent", {"type": "touchEnd", "touchPoints": []})
        finally:
            try:
                await cdp.send("Emulation.setTouchEmulationEnabled", {"enabled": False})
                await cdp.detach()
            except Exception:
                pass
    elif mode == "wheel":
        await page.mouse.move(x, y0)
        await page.mouse.wheel(0, -(y1 - y0))


async def locator_click(page, tgt, sel, ys, rows):
    """Let Playwright scroll the option into view and click it - only if it then really
    sits on the wheel (never click somewhere else by accident)."""
    loc = page.locator(f'[data-pm="{tgt["id"]}"]')
    try:
        await loc.scroll_into_view_if_needed(timeout=2000)
        box = await loc.bounding_box()
        if not box:
            return False
        cy = box["y"] + box["height"] / 2
        ref = ys
        if sel is not None:
            sbox = await page.locator(f'[data-pm="{sel["id"]}"]').bounding_box()
            if sbox:
                ref = sbox["y"] + sbox["height"] / 2
        if abs(cy - ref) > 2.5 * rows:
            return False
        await page.mouse.click(box["x"] + box["width"] / 2, cy)
        return True
    except Exception:
        return False


async def wheel_select(page, title, pattern, which, target, visible_only=False, hint=None,
                       expect_cols=1):
    """Move one picker column until `target` sits on the highlighted row.
    hint = 'top' / 'bottom': if the option is not in the list yet (long lists may only
    load the options near the highlighted row), first move toward that end of the list."""
    global WORKING_MODE
    modes = list(MODES)
    if WORKING_MODE in modes:
        modes.remove(WORKING_MODE)
        modes.insert(0, WORKING_MODE)

    for mode in modes:
        prev = None                      # (kind, value) seen before the last move
        waited = 0
        for _ in range(40):
            checkpoint()
            items = await page.evaluate(GATHER_JS, [title, pattern, visible_only])
            if not items and visible_only:
                items = await page.evaluate(GATHER_JS, [title, pattern, False])
            if not items:
                raise RuntimeError(f"picker '{title}' not found")
            cols = build_columns(items)
            if len(cols) < expect_cols and waited < 30:
                waited += 1                      # e.g. the minute wheel is being rebuilt: wait
                await nap(0.15)
                continue
            if not cols:
                raise RuntimeError("no picker columns found")
            if which == "any":           # the column that contains the wanted option
                col = next((c for c in cols if any(matches(i["t"], target) for i in c)), None)
                if col is None:
                    col = max(cols, key=len)
            else:
                col = cols[0] if which == "first" else cols[-1]
            tgt = next((i for i in col if matches(i["t"], target)), None)
            ys = selection_y(items, col, cols)
            if ys is None:
                raise RuntimeError("could not find the highlighted row")
            rows = row_height(col)
            x = sum(i["x"] for i in col) / len(col)
            sel = next((i for i in col if i["orange"]), None)
            selected = tuple(i["t"] for i in col if i["orange"])

            if tgt is None:
                direction = hint
                target_n = as_number(target)
                if direction not in ("top", "bottom") and target_n is not None:
                    nums = [v for v in (as_number(t) for t in selected) if v is not None]
                    if nums:
                        direction = "top" if target_n < nums[0] else "bottom"
                if direction not in ("top", "bottom"):
                    raise RuntimeError(f"option '{target}' not found in the picker")
                kind, value = "hint", selected
                sign = 1 if direction == "bottom" else -1   # +1: look at options further down
                dy = -sign * 3 * rows
            else:
                dy = ys - tgt["y"]
                kind, value = "tgt", tgt["y"]
                if abs(dy) < rows * 0.35:                 # already on the highlighted row
                    if prev is not None and WORKING_MODE != mode:
                        print(f"  (picker wheel works with mode '{mode}')")
                        WORKING_MODE = mode
                    return

            if DEBUG_PICKER:
                print(f"  [{title}] mode={mode} target={target} found={tgt is not None} "
                      f"selected={list(selected)} dy={dy:.0f} row={rows:.0f}")

            if tgt is None and mode in ("locator", "scrolltop", "jsevents"):
                break                                     # these modes need the option to exist
            if prev is not None and prev[0] == kind:
                if (kind == "tgt" and abs(value - prev[1]) < 4) or (kind == "hint" and value == prev[1]):
                    break                                 # nothing moved -> try next mode
            prev = (kind, value)

            if mode == "click":
                if tgt is None:
                    side = [i for i in col if 0.35 * rows < (i["y"] - ys) * sign <= 2.5 * rows]
                    if not side:
                        break
                    step = max(side, key=lambda i: (i["y"] - ys) * sign)
                else:
                    # click the visible option closest to the target; repeat until we are there
                    near = [i for i in col if 0.35 * rows < abs(i["y"] - ys) <= 2.5 * rows]
                    if not near:
                        break
                    step = min(near, key=lambda i: abs(i["y"] - tgt["y"]))
                    if abs(step["y"] - tgt["y"]) >= abs(dy):
                        break                             # clicking cannot get closer
                await page.mouse.click(x, step["y"])
            elif mode == "locator":
                if not await locator_click(page, tgt, sel, ys, rows):
                    break
            elif mode == "scrolltop":
                res = await page.evaluate(SCROLL_JS, {"id": tgt["id"], "ys": ys})
                if not str(res).startswith("scrolled"):
                    break
            elif mode == "jsevents":
                await page.evaluate(EVENT_JS, tgt["id"])
            else:
                chunk = max(-3 * rows, min(3 * rows, dy))
                await drag(page, mode, x, ys, ys + chunk)
            await wheel_rest(page, title, pattern, visible_only)
    raise RuntimeError(f"could not move the picker wheel to '{target}'")


# ---------------------------------------------------------------- time helpers

async def read_range(page):
    """Last 'HH:MM 至 HH:MM' on the page = the one in the open picker."""
    body = re.sub(r"\s+", " ", await page.inner_text("body"))
    found = re.findall(r"(\d{2}:\d{2})\s*至\s*(\d{2}:\d{2})", body)
    return found[-1] if found else None


async def read_main_range(page):
    body = re.sub(r"\s+", " ", await page.inner_text("body"))
    m = re.search(r"(\d{2}:\d{2})\s*至\s*(\d{2}:\d{2})", body)
    return (m.group(1), m.group(2)) if m else None


async def settle(page):
    """Changing the hour refreshes the minute wheel (it jumps back to the old minute and rolls).
    Wait until the minute wheel has stopped changing before touching it."""
    last = None
    for _ in range(25):
        items = await page.evaluate(GATHER_JS, [PICKER_TITLE, TIME_PATTERN, False]) or []
        cols = build_columns(items)
        cur = tuple((i["t"], round(i["y"])) for i in cols[-1] if i["orange"]) if len(cols) >= 2 else None
        if cur is not None and cur == last:
            return
        last = cur
        await nap(0.12)


async def pick_time(page, old_time, new_time):
    """Switch to the start or end time (by its current text), then pick the new time."""
    try:
        await page.get_by_text(old_time, exact=True).last.click(timeout=1500)
    except Exception:
        pass
    await nap(0.1)
    hh, mm = new_time.split(":")
    hour_changes = old_time[:2] != hh
    await wheel_select(page, PICKER_TITLE, TIME_PATTERN, "first", hh, expect_cols=2)
    if hour_changes:
        await nap(0.6)                           # the minute wheel refreshes and rolls after the hour changed

    async def header_ok():
        rng = await read_range(page)
        return bool(rng) and new_time in rng

    for attempt in range(3):
        if hour_changes or attempt > 0:
            await settle(page)
        await wheel_select(page, PICKER_TITLE, TIME_PATTERN, "last", mm, expect_cols=2)
        ok = await wait_until(header_ok, 1.5, step=0.1)      # goes on the moment the header shows the new time
        if DEBUG_PICKER:
            print(f"  [time] wanted {new_time}, header shows {await read_range(page)}")
        if ok:
            return


async def click_center(page, label):
    """Mouse-click the centre of the first visible element showing `label`."""
    pos = await page.evaluate("""(label) => {
        const els = [...document.querySelectorAll('body *')].filter(e =>
            e.children.length === 0 && (e.textContent || '').includes(label));
        for (const e of els) {
            const r = e.getBoundingClientRect();
            if (r.width > 0 && r.height > 0) return [r.left + r.width / 2, r.top + r.height / 2];
        }
        return null;
    }""", label)
    if not pos:
        raise RuntimeError(f"'{label}' is not visible on the page")
    await page.mouse.click(pos[0], pos[1])


async def open_picker(page, label):
    """Click the field called `label` and wait until its picker is open. Some labels do not accept a normal
    click (the page passes the click to the element around them): a normal click, a forced click and a plain
    mouse click are tried - the one that worked is tried first the next time."""
    loc = page.locator(f"text={label} >> visible=true").first

    async def is_open():
        return await page.locator(f"{PICKER_OK} >> visible=true").count() > 0

    ways = {"click": lambda: loc.click(timeout=1200),
            "force": lambda: loc.click(timeout=1200, force=True),
            "mouse": lambda: click_center(page, label)}
    order = list(ways)
    best = OPEN_BEST.get(label)
    if best in order:
        order.remove(best)
        order.insert(0, best)
    for name in order:
        try:
            await ways[name]()
        except Exception:
            continue
        if await wait_until(is_open, 1.2, step=0.08):
            OPEN_BEST[label] = name
            return
    raise RuntimeError(f"could not open the '{label}' picker (clicking the label does nothing)")


async def page_text(page):
    return re.sub(r"\s+", " ", await page.inner_text("body"))


async def check_duration(page, dur_text):
    return re.search(rf"{LABEL_DURATION}\s*{re.escape(dur_text)}\s*小时", await page_text(page)) is not None


async def read_duration(page):
    m = re.search(rf"{LABEL_DURATION}\s*([\d.]+)\s*小时", await page_text(page))
    return float(m.group(1)) if m else None


async def check_type(page):
    return re.search(rf"{LABEL_TYPE}\s*{WANT_TYPE}", await page_text(page)) is not None


async def set_choice(page, label, pattern, target, which="first", visible_only=False, check=None,
                     hint=None):
    """Open the picker behind `label`, choose `target`, confirm. Nothing is done if the page already shows it;
    otherwise it verifies that the page really shows the new value, retries up to 3 times, then tries
    clicking the option text directly."""

    async def closed():
        return await page.locator(f"{PICKER_OK} >> visible=true").count() == 0

    if check is not None and await check(page):
        return                                              # already right
    last_err = None
    for attempt in range(1, 4):
        try:
            await open_picker(page, label)
            await wheel_select(page, label, pattern, which, target, visible_only, hint)
            await page.locator(PICKER_OK).last.click(timeout=5000)
            await wait_until(closed, 1.5)
            if check is None or await wait_until(lambda: check(page), 1.2):
                return
            last_err = RuntimeError(f"page still does not show {target}")
        except Exception as e:
            last_err = e
            await close_picker_if_open(page)
        if DEBUG_PICKER:
            print(f"  [{label}] attempt {attempt} failed: {str(last_err)[:110]}")

    # last resort: click the option's text directly
    try:
        await open_picker(page, label)
        await nap(0.3)
        await page.get_by_text(target, exact=True).last.click(timeout=3000)
        await nap(0.3)
        await page.locator(PICKER_OK).last.click(timeout=5000)
        await wait_until(closed, 1.5)
        if check is None or await wait_until(lambda: check(page), 1.2):
            return
    except Exception:
        await close_picker_if_open(page)
    raise last_err


async def set_range_exact(tab_no, page, new_s, new_e):
    """Open 预计使用时段 and make it exactly new_s - new_e (start first, then the end if needed)."""
    if await read_main_range(page) == (new_s, new_e):
        return
    await open_picker(page, LABEL_TIME)
    await page.wait_for_selector(f"text={PICKER_TITLE}", timeout=5000)

    async def have_range():
        return bool(await read_range(page))

    await wait_until(have_range, 2.0)
    current = await read_range(page)
    if not current:
        raise RuntimeError("could not read the time range in the picker")
    old_s, old_e = current
    if old_s != new_s:
        await pick_time(page, old_s, new_s)
    rng = await read_range(page)
    if rng and rng[1] != new_e:              # the end time did not follow the start time
        await pick_time(page, rng[1], new_e)
        rng = await read_range(page)
    if rng != (new_s, new_e):
        raise RuntimeError(f"time picker ended at {rng}, wanted {(new_s, new_e)}")
    await page.locator(PICKER_OK).last.click(timeout=5000)

    async def closed():
        return await page.locator(f"{PICKER_OK} >> visible=true").count() == 0

    await wait_until(closed, 1.5)


async def apply_plan(tab_no, page, new_s, new_e, dur_text):
    """Set time range + duration. The site refuses numbers when the range is SHORTER than the
    duration, so: a longer duration -> range first; a shorter duration -> duration first."""
    new_dur = float(dur_text)
    cur_dur = await read_duration(page)
    same_dur = cur_dur is not None and abs(cur_dur - new_dur) < 1e-9

    async def do_duration():
        checkpoint()
        if same_dur:
            return
        await set_choice(page, LABEL_DURATION, DURATION_PATTERN, dur_text,
                         check=lambda p: check_duration(p, dur_text))

    if cur_dur is None or new_dur >= cur_dur:
        await set_range_exact(tab_no, page, new_s, new_e)
        await do_duration()
    else:
        await do_duration()
        await set_range_exact(tab_no, page, new_s, new_e)


async def plan_applied(page, new_s, new_e, dur_text):
    dur = await read_duration(page)
    return (await read_main_range(page) == (new_s, new_e)
            and dur is not None and abs(dur - float(dur_text)) < 1e-9)


async def setup_tab(tab_no, page, plan, careful=False):
    """Time range, duration and room type of one tab. Fast way first (several tabs at the same time, no need
    to bring the tab to the front); if that does not work completely, the careful way (tab in front).
    Returns True when everything is right."""
    global DEBUG_PICKER
    new_s, new_e, dur_text = plan
    serial = careful or PICKER_STATE["serial"]
    failed = []
    async with picker_access(serial):
        if serial:
            await page.bring_to_front()
        DEBUG_PICKER = serial
        try:
            async def step(name, coro):
                try:
                    await coro
                except Exception as e:
                    failed.append(name)
                    if serial:
                        print(f"tab {tab_no}: could not set {name}: {str(e)[:150]}")
                    await close_picker_if_open(page)

            await step("time range / duration", apply_plan(tab_no, page, new_s, new_e, dur_text))
            checkpoint()
            # 公用琴房 is the 9th of 11 options, i.e. third from the bottom -> hint="bottom"
            await step("room type", set_choice(page, LABEL_TYPE, TYPE_PATTERN, WANT_TYPE, "any", False,
                                               check=check_type, hint="bottom"))
            body = await page_text(page)
            rng = await read_main_range(page)
            dur = await read_duration(page)
        finally:
            DEBUG_PICKER = False
    ok_rng = rng == (new_s, new_e)
    ok_dur = dur is not None and abs(dur - float(dur_text)) < 1e-9
    ok_type = re.search(rf"{LABEL_TYPE}\s*{WANT_TYPE}", body) is not None
    shown_type = re.search(rf"{LABEL_TYPE}\s*(\S+)", body)
    all_ok = ok_rng and ok_dur and ok_type
    rng_txt = f"{rng[0]}-{rng[1]}" if rng else "?"
    dur_txt = f"{dur:g}小时" if dur is not None else "?"
    print(f"tab {tab_no}: time {rng_txt} {'OK' if ok_rng else 'CHECK (wanted ' + new_s + '-' + new_e + ')'}"
          f" | duration {dur_txt} {'OK' if ok_dur else 'CHECK (wanted ' + dur_text + '小时)'}"
          f" | room type {'OK' if ok_type else 'CHECK'} (page shows: "
          f"{shown_type.group(1) if shown_type else '?'})")
    if not all_ok and not serial:
        print(f"tab {tab_no}: not completely set in fast mode - trying again carefully")
        ok2 = await setup_tab(tab_no, page, plan, careful=True)
        if ok2:
            note_fast_failure()
        return ok2
    if failed and serial:
        await dump_html(page, tab_no)
    return all_ok


async def wait_state(page):
    """After clicking find: returns 'ok' (popup with numbers) or 'expired'."""
    ok = page.locator(f"text={REMAINING_LABEL}")
    expired = page.locator(f"text={EXPIRED_TEXT}")
    await ok.or_(expired).first.wait_for(timeout=CHECK_TIMEOUT_SECONDS * 1000)
    if await expired.count() > 0 and await expired.first.is_visible():
        return "expired"
    return "ok"


async def read_remaining(page):
    await asyncio.sleep(0.2)
    body = re.sub(r"\s+", " ", await page.inner_text("body"))
    m = re.search(rf"(\d+)\s*个\s*{REMAINING_LABEL}", body)
    return int(m.group(1)) if m else None


HELP = ("Commands (type, then Enter):\n"
        "  p = pause checks (times keep updating) | h = hold everything (to edit by hand) | r = resume | q = quit\n"
        "  t 60 = change target number | room 1841 (or just type 1841) = wanted room | room off = any room\n"
        "  floor 18 = only this floor (floor any) | s 15:30 = change start time\n"
        "  peak = peak mode on | peak off | peak auto = recognise it by itself (remaining 0)\n"
        "  daily 12:40 = start again every day at this time (daily off) | notify test = test message to the iPhone\n"
        "  when asked about a room:  y = keep it | n = cancel it\n"
        "  speed:  a = auto | w = slow | n = normal | f = fast (boost) | i = show status")


async def async_input(prompt):
    """input() that does not freeze the program (the tabs keep loading while you type). It uses a
    daemon thread, so the program can always be stopped with Ctrl+C."""
    loop = asyncio.get_running_loop()
    fut = loop.create_future()

    def reader():
        try:
            line = input(prompt)
        except EOFError:
            line = ""
        loop.call_soon_threadsafe(lambda: fut.done() or fut.set_result(line))

    threading.Thread(target=reader, daemon=True).start()
    return await fut


def start_input_thread(loop, queue):
    """Reads what you type in Terminal without blocking the checks."""
    def reader():
        while True:
            line = sys.stdin.readline()
            if line == "":
                break
            loop.call_soon_threadsafe(queue.put_nowait, line.strip())
    threading.Thread(target=reader, daemon=True).start()


async def command_listener(queue, control, stop, done):
    while True:
        line = await queue.get()
        words = line.lower().split()
        if not words:
            continue
        cmd = {"pause": "p", "resume": "r", "hold": "h", "quit": "q", "exit": "q"}.get(words[0], words[0])
        if cmd.isdigit() and len(cmd) >= 4:          # a 4-digit number is a ROOM number (targets are small)
            words, cmd = ["room", cmd], "room"

        pending = control.get("confirm")               # a question about a booked room is open
        if pending and not pending["future"].done():
            if cmd in ("y", "yes", "keep"):
                pending["future"].set_result(True)
                print("OK - keeping it.")
                continue
            if cmd in ("n", "no", "cancel"):
                pending["future"].set_result(False)
                print("OK - cancelling it.")
                continue
            if cmd == "room" and len(words) > 1 and words[1] == pending["room"]:
                control["room"] = words[1]
                pending["future"].set_result(True)
                print(f"OK - room {words[1]} is the room you want now - keeping it.")
                continue

        if cmd == "p":
            control["paused"] = True
            print("Pausing... (checks already in progress finish first; the booking times keep "
                  "updating by themselves)")
        elif cmd in ("h", "hold"):
            control["paused"] = True
            control["hold"] = True
            print("Holding... (no checks and NO automatic time changes, so you can edit the tabs by hand)")
        elif cmd == "r":
            control["paused"] = False
            control["hold"] = False
            control["reread"] = True        # you may have changed times by hand: read them again
            print("Resumed.")
        elif cmd in ("t", "target") and len(words) > 1 and words[1].isdigit():
            control["target"] = int(words[1])
            control["wrong_rooms"] = 0
            remember(control, target=control["target"])
            print(f"Target changed: will book when remaining == {control['target']}")
        elif cmd.isdigit():
            control["target"] = int(cmd)
            remember(control, target=control["target"])
            print(f"Target changed: will book when remaining == {control['target']}")
        elif cmd in ("a", "auto"):
            set_speed(control, "auto")
        elif cmd in ("w", "slow"):
            set_speed(control, "slow")
        elif cmd in ("n", "normal", "seq"):
            set_speed(control, "seq")
        elif cmd in ("f", "fast", "boost"):
            set_speed(control, "boost")
        elif cmd in ("i", "info", "status"):
            _, note = auto_speed(control["history"], control["target"], time.monotonic())
            print(f"Speed setting: {control['speed']} | running at: {control['mode'] or '-'} | "
                  f"target {control['target']} | wanted room {control['room'] or 'any'} | "
                  f"floor {control['floor'] or 'any'} | peak mode {'ON' if control['peak'] else 'off'} | "
                  f"average check time (last {ROLLING_CHECKS}) {average_check_time(control):.1f} s | {note}")
        elif cmd == "floor":
            if len(words) > 1 and words[1] in ("any", "off", "none"):
                control["floor"] = None
                remember(control, floor="any")
                print("Floor rule OFF: rooms on any floor are accepted.")
            elif len(words) > 1 and words[1].isdigit():
                control["floor"] = words[1]
                remember(control, floor=words[1])
                print(f"Floor rule ON: only rooms on floor {words[1]} are kept (others are cancelled).")
            else:
                print("Type:  floor 18   (or  floor any)")
        elif cmd == "peak":
            arg = words[1] if len(words) > 1 else "on"
            control["next_window"] = None
            control["peak_by_auto"] = False
            if arg in ("off", "no", "0"):
                control["peak"] = False
                control["peak_auto"] = False
                remember(control, peak="n", peak_auto="n")
                print("PEAK mode OFF and the automatic detection is OFF too (type  peak auto  to switch it on again).")
            elif arg == "auto":
                control["peak"] = False
                control["peak_auto"] = True
                control["zero_count"] = 0
                remember(control, peak="n", peak_auto="y")
                print(f"PEAK mode is recognised AUTOMATICALLY: when the remaining number is {PEAK_AUTO_ZEROS} times 0, "
                      f"peak mode switches on by itself.")
            else:
                control["peak"] = True
                remember(control, peak="y")
                print(f"PEAK mode ON: checking only for {RELEASE_WINDOW_SECONDS // 60} minutes after each release "
                      f"(every {RELEASE_STEP} minutes), booking when at least 1 room is free.")
        elif cmd == "daily":
            arg = words[1] if len(words) > 1 else ""
            if arg in ("off", "no", "none"):
                control["daily_time"] = None
                remember(control, daily="")
                print("Daily mode OFF.")
            elif parse_clock(arg):
                control["daily_time"] = parse_clock(arg)
                remember(control, daily=control["daily_time"])
                print(f"Daily mode ON: every day at {control['daily_time']} the tabs are refreshed and the tool "
                      f"starts again with your saved settings.")
            else:
                print("Type:  daily 12:40   (or  daily off)")
        elif cmd == "notify":
            if len(words) > 1 and words[1] == "test":
                if NOTIFY["bark"] or NOTIFY["ntfy"]:
                    notify("琴房监控", "Test: notifications work 通知正常 ✅", "timeSensitive")
                    print("A test message was sent to your iPhone.")
                else:
                    print("No iPhone notification is set up yet (restart the tool and answer the notification question).")
            else:
                print("Type:  notify test")
        elif cmd == "room":
            if len(words) > 1 and words[1] in ("off", "none", "any"):
                control["room"] = None
                remember(control, room="")
                print("Room check OFF: any room is fine.")
            elif len(words) > 1 and words[1].isdigit() and 3 <= len(words[1]) <= 5:
                control["room"] = words[1]
                control["wrong_rooms"] = 0
                remember(control, room=words[1])
                print(f"Room check ON: you want room {words[1]} (the target number {control['target']} "
                      f"is used as it is - change it with  t 60  if needed).")
            else:
                print("Type:  room 1841   (or  room off  for any room)")
        elif cmd in ("s", "start") and len(words) > 1:
            start, err = check_start_choice(words[1], datetime.now())
            if start:
                control["retime"] = start
                control["typed_start"] = start
                START_EPOCH["n"] += 1                    # whatever is still being set up for the OLD time stops now
                print(f"New start time {start} accepted: any work still running for the old start time is "
                      f"stopped at once, all tabs are moved to the new one "
                      f"(if the tool is paused or on hold: when you type r).")
            else:
                print(err)
        elif cmd == "q":
            print("Quitting...")
            stop.set()
            return
        else:
            print(HELP)


SPEED_RANK = {"slow": 0, "seq": 1, "boost": 2}
SPEED_TEXT = {"slow": f"SLOW - one tab, one check every {SLOW_INTERVAL} s",
              "seq": "NORMAL - one tab after another",
              "boost": "BOOST - all tabs"}


def note_check_time(control, seconds):
    """Remember how long a (successful) check took. Only the last ROLLING_CHECKS checks count, so the
    start interval follows the network: 15 s per check at first, 2-3 s later when it gets faster."""
    times = control["check_times"]
    times.append(seconds)
    del times[:-ROLLING_CHECKS]


def average_check_time(control):
    """The average of the last ROLLING_CHECKS checks (a first guess until the first check is done)."""
    times = control["check_times"]
    return sum(times) / len(times) if times else FIRST_GUESS_CYCLE


def boost_gap(control, n_tabs):
    """Boost: seconds between the starts of two checks = the average of the last 10 checks / the number
    of tabs (15 s and 20 tabs -> 0.75 s; 2.5 s and 20 tabs -> 0.125 s), never more than BOOST_MAX_GAP."""
    return min(BOOST_MAX_GAP, max(BOOST_MIN_GAP, average_check_time(control) / max(1, n_tabs)))


def record_reading(control, value):
    """Remember every number that was read (about the last 5 minutes)."""
    now = time.monotonic()
    control["last_remaining"] = value
    control["history"] = [(t, v) for t, v in control["history"] if now - t <= 300] + [(now, value)]


def falling_rate(history, now):
    """How many rooms per SECOND the remaining number has been falling over the last RATE_WINDOW
    seconds (least-squares slope). 0 if it is steady, rising or there are not enough readings."""
    pts = [(t, v) for t, v in history if now - t <= RATE_WINDOW]
    if len(pts) < 2 or pts[-1][0] - pts[0][0] < 15:
        return 0.0
    n = len(pts)
    mean_t = sum(t for t, _ in pts) / n
    mean_v = sum(v for _, v in pts) / n
    var_t = sum((t - mean_t) ** 2 for t, _ in pts)
    if var_t <= 0:
        return 0.0
    slope = sum((t - mean_t) * (v - mean_v) for t, v in pts) / var_t
    return max(0.0, -slope)


def auto_speed(history, target, now):
    """Pick a speed from the distance to the target and from how fast the number is falling.
    Returns (speed, short explanation)."""
    if not history:
        return "seq", "no number read yet"
    last = history[-1][1]
    distance = last - target
    rate = falling_rate(history, now)
    eta = distance / rate if (rate > 0 and distance > 0) else None
    if eta is not None:
        note = f"remaining {last}, falling {rate * 60:.1f}/min, about {eta / 60:.1f} min until {target}"
    else:
        note = f"remaining {last}, {'not falling' if rate == 0 else 'falling'}"
    if distance < BOOST_MARGIN or (eta is not None and eta < AUTO_BOOST_ETA):
        return "boost", note
    if distance < SLOW_MARGIN or (eta is not None and eta < AUTO_SEQ_ETA):
        return "seq", note
    return "slow", note


def decide_speed(control):
    """The speed wanted right now: your manual choice, or the automatic decision."""
    if control["peak"]:
        return "boost", "peak mode: release window"
    if control["speed"] != "auto":
        return control["speed"], "your choice"
    return auto_speed(control["history"], control["target"], time.monotonic())


def set_speed(control, speed):
    control["speed"] = speed
    if speed == "auto":
        print("Speed: AUTOMATIC (watches the distance to the target and how fast the number falls).")
    else:
        print(f"Speed: {SPEED_TEXT[speed]} - fixed until you type a (auto).")


def slot_start_dt(hhmm, now):
    """Today's date + a 'HH:MM' start time (handles the midnight wrap)."""
    h, m = map(int, hhmm.split(":"))
    dt = now.replace(hour=h, minute=m, second=0, microsecond=0)
    if dt - now < -timedelta(hours=12):
        dt += timedelta(days=1)
    elif dt - now > timedelta(hours=12):
        dt -= timedelta(days=1)
    return dt


def is_due(control, tab_no, seconds_early=0):
    """True when the system clock has reached (or is about to reach) this tab's start time.
    The website still shows numbers at that moment but refuses the booking, so the tab's
    time must be moved forward by the system clock, not only when the site complains."""
    slot = control["slots"].get(tab_no)
    if not slot:
        return False
    now = datetime.now()
    return now >= slot_start_dt(slot[0], now) - timedelta(seconds=seconds_early)


async def refresh_slots(chosen, control):
    """Read every tab's current start/end time from the page."""
    for n, pg in chosen:
        if n in control["dead"] or n in control["locked"]:
            continue
        try:
            rng = await read_main_range(pg)
        except Exception:
            rng = None
        if rng:
            control["slots"][n] = rng
        else:
            control["slots"].pop(n, None)


def mark_finished(control, tab_no):
    control["dead"].add(tab_no)
    control["slots"].pop(tab_no, None)
    print(f"tab {tab_no}: no booking slot is left before {LATEST_END} - this tab is finished")


async def move_to(tab_no, page, control, new_start, why):
    """Set this tab to start at new_start, with the longest 预约时长 that still ends by 22:00.
    Fast way first (no need to bring the tab to the front), the careful way if that does not work."""
    global DEBUG_PICKER
    plan = plan_for_start(new_start)
    if plan is None:
        mark_finished(control, tab_no)
        return False
    new_s, new_e, dur_text = plan
    serial = PICKER_STATE["serial"]

    async with picker_access(serial):
        try:
            ok = False
            for attempt in (1, 2):
                careful = serial or attempt == 2
                if careful:
                    await page.bring_to_front()
                DEBUG_PICKER = careful
                await apply_plan(tab_no, page, new_s, new_e, dur_text)
                ok = await plan_applied(page, new_s, new_e, dur_text)
                if ok:
                    if attempt == 2 and not serial:
                        note_fast_failure()
                    break
            if not ok:
                raise RuntimeError(f"the page does not show {new_s}-{new_e} / {dur_text}小时")
            control["slots"][tab_no] = (new_s, new_e)
            print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: {why}; now {new_s}-{new_e} ({dur_text}小时)")
            return True
        except Superseded:
            await close_picker_if_open(page)
            raise
        except Exception as e:
            await dump_html(page, tab_no)
            await close_picker_if_open(page)
            control["paused"] = True
            control["locked"].add(tab_no)               # leave this tab alone until you fix it and type r
            control["needs_reset"].add(tab_no)
            print(f"\n!!! Tab {tab_no} could not move to {new_s}-{new_e} ({str(e)[:100]}).")
            print("    PAUSED. Fix the time on that tab by hand (or just type r: the tab is reloaded and "
                  "set up again).\n")
            alert("⚠️ 修改时间失败 Time change failed", f"Tab {tab_no} could not move to {new_s}. Paused.", "timeSensitive")
            return False
        finally:
            DEBUG_PICKER = False


async def do_shift(tab_no, page, control, why, min_start=None):
    """Move this tab to its next time slot (one step later, keeping the group's rhythm).
    If the tab is late it jumps several steps."""
    now = datetime.now()
    step = control["shift_by"][tab_no]
    lead = timedelta(seconds=SHIFT_LEAD_SECONDS + 30)
    last_dt = now.replace(hour=LAST_START_MIN // 60, minute=LAST_START_MIN % 60, second=0, microsecond=0)

    slot = control["slots"].get(tab_no)
    if slot:
        start_dt = slot_start_dt(slot[0], now)
        cand = start_dt + timedelta(minutes=step)
        while cand <= now + lead:
            cand += timedelta(minutes=step)
    else:                                   # unknown slot: use the next free 5-minute mark
        start_dt = None
        cand = slot_start_dt(next_slot_start(now + timedelta(seconds=SETUP_BUFFER_SECONDS)), now)

    if min_start is not None:               # peak mode: not earlier than this (see peak_min_start)
        while cand < min_start:
            cand += timedelta(minutes=step)

    if cand > last_dt:                      # too late for a normal step: use the last possible slot
        cand = last_dt if (last_dt > now + lead and (start_dt is None or start_dt < last_dt)) else None
    if cand is None or plan_for_start(cand.strftime("%H:%M")) is None:
        mark_finished(control, tab_no)
        return
    await move_to(tab_no, page, control, cand.strftime("%H:%M"), why)


def tab_start(control, tab_no, base):
    """Start time for a tab that is set up again: the chosen base (group B +5 minutes), else its old
    slot if that is still ahead, else the next free slot."""
    offset = SHIFT_MINUTES if tab_no in control["group_b"] else 0
    if base:
        return add_minutes(base, offset)
    now = datetime.now()
    slot = control["slots"].get(tab_no)
    if slot and slot_start_dt(slot[0], now) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 60):
        return slot[0]
    return add_minutes(next_slot_start(now + timedelta(seconds=SETUP_BUFFER_SECONDS)), offset)


def start_base(control):
    """The start time to use now: the one you typed (if it is still possible), else the next free slot."""
    typed = control.get("typed_start") or ""
    if typed:
        choice, err = check_start_choice(typed, datetime.now())
        if choice:
            return choice
        print(f"Your start time {typed} is not possible any more ({err.lower()}) - using the next free slot instead.")
        control["typed_start"] = ""
    start = next_slot_start(datetime.now() + timedelta(seconds=SETUP_BUFFER_SECONDS))
    if control["peak"]:                      # a start time that cannot run out while the next release window is open
        later = peak_min_start(datetime.now()).strftime("%H:%M")
        if to_min(later) > to_min(start):
            start = later
    return start


async def configure_all_tabs(chosen, control, stop, reload=False):
    """Set up every tab for the CURRENT start time, several tabs at the same time. If you type a new start time
    (s 15:30) meanwhile, the work for the old time stops at once and starts again for the new time - the tabs
    are never finished with an outdated time first. Returns the tabs that could not be prepared."""
    problems = set()
    shown = None
    while not stop.is_set():
        epoch = START_EPOCH["n"]
        control["retime"] = None                       # this run already uses the newest start time
        base = start_base(control)
        plans = {n: plan_for_start(add_minutes(base, SHIFT_MINUTES if n in control["group_b"] else 0))
                 for n, _ in chosen}
        for n, _ in chosen:
            if plans[n] is None:
                control["dead"].add(n)
            else:
                control["dead"].discard(n)
        if shown != base:
            shown = base
            print("\nPlan (obeying the " + LATEST_END + " limit):")
            for n, _ in chosen:
                if plans[n] is None:
                    print(f"  tab {n}: no slot fits before {LATEST_END} - it waits for tomorrow")
                    continue
                s0, e0, d0 = plans[n]
                print(f"  tab {n}: {s0}-{e0}  预约时长 {d0}小时" + ("   (group B)" if n in control["group_b"] else ""))
            if all(plans[n] is None for n, _ in chosen):
                print(f"Too late for today: a booking must end by {LATEST_END} and the shortest one is "
                      f"{min(DURATION_OPTIONS):g}小时. The tool stays open (type q to quit).")

        def make_job(n, pg, plan):
            async def job():
                if reload:
                    await pg.goto(control["url"])
                    await nap(0.8)
                await setup_tab(n, pg, plan)
                if not await read_main_range(pg):
                    problems.add(n)
            return job

        jobs = [(n, pg, make_job(n, pg, plans[n])) for n, pg in chosen if plans[n] is not None]
        stopped = await run_tab_jobs(jobs, epoch)
        if not stopped and epoch == START_EPOCH["n"]:
            break
        print("\n>> New start time: the work for the old time was stopped - starting again with the new time ...")
    await refresh_slots(chosen, control)
    return sorted(problems)


async def reset_and_retime(chosen, control):
    """Run after you type r: reload + set up again the tab that booked, and apply a new start time
    chosen with  s 15:30  to all tabs. Several tabs at the same time; a newer start time stops it at once."""
    epoch = START_EPOCH["n"]
    base = control["retime"]
    control["retime"] = None
    reset = set(control["needs_reset"])
    control["needs_reset"].clear()
    unfinished = set(reset)

    def make_job(n, pg):
        async def job():
            if n in reset:
                try:
                    await pg.goto(control["url"])
                    await nap(0.8)
                except Exception as e:
                    control["paused"] = True
                    control["hold"] = True
                    print(f"tab {n}: could not reload the page ({str(e)[:80]}). HOLD - fix it by hand, then type r.")
                    return
                plan = plan_for_start(tab_start(control, n, base))
                if plan is None:
                    mark_finished(control, n)
                    unfinished.discard(n)
                    return
                print(f"tab {n}: reloaded, setting it up again for {plan[0]}-{plan[1]} ...")
                await setup_tab(n, pg, plan)
                unfinished.discard(n)
            elif base:
                await move_to(n, pg, control, tab_start(control, n, base), "new start time chosen")
        return job

    try:
        jobs = [(n, pg, make_job(n, pg)) for n, pg in chosen if n not in control["dead"]]
        await run_tab_jobs(jobs, epoch)
    finally:
        control["needs_reset"].update(unfinished)       # tabs that were stopped half-way are done again next time
        control["locked"].difference_update(reset - unfinished)
        control["booking"] = False
        control["last_remaining"] = None                # numbers of the old target/room are out of date
        control["history"] = []
        control["mode"] = None
        control["reread"] = False
        await refresh_slots(chosen, control)


async def daily_rollover(chosen, control, stop):
    """A new day: back to the settings you chose, refresh every tab and set it up again (several at the same time)."""
    today = datetime.now().date()
    control["cycle_date"] = today
    print(f"\n=== NEW DAY ({today}): refreshing the tabs and starting again with your saved settings ===")
    apply_base(control)
    for key in ("dead", "locked", "needs_reset", "slots"):
        control[key].clear()
    control.update({"retime": None, "booking": False, "confirm": None, "history": [], "mode": None,
                    "wrong_rooms": 0, "next_window": None, "last_remaining": None, "booked": False,
                    "paused": False, "hold": False, "rolled": True, "typed_start": ""})
    problems = await configure_all_tabs(chosen, control, stop, reload=True)
    if problems:
        control["paused"] = True
        print(f"\n!!! Tab(s) {problems} could not be prepared (is the login still valid?). "
              f"PAUSED - look at Chrome, then type r.\n")
        alert("⚠️ 新的一天 new day: problem", f"Tab {problems} not ready - maybe login expired. Please check Chrome.")
    else:
        print(f"=== ready: target {control['target']}, room {control['room'] or 'any'}, floor {control['floor'] or 'any'}, "
              f"peak mode {'ON' if control['peak'] else 'off'} ===\n")
        notify("琴房监控", f"New day {today}: ready, target {control['target']} room {control['room'] or 'any'} 新的一天已准备好", "passive")


def room_candidates(text, digits):
    """Room numbers (numbers with `digits` digits) in a page text: first those written next to
    琴房 / 房 / 号, then any other standalone number. Dates (2026-10-18), times (20:05) and
    longer numbers are ignored."""
    t = re.sub(r"\s+", " ", text)
    patterns = [
        rf"(?:房间号|房号|房间|琴房号|琴房|大楼|房)\s*[:：]?\s*(\d{{{digits}}})(?![\d:.\-/年月日])",
        rf"(?<![\d:.\-/])(\d{{{digits}}})\s*(?:号|琴房|室|房)",
        rf"(?<![\d:.\-/])(\d{{{digits}}})(?![\d:.\-/年月日])",
    ]
    found = []
    for pat in patterns:
        for m in re.finditer(pat, t):
            if m.group(1) not in found:
                found.append(m.group(1))
    return found


def load_settings():
    """What you typed last time (None if there is nothing or it cannot be read)."""
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) and isinstance(data.get("answers"), dict) else None
    except Exception:
        return None


def save_settings(answers):
    try:
        os.makedirs(os.path.dirname(SETTINGS_FILE), exist_ok=True)
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump({"version": VERSION, "saved": datetime.now().strftime("%Y-%m-%d %H:%M"),
                       "answers": answers}, f, ensure_ascii=False, indent=2)
    except Exception as e:
        print(f"(the settings could not be saved: {e})")


def remember(control, **values):
    """A setting you changed while the tool runs is remembered for the next days too."""
    answers = control.get("answers")
    if answers is None:
        return
    answers.update({k: str(v) for k, v in values.items()})
    save_settings(answers)


def describe_settings(a):
    notify_on = bool(a.get("notify", "").strip())
    return [f"  link: {a.get('url', '?')[:60]}   tabs: {a.get('tabs') or DEFAULT_TABS}",
            f"  exact remaining number: {a.get('target', '?')}   room: {a.get('room') or 'any'}   "
            f"floor: {a.get('floor') or DEFAULT_FLOOR}   peak mode: {'yes' if a.get('peak', 'n') in ('y', 'yes') else 'no'}",
            f"  daily start time: {a.get('daily') or 'none (no daily mode)'}   iPhone notifications: "
            f"{'on' if notify_on else 'off'}"]


def apply_base(control):
    """Back to the settings YOU chose (not the numbers the tool worked out during the day)."""
    a = control.get("answers") or {}
    if a.get("target", "").strip().isdigit():
        control["target"] = int(a["target"])
    room = a.get("room", "").strip()
    control["room"] = room if room.isdigit() and 3 <= len(room) <= 5 else None
    floor = a.get("floor", "").strip().lower()
    control["floor"] = None if floor in ("any", "off", "none") else (floor if floor.isdigit() else DEFAULT_FLOOR)
    control["peak"] = a.get("peak", "n").strip().lower() in ("y", "yes")
    control["peak_auto"] = a.get("peak_auto", "y") != "n"
    control["peak_by_auto"] = False
    control["zero_count"] = 0
    control["speed"] = a.get("speed", "auto")


def auto_peak_check(control, remaining):
    """Recognise peak time by itself: the remaining number is 0 (twice in a row) -> peak mode ON.
    If it was switched on by itself and plenty of rooms are free again -> back to normal."""
    if not control.get("peak_auto"):
        return
    if remaining == 0:
        control["zero_count"] += 1
        if not control["peak"] and control["zero_count"] >= PEAK_AUTO_ZEROS:
            control["peak"] = True
            control["peak_by_auto"] = True
            control["next_window"] = None
            print("\n>> The remaining number is 0 - that is PEAK time. PEAK mode is ON now (automatically): "
                  f"checking only right after each release (every {RELEASE_STEP} minutes), booking when 1 room is free.\n")
            notify("琴房监控", "Remaining number is 0: peak mode switched on 已自动进入高峰模式", "passive")
    else:
        control["zero_count"] = 0
        if control["peak"] and control["peak_by_auto"] and remaining >= PEAK_AUTO_OFF_AT:
            control["peak"] = False
            control["peak_by_auto"] = False
            print(f"\n>> {remaining} rooms are free again - PEAK mode is OFF (automatically). "
                  f"Normal checking: book at exactly {control['target']}.\n")
            notify("琴房监控", f"{remaining} rooms free again: peak mode off 已关闭高峰模式", "passive")


def daily_due(control, now):
    """True once on every new day, when the daily start time has come."""
    daily = control.get("daily_time")
    if not daily or control["cycle_date"] >= now.date():
        return False
    return to_min(now.strftime("%H:%M")) >= to_min(daily)


def day_start(control):
    """The start time for a new day: the next free slot (the start time is never saved from day to day)."""
    now = datetime.now()
    start = next_slot_start(now + timedelta(seconds=SETUP_BUFFER_SECONDS))
    if control["peak"]:
        later = peak_min_start(now).strftime("%H:%M")
        if to_min(later) > to_min(start):
            start = later
    return start


def room_floor(room):
    """1841 -> '18', 2211 -> '22'."""
    return room[:-2] if len(room) >= 3 else ""


def judge_room(room, wanted, floor, peak):
    """What to do with the room we got:
    'wrong_floor' - not on your floor: cancel it
    'keep'        - the room you wanted, or any room on your floor when no exact room is set
    'ask'         - on your floor but a HIGHER number than the one you set: ask you
    'recalc'      - on your floor but a LOWER number: work out a new target number and rebook
                    (in peak mode a lower number on your floor is simply kept)"""
    if floor and room_floor(room) != floor:
        return "wrong_floor"
    if not wanted or room == wanted:
        return "keep"
    if int(room) > int(wanted):
        return "ask"
    return "keep" if peak else "recalc"


def should_book(control, remaining, target):
    """Normal mode: book when the remaining number is EXACTLY the target.
    Peak mode (almost no rooms left, rooms are released every 5 minutes): book when at least one is free."""
    if control["peak"]:
        return remaining >= 1
    return remaining == target


def in_release_window(now):
    """Peak mode: True from a few seconds before each release (:00, :05, ...) until RELEASE_WINDOW_SECONDS after it."""
    sec = (now.minute % RELEASE_STEP) * 60 + now.second
    return sec < RELEASE_WINDOW_SECONDS or sec >= RELEASE_STEP * 60 - RELEASE_EARLY_SECONDS


def next_release_time(now):
    """The next release time that is later than the current minute (15:05:30 -> 15:10)."""
    base = now.replace(second=0, microsecond=0)
    return base + timedelta(minutes=RELEASE_STEP - (now.minute % RELEASE_STEP))


def peak_min_start(now):
    """Peak mode: the earliest start time a tab may have for the NEXT release window - late enough that
    it cannot run out while the window is open (release 15:25, window until 15:27 -> start 15:30 or later)."""
    release = next_release_time(now)
    window_end = release + timedelta(seconds=RELEASE_WINDOW_SECONDS)
    return slot_start_dt(next_slot_start(window_end + timedelta(seconds=SHIFT_LEAD_SECONDS + 1)), now)


def in_preshift_phase(now):
    """Peak mode: the minutes before a release, when the tabs' start times are prepared."""
    if in_release_window(now):
        return False
    until = (next_release_time(now) - now).total_seconds()
    return RELEASE_EARLY_SECONDS < until <= PEAK_PRESHIFT_SECONDS


def needs_preshift(control, tab_no, now):
    """True if this tab's start time would run out during the coming release window."""
    if not control["peak"] or not in_preshift_phase(now):
        return False
    slot = control["slots"].get(tab_no)
    return bool(slot) and slot_start_dt(slot[0], now) < peak_min_start(now)


async def read_booked_room(page, digits, before):
    """Wait for the notification after a booking and read the room number from it.
    Numbers that were already on the page before the click (`before`) are ignored."""
    deadline = time.monotonic() + ROOM_WAIT_SECONDS
    while time.monotonic() < deadline:
        new = [c for c in room_candidates(await page_text(page), digits) if c not in before]
        if new:
            return new[0]
        await asyncio.sleep(0.4)
    return None


async def is_visible(page, label):
    return await page.locator(f"text={label} >> visible=true").count() > 0


async def is_visible_exact(page, label):
    """Visible element whose WHOLE text is `label` (the question '确定要取消预约吗?' does not count as '取消预约')."""
    return await page.locator(f'text="{label}" >> visible=true').count() > 0


async def click_label(page, label):
    """Click the visible element showing `label`: normal click, forced click, then a plain mouse click."""
    loc = page.locator(f"text={label} >> visible=true").first
    for attempt in (lambda: loc.click(timeout=2500),
                    lambda: loc.click(timeout=2500, force=True),
                    lambda: click_center(page, label)):
        try:
            await attempt()
            return True
        except Exception:
            pass
    return False


async def cancel_booking(page, control, room, attempt=1):
    """关闭 -> 我的预约 -> (the latest record) -> 取消预约 -> the box '确定要取消预约吗?' -> its 确定 button."""
    if attempt > 1:                                          # start again from the booking page
        await page.goto(control["url"])
        await asyncio.sleep(1.0)
    await click_label(page, "关闭")                         # 1. close the notification
    await asyncio.sleep(0.8)

    if not await is_visible_exact(page, "取消预约"):         # 2. my bookings (bottom right)
        if not await click_label(page, "我的预约"):
            raise RuntimeError("could not find the button 我的预约")
        await asyncio.sleep(1.5)

    if not await is_visible_exact(page, "取消预约"):         # 3. open the latest booking record
        opened = False
        for label in (room, "最新预约记录", "最新预约", "预约记录"):
            if await is_visible(page, label) and await click_label(page, label):
                await asyncio.sleep(1.2)
                if await is_visible_exact(page, "取消预约"):
                    opened = True
                    break
        if not opened:
            if attempt > 1:
                print("   (no booking found any more - it is probably cancelled already)")
                return
            raise RuntimeError("could not open the latest booking record")

    # safety: only cancel the booking that shows OUR room number
    if room not in await page_text(page):
        if attempt > 1:
            print("   (the latest record is not that room any more - it is probably cancelled already)")
            return
        raise RuntimeError(f"the latest booking record is not room {room} - I will not cancel it")

    url_before = page.url
    clicked = False                                          # 4. the red button at the bottom
    for sel in ('p.single-btn:has-text("取消预约")', '.order-btn >> text="取消预约"'):
        try:
            await page.locator(f"{sel} >> visible=true").first.click(timeout=2500)
            clicked = True
            break
        except Exception:
            pass
    if not clicked and not await click_label(page, "取消预约"):
        raise RuntimeError("could not click 取消预约")

    confirmed = False                                        # 5. press the 确定 BUTTON of the question box
    for _ in range(12):
        await asyncio.sleep(0.5)
        for sel in (".mint-msgbox-confirm", 'button:text-is("确定")', 'button:text-is("确认")'):
            if await page.locator(f"{sel} >> visible=true").count() > 0:
                try:
                    await page.locator(f"{sel} >> visible=true").first.click(timeout=2500)
                    confirmed = True
                    break
                except Exception:
                    pass
        if confirmed:
            break
    if not confirmed:
        raise RuntimeError("the question '确定要取消预约吗?' did not appear or its 确定 button could not be pressed")

    for _ in range(16):                                      # 6. it must be gone now
        await asyncio.sleep(0.5)
        if await page.locator(".mint-msgbox-wrapper >> visible=true").count() > 0:
            continue                                         # the box is still closing
        text = await page_text(page)
        if (not await is_visible_exact(page, "取消预约")) or "取消成功" in text or "已取消" in text \
                or page.url != url_before:
            return
    raise RuntimeError("the booking still seems to be there after confirming the cancel")


async def cancel_with_retry(page, control, room):
    last = None
    for attempt in (1, 2, 3):
        try:
            await cancel_booking(page, control, room, attempt)
            return
        except Exception as e:
            last = e
            print(f"   cancel attempt {attempt} failed: {str(e)[:100]}")
    raise last


async def reload_tab(tab_no, page, control):
    """Back to the booking page: reload it and set up time / duration / room type again."""
    await page.goto(control["url"])
    await asyncio.sleep(1.0)
    plan = plan_for_start(tab_start(control, tab_no, None))
    if plan is None:
        mark_finished(control, tab_no)
        return
    print(f"tab {tab_no}: page reloaded, setting it up again for {plan[0]}-{plan[1]} ...")
    await setup_tab(tab_no, page, plan)
    rng = await read_main_range(page)
    if rng:
        control["slots"][tab_no] = rng


def booked_ok(tab_no, control, room, wanted, remaining):
    """A booking we keep. The tool PAUSES (the booking times keep updating) - it does not hold."""
    control["needs_reset"].add(tab_no)
    control["locked"].add(tab_no)                      # leave the booked page alone until you resume
    control["paused"] = True
    control["wrong_rooms"] = 0
    if room and wanted and room == wanted:
        print(f"\n>>> Tab {tab_no}: booked room {room} - exactly the room you wanted!")
    elif room:
        print(f"\n>>> Tab {tab_no}: booked room {room} - kept.")
    else:
        print(f"\n>>> Tab {tab_no}: remaining = {remaining}, clicked 开始自动分配! Check the page in Chrome.")
    print("    The checks are PAUSED (the booking times of the other tabs keep updating; "
          "type h if you want to edit by hand).")
    print("    Want to keep booking? Type  t 60  (new target) /  room 1841  /  peak, then  r.")
    print("    That tab is reloaded and set up again on resume. Type q to quit.\n")
    if control.get("daily_time"):
        print(f"    Daily mode: tomorrow at {control['daily_time']} the tabs are refreshed and the tool books again by itself.\n")
    alert(f"✅ 已预约 Booked {room}" if room else "✅ 已预约 Booked",
          f"Tab {tab_no}" + (f", room {room}" if room else "") + " - 请到电脑上确认 please check Chrome", "critical")


async def ask_keep(control, tab_no, room, wanted):
    """Ask whether to keep a room on your floor with a higher number. No answer -> False."""
    loop = asyncio.get_running_loop()
    fut = loop.create_future()
    deadline = time.monotonic() + CONFIRM_SECONDS
    control["confirm"] = {"future": fut, "room": room, "deadline": deadline}
    print(f"\n>>> Tab {tab_no}: booked room {room} - on your floor, but a HIGHER number than the {wanted} you set.")
    print(f"    KEEP IT?   y + Enter = keep it    n + Enter = cancel it")
    print(f"    (no answer within {CONFIRM_SECONDS} s -> it is cancelled automatically; "
          f"while this question is open, n means NO)\n")
    alert(f"❓ 房间 {room} 要保留吗? Keep room {room}?",
          f"Higher than {wanted}. Answer y/n on the Mac within {CONFIRM_SECONDS} s, otherwise it is cancelled.", "critical")
    try:
        while True:
            left = deadline - time.monotonic()
            if left <= 0:
                print(f"    No answer for {CONFIRM_SECONDS} s - cancelling room {room}.")
                return False
            try:
                return await asyncio.wait_for(asyncio.shield(fut), min(15.0, left))
            except asyncio.TimeoutError:
                left = deadline - time.monotonic()
                if left > 0:
                    print(f"    ... still waiting for your answer about room {room} ({int(left)} s left)")
                    alert()
    finally:
        control["confirm"] = None


async def resolve_booking(tab_no, page, control, n_booked, room, wanted, decision):
    """Background job for a booking we may not keep: ask you, cancel it, prepare the next try.
    The other tabs keep checking meanwhile, but nobody books until this is finished."""
    peak = control["peak"]
    try:
        if decision == "ask":
            if await ask_keep(control, tab_no, room, wanted):
                booked_ok(tab_no, control, room, wanted, n_booked)
                return
            decision = "declined"

        after = "continue"                      # what to do when the cancel is done
        if decision == "wrong_floor":
            print(f"\n>>> Tab {tab_no}: booked room {room}, but that is floor {room_floor(room)}, "
                  f"not floor {control['floor']}. Cancelling it.")
            after = "window" if peak else "pause"
        elif peak:                              # "declined": a higher number on your floor that you did not keep
            print(f"    Cancelling room {room}.")
            after = "window"
        else:                                   # "recalc" (lower number) or "declined" (higher number)
            control["wrong_rooms"] += 1
            new_target = n_booked - (int(wanted) - int(room))
            if decision == "recalc":
                print(f"\n>>> Tab {tab_no}: booked room {room} at remaining {n_booked}, but you want room {wanted}.")
            if control["wrong_rooms"] > MAX_ROOM_RETRIES or new_target < 1:
                print(f"    Cannot work out a sensible new number (tried {control['wrong_rooms']} times). Cancelling it.")
                after = "pause"
            else:
                print(f"    So room {wanted} should come at remaining {new_target} "
                      f"(room {room} was at {n_booked}).")
                if new_target > n_booked:
                    print(f"    Note: {wanted} comes BEFORE {room}, so it was probably given to someone else "
                          f"already; it can only return if bookings are cancelled.")
                control["target"] = new_target
                print(f"    New target: {new_target}. Cancelling it now - the other tabs keep checking.\n")
        alert()

        await cancel_with_retry(page, control, room)
        print(f"tab {tab_no}: room {room} is cancelled.")
        await reload_tab(tab_no, page, control)
        control["locked"].discard(tab_no)
        control["booking"] = False
        control["history"] = []                 # the numbers jumped (+1) when the room came back

        if after == "window":
            nxt = next_release_time(datetime.now())
            control["next_window"] = nxt - timedelta(seconds=RELEASE_EARLY_SECONDS)
            print(f"   Peak mode: the room is back in the pool - next try at the release at {nxt:%H:%M}.\n")
        elif after == "pause":
            control["paused"] = True
            print("   PAUSED. Check your settings (t 60 = target, room 1841, floor 18), then type r to continue.\n")
        else:
            last = control["last_remaining"]
            if last is not None and last < control["target"]:
                print(f"   Note: the remaining number ({last}) is already below the new target "
                      f"({control['target']}), so room {wanted} may be gone.")
            print(f"tab {tab_no}: ready again. All tabs look for remaining == {control['target']}.\n")
    except Exception as e:
        await dump_html(page, tab_no)
        control["needs_reset"].add(tab_no)
        control["paused"] = True                # pause, not hold: the other tabs keep their times up to date
        print(f"\n!!! Tab {tab_no}: could not cancel room {room} by itself ({str(e)[:110]}).")
        print("    PAUSED. Cancel it by hand in Chrome (我的预约 -> 取消预约 -> 确定), then type r.\n")
        alert(f"⚠️ 取消失败 Cancel failed (room {room})", "Please cancel it by hand in Chrome, then type r.", "critical")


async def after_booking(tab_no, page, control, n_booked, before):
    """Runs right after the 开始自动分配 click: which room did we get, and is it one we keep?"""
    wanted, floor = control["room"], control["floor"]
    if not wanted and not floor:
        booked_ok(tab_no, control, None, None, n_booked)
        return
    room = await read_booked_room(page, len(wanted) if wanted else ROOM_DIGITS, before)
    if room is None:
        control["needs_reset"].add(tab_no)
        control["locked"].add(tab_no)
        control["paused"] = True
        print(f"\n>>> Tab {tab_no}: booked at remaining {n_booked}, but the room number could not be read "
              f"from the notification.")
        print("    Please check the room in Chrome (cancel it by hand if it is wrong). "
              "PAUSED - type r when you are done.\n")
        alert("⚠️ 看不到房号 Room number not readable", f"Booked at remaining {n_booked} - please check Chrome.", "critical")
        return
    decision = judge_room(room, wanted, floor, control["peak"])
    if decision == "keep":
        booked_ok(tab_no, control, room, wanted, n_booked)
        return
    control["locked"].add(tab_no)
    control["spawn"](resolve_booking(tab_no, page, control, n_booked, room, wanted, decision))


async def watch_manual_checks(chosen, control, busy, stop):
    """When YOU click the check button (自动分配查询) in a tab and the site answers, the number in the
    popup is read too - whatever the tool is doing. While your popup is open the tool leaves that tab alone.
    (The tool closes its own popups before it frees a tab, so a popup on a free tab is always yours.)"""
    while not stop.is_set():
        for n, pg in chosen:
            try:
                if busy[n] or n in control["locked"] or n in control["dead"]:
                    continue
                visible = await pg.locator(f"text={REMAINING_LABEL} >> visible=true").count() > 0
                if visible and n not in control["manual"]:
                    await read_manual_popup(n, pg, control)
                elif not visible and n in control["manual"]:
                    control["manual"].discard(n)               # you closed it: the tool may use the tab again
            except Exception:
                pass
        await asyncio.sleep(0.5)


async def read_manual_popup(tab_no, page, control):
    """A popup with the remaining number is open that the tool did not open (you clicked check by hand)."""
    control["manual"].add(tab_no)
    value = await read_remaining(page)
    if value is not None:
        record_reading(control, value)
        auto_peak_check(control, value)
        print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: you checked by hand: remaining = {value}")


async def safe_listener(queue, control, stop, done):
    """Runs the command listener and keeps it alive even if one command causes an error."""
    while not stop.is_set():
        try:
            await command_listener(queue, control, stop, done)
            return
        except asyncio.CancelledError:
            raise
        except Exception as e:
            print(f"(that command caused an error: {e!r} - keep typing commands)")


async def check_once(tab_no, page, control, stop, stats):
    t0 = time.monotonic()
    try:
        if await page.locator(f"text={REMAINING_LABEL} >> visible=true").count() > 0:
            if tab_no not in control["manual"]:          # a popup the tool did not open: it is YOURS
                await read_manual_popup(tab_no, page, control)
            return                                       # leave the tab alone until you close it
        await page.click(FIND_BUTTON, timeout=15000)
        state = await wait_state(page)

        if state == "expired":
            await do_shift(tab_no, page, control, "website says the start time expired")
            return

        remaining = await read_remaining(page)
        target = control["target"]
        if remaining is not None:
            record_reading(control, remaining)
            auto_peak_check(control, remaining)        # remaining 0 -> peak mode by itself

        if (should_book(control, remaining, target) and not control["booking"] and not control["paused"]
                and not control["hold"] and is_due(control, tab_no, 1)):
            # the system clock already reached this slot's start time: the site would refuse the booking
            print(f"tab {tab_no}: remaining = {remaining}, but this tab's start time has arrived - "
                  f"moving its time instead of booking")
            await page.locator(CLOSE_BUTTON).last.click(timeout=5000)
            await do_shift(tab_no, page, control, "system time reached the start time")
            return

        if (should_book(control, remaining, target) and not control["booking"] and not control["paused"]
                and not control["hold"]):
            control["booking"] = True                      # no second tab may book at the same time
            wanted_room, floor = control["room"], control["floor"]
            digits = len(wanted_room) if wanted_room else ROOM_DIGITS
            before = set(room_candidates(await page_text(page), digits)) if (wanted_room or floor) else set()
            try:
                await page.locator(BOOK_BUTTON).last.click(timeout=5000)
            except Exception:
                control["booking"] = False
                raise
            control["booked"] = True
            try:
                await after_booking(tab_no, page, control, remaining, before)
            except Exception as e:
                control["needs_reset"].add(tab_no)
                control["locked"].add(tab_no)
                control["paused"] = True
                print(f"\n!!! Tab {tab_no}: booked, but something went wrong afterwards ({str(e)[:100]}).")
                print("    PAUSED - please check the page in Chrome by hand, then type r.\n")
                alert("⚠️ 预约后出错 Problem after booking", f"Tab {tab_no}: please check Chrome.", "critical")
            return

        await page.locator(CLOSE_BUTTON).last.click(timeout=5000)
        try:                                             # wait until the popup has really disappeared
            await page.locator(f"text={REMAINING_LABEL} >> visible=true").first.wait_for(state="hidden", timeout=3000)
        except Exception:
            pass

        cycle = time.monotonic() - t0
        stats["avg"] = 0.7 * stats["avg"] + 0.3 * cycle
        note_check_time(control, cycle)
        print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: remaining = {remaining}  "
              f"(check took {cycle:.1f}s)")
    except Exception as e:
        print(f"tab {tab_no}: error (will retry): {str(e)[:120]}")
        try:
            await page.locator(CLOSE_BUTTON).last.click(timeout=1500)
        except Exception:
            pass


async def main():
    global PICKER_LOCK, SERIAL_LOCK
    PICKER_LOCK = asyncio.Semaphore(PICKER_PARALLEL)       # how many tabs may use their pickers at the same time
    SERIAL_LOCK = asyncio.Lock()                           # careful mode: one tab after the other
    print(f"琴房监控 Piano Room Monitor  v{VERSION}")

    async with async_playwright() as p:
        # Opens its own browser window (no debug port needed). Uses Google Chrome if it is
        # installed, otherwise the Chromium that the launcher downloaded. The profile folder
        # keeps your login between runs.
        ctx = None
        while ctx is None:
            last_error = None
            for channel, folder in (("chrome", PROFILE_DIR), (None, PROFILE_DIR_CHROMIUM)):
                try:
                    options = dict(headless=False, no_viewport=True,
                                   ignore_default_args=["--enable-automation"])
                    if channel:
                        options["channel"] = channel
                    ctx = await p.chromium.launch_persistent_context(folder, **options)
                    print("Browser:", "Google Chrome" if channel else "built-in Chromium")
                    break
                except Exception as e:
                    last_error = e
            if ctx is None:
                print("Could not open a browser:", str(last_error)[:200])
                print("Close any other window of this tool and try again. If it keeps failing, "
                      "delete the folder ~/.piano-monitor and start again.")
                input("Press Enter to try again... ")

        # ---- your answers are remembered: next time (or next day) you can reuse them with one key
        saved = load_settings()
        answers = {}
        reuse = False
        used = set()
        if saved:
            print(f"\nSaved settings from last time ({saved.get('saved', '?')}):")
            for line in describe_settings(saved["answers"]):
                print(line)
            reuse = input("Use the same settings again? [Y/n]: ").strip().lower() != "n"

        async def ask(key, prompt):
            """Ask a question - or, when you reuse the saved settings, answer it with the saved answer.
            (A saved answer is used once; if it is not valid you are asked. The start time is never saved.)"""
            if reuse and key != "start" and key in saved["answers"] and key not in used:
                used.add(key)
                value = saved["answers"][key]
                print(f"{prompt.strip().splitlines()[-1][:70]}  -> {value!r}   (saved)")
                answers[key] = value
                return value
            used.add(key)
            value = (await async_input(prompt)).strip()
            answers[key] = value
            return value

        # ---- 1. ALL questions come first - nothing is changed on the web pages before you have answered them.
        url = ""
        while not url.startswith("http"):
            url = await ask("url", "Paste the booking website link: ")
        n_in = await ask("tabs", f"How many tabs? [{DEFAULT_TABS}]: ")
        n_tabs = max(1, int(n_in)) if n_in.isdigit() else DEFAULT_TABS

        async def open_tab(first_page=None):
            pg = first_page or await ctx.new_page()
            await pg.goto(url)
            return pg

        # the tabs start to load right away, while you answer the other questions
        blank = ctx.pages[0] if ctx.pages else None     # reuse the empty tab Chrome starts with
        jobs = [open_tab(blank)] + [open_tab() for _ in range(n_tabs - 1)]
        pages_future = asyncio.ensure_future(asyncio.gather(*jobs))

        shift_by = {n: SHIFT_MINUTES for n in range(1, n_tabs + 1)}
        group_b = set()
        pre_dead = set()
        raw = (await ask("peak", f"\nIs it PEAK time (almost no rooms left, rooms are released every {RELEASE_STEP} "
                                 f"minutes)? Then it checks only right after each release.\n(If you say no, the tool still "
                                 f"switches to peak mode by itself when the remaining number is 0.) [y/N]: ")).lower()
        peak = raw in ("y", "yes")

        def default_start():
            start = next_slot_start(datetime.now() + timedelta(seconds=SETUP_BUFFER_SECONDS))
            if peak:            # a start time that cannot run out while the next release window is open
                later = peak_min_start(datetime.now()).strftime("%H:%M")
                if to_min(later) > to_min(start):
                    start = later
            return start

        auto = (await ask("auto", f"Set the time range, 预约时长 and 预约琴型 automatically? A booking must end by "
                                  f"{LATEST_END}, so the longest allowed 预约时长 is used. [Y/n]: ")).lower()
        typed_start = ""
        if auto != "n":
            # Staggering: two groups of tabs whose start times are 5 minutes apart. When a tab's
            # time arrives it jumps 10 minutes, so the groups always change 5 minutes apart and
            # while one group changes its time the other group keeps checking.
            if n_tabs >= 2:
                ans = (await ask("stagger", "Stagger the tabs in 2 groups, 5 minutes apart, so only half of them "
                                            "change time at once? [Y/n]: ")).lower()
                if ans != "n":
                    group_b = {n for n in range(1, n_tabs + 1) if (n - 1) % 2 == 1}
                    for n in shift_by:
                        shift_by[n] = 2 * SHIFT_MINUTES
            while True:
                ans = await ask("start", f"\nStart time to book? Press Enter for the next free slot ({default_start()} now), "
                                         f"or type another start time (for example 15:30): ")
                if not ans:
                    break
                choice, err = check_start_choice(ans, datetime.now())
                if choice:
                    typed_start = choice
                    break
                print("  " + err)

        target = None
        while target is None:
            raw = await ask("target", "\nBook when remaining rooms is EXACTLY"
                            + (" (peak mode books at 1 or more rooms - just type 1)" if peak else "") + ": ")
            if raw.isdigit():
                target = int(raw)
            else:
                print("  Please type a whole number, for example 40.")

        room = None
        while True:
            raw = await ask("room", "Which room do you want? Type its number (for example 1841), "
                                    "or just press Enter if any room is fine: ")
            if raw == "":
                break
            if raw.isdigit() and 3 <= len(raw) <= 5:
                room = raw
                break
            print("  Please type the room number, for example 1841 (or just press Enter).")

        floor = DEFAULT_FLOOR
        while True:
            raw = (await ask("floor", f"Which floor do you want? Press Enter for floor {DEFAULT_FLOOR}, type another floor "
                                      f"(for example 20), or type any: ")).lower()
            if raw == "":
                break
            if raw in ("any", "off", "none"):
                floor = None
                break
            if raw.isdigit():
                floor = raw
                break
            print("  Please type a floor number like 18, or any.")

        print("\nDAILY MODE: the tool can stay open overnight. Every day at the time you choose it refreshes the "
              "tabs and starts again with these settings (the Mac must stay awake and plugged in).")
        daily_time = None
        while True:
            raw = await ask("daily", "Daily start time (for example 12:40), or press Enter for no daily mode: ")
            if raw == "":
                break
            daily_time = parse_clock(raw)
            if daily_time:
                break
            print("  Please type a time like 12:40, or just press Enter.")
        print("\niPHONE NOTIFICATIONS (free): install the app 'Bark' from the App Store, open it, and copy the key "
              "from the example link it shows (https://api.day.app/YOUR_KEY/...).\nPaste the key or the whole link. "
              "(Another free app: ntfy - type  ntfy:yourtopic .)")
        raw = await ask("notify", "Notification key (or press Enter for none): ")
        NOTIFY["bark"], NOTIFY["ntfy"] = parse_notify(raw)
        if NOTIFY["bark"] or NOTIFY["ntfy"]:
            notify("琴房监控", "Notifications work 通知正常 ✅", "passive")
            print("A test message was sent to your iPhone.")
        saved_answers = saved["answers"] if (saved and reuse) else {}
        answers["peak_auto"] = saved_answers.get("peak_auto", "y")
        answers["speed"] = "auto"                          # a manual speed is only for the current session
        answers.pop("start", None)                         # the start time is NOT saved for next time
        save_settings(answers)
        if daily_time:
            try:                                           # keep the Mac awake while the tool runs
                subprocess.Popen(["caffeinate", "-d", "-i", "-s", "-w", str(os.getpid())])
            except Exception:
                pass

        # ---- 2. all settings are done: now the tabs are set up (several at the same time)
        pages = await pages_future
        chosen = list(enumerate(pages, 1))
        loop = asyncio.get_running_loop()
        queue = asyncio.Queue()
        start_input_thread(loop, queue)

        stop = asyncio.Event()
        done = asyncio.Event()
        control = {"target": target, "paused": False, "booked": False, "shift_by": shift_by,
                   "slots": {}, "reread": False, "dead": set(),
                   "last_remaining": None, "checking": 0, "mode": None, "hold": False,
                   "last_start": None, "booking": False, "needs_reset": set(), "retime": None,
                   "url": url, "group_b": group_b,
                   "speed": answers["speed"], "history": [], "mode_since": 0.0,
                   "check_times": [], "manual": set(), "typed_start": typed_start,
                   "answers": answers, "daily_time": daily_time, "cycle_date": datetime.now().date(),
                   "peak_auto": answers["peak_auto"] != "n", "peak_by_auto": False, "zero_count": 0,
                   "room": room, "locked": set(), "wrong_rooms": 0, "room_log": [], "spawn": None,
                   "floor": floor, "peak": peak, "next_window": None, "confirm": None}
        stats = {"avg": FIRST_GUESS_CYCLE}
        busy = {n: False for n, _ in chosen}
        tasks = []

        print(f"\nAll your settings are saved. {n_tabs} tabs are open. If you need to log in, log in on one tab and "
              f"refresh the others.")
        print("Press Enter when the pages are ready - then the tabs are set up.")
        print("(While that runs you can still type  s 15:30  to change the start time: the work for the old time "
              "stops at once.)")
        await queue.get()                                   # your Enter
        listener = asyncio.create_task(safe_listener(queue, control, stop, done))

        if auto != "n":
            print("\nSetting up the tabs - several at the same time (don't touch the mouse/keyboard)...")
            t_setup = time.monotonic()
            problems = await configure_all_tabs(chosen, control, stop)
            print(f"\nThe tabs are set up ({time.monotonic() - t_setup:.0f} s).")
            if problems:
                print(f"!!! Tab(s) {problems} look wrong - please check them in Chrome (login?).")
        else:
            print("Automatic setup skipped: set the tabs yourself. (No staggering in this mode.)")
            await refresh_slots(chosen, control)

        print("\nStart time of each tab: " + ", ".join(
            f"tab {n} {control['slots'][n][0]}" if n in control["slots"] else f"tab {n} ?" for n, _ in chosen))
        print("Each tab's time is moved forward by the SYSTEM clock "
              f"({SHIFT_LEAD_SECONDS}s before its start time).")
        print(f"\nMonitoring {len(chosen)} tab(s), staggered. "
              f"Will book when remaining == {target}.")
        print(f"Floor: {floor or 'any'} | wanted room: {room or 'any'} | peak mode: {'ON' if peak else 'off'} "
              f"(recognised by itself when the remaining number is 0) | daily start: {daily_time or 'off'} | "
              f"iPhone notifications: {'on' if (NOTIFY['bark'] or NOTIFY['ntfy']) else 'off'}")
        print(f"After a booking the tool reads the room number from the notification: a room on another floor is "
              f"cancelled; a room on your floor with a higher number than {room or 'the one you set'} is shown to "
              f"you (y/n, cancelled after {CONFIRM_SECONDS} s). Type room 1841 (or just 1841) any time to change the room.")
        print("Checking speed: AUTOMATIC - it watches the distance to your target and how fast the number "
              "falls.\n(a = auto, w = slow, n = normal, f = fast  to choose the speed yourself)")
        print(HELP + "\n")
        watcher = asyncio.create_task(watch_manual_checks(chosen, control, busy, stop))

        async def run(n, pg):
            busy[n] = True                   # (already set by the scheduler)
            try:
                await check_once(n, pg, control, stop, stats)
            finally:
                busy[n] = False
                control["checking"] -= 1

        async def run_shift(n, pg, why):     # busy[n] was already set by the scheduler
            try:
                min_start = peak_min_start(datetime.now()) if control["peak"] else None
                await do_shift(n, pg, control, why, min_start=min_start)
            finally:
                busy[n] = False

        sched = {"i": 0, "announced": False, "dead_announced": False, "window_open": None, "gap": None}

        def spawn(coro):
            """Start a background task. If it fails, the tool goes on HOLD - it never crashes."""
            tasks[:] = [t for t in tasks if not t.done()]
            task = asyncio.create_task(coro)

            def finished(t):
                if t.cancelled():
                    return
                exc = t.exception()
                if exc is not None:
                    control["paused"] = True
                    control["hold"] = True
                    print(f"\n!!! A background task failed: {exc!r}")
                    print("    HOLD. Fix things by hand if needed, then type r to continue (q to quit).\n")
                    notify("⚠️ 程序出错 Tool error", f"A background task failed: {str(exc)[:80]}", "timeSensitive")
            task.add_done_callback(finished)
            tasks.append(task)

        control["spawn"] = spawn

        async def scheduler():
            while not stop.is_set():
                if daily_due(control, datetime.now()):           # a new day: refresh everything
                    if control["checking"] > 0 or any(busy.values()):
                        await asyncio.sleep(0.2)
                        continue
                    await daily_rollover(chosen, control, stop)
                    sched["announced"] = False
                    sched["dead_announced"] = False
                    sched["window_open"] = None
                    continue
                if all(n in control["dead"] for n, _ in chosen):
                    if not sched["dead_announced"]:
                        sched["dead_announced"] = True
                        control["paused"] = True
                        sched["announced"] = True
                        print(f"\nNo booking slot is left before {LATEST_END}. The tool stays open (paused).")
                        print("   Type q + Enter when you want to quit.\n")
                        if control.get("daily_time"):
                            print(f"   Daily mode: tomorrow at {control['daily_time']} it starts again by itself.\n")
                        notify("琴房监控", "No booking slot left today 今天已没有可预约时段", "passive")
                    await asyncio.sleep(0.5)
                    continue
                if control["hold"]:                  # hands-off: nothing happens until you type r
                    if not sched["announced"] and not any(busy.values()):
                        print(f"\n== HOLD ==  No checks and no automatic time changes (target is {control['target']}).")
                        print("   Edit the tabs by hand if you need to.")
                        print("   Then type r + Enter to resume, or t 60 + Enter to change the target.\n")
                        sched["announced"] = True
                    await asyncio.sleep(0.3)
                    continue

                # after a booking (reload that tab) and/or a new start time typed with  s
                if (control["needs_reset"] or control["retime"]) and not control["paused"]:
                    if control["checking"] > 0 or any(busy.values()):
                        await asyncio.sleep(0.2)               # let running work finish first
                        continue
                    await reset_and_retime(chosen, control)
                    continue

                if control.get("reread"):
                    control["reread"] = False
                    await refresh_slots(chosen, control)

                # a tab whose start time has arrived (system clock) changes its time first -
                # also while paused, so that nothing piles up and resuming is instant
                now_dt = datetime.now()
                due = None
                for n, pg in chosen:
                    if busy[n] or n in control["dead"] or n in control["locked"] or n in control["manual"]:
                        continue
                    if is_due(control, n, SHIFT_LEAD_SECONDS):
                        due = (n, pg, "system time reached the start time")
                        break
                    if needs_preshift(control, n, now_dt):      # peak mode: BEFORE the release, not during it
                        due = (n, pg, f"peak mode: start time moved before the release at "
                                      f"{next_release_time(now_dt):%H:%M}")
                        break
                if due:
                    busy[due[0]] = True
                    spawn(run_shift(*due))
                    await asyncio.sleep(0.2)
                    continue

                if control["paused"]:
                    if not sched["announced"] and control["checking"] == 0:
                        print(f"\n== PAUSED ==  Checks stopped (target is {control['target']}). "
                              f"The booking times keep updating by themselves.")
                        print("   Type r + Enter to resume, t 60 + Enter to change the target,")
                        print("   or h + Enter if you want to edit the tabs by hand (nothing changes automatically).\n")
                        sched["announced"] = True
                    await asyncio.sleep(0.3)
                    continue
                sched["announced"] = False

                # peak mode: check only in the minutes after each release (15:05-15:07, 15:10-15:12, ...)
                if control["peak"]:
                    now_dt = datetime.now()
                    if control["next_window"] and now_dt < control["next_window"]:
                        await asyncio.sleep(0.5)             # after a cancel: wait for the next release
                        continue
                    open_now = in_release_window(now_dt)
                    if open_now != sched["window_open"]:
                        sched["window_open"] = open_now
                        if open_now:
                            print(f"\n>> RELEASE WINDOW: all tabs are checking now "
                                  f"(until {RELEASE_WINDOW_SECONDS // 60} minutes after the release).\n")
                        else:
                            print(f"\n>> Window over. Waiting for the next release at "
                                  f"{next_release_time(now_dt):%H:%M}.\n")
                    if not open_now:
                        await asyncio.sleep(0.3)
                        continue

                # slow / normal / boost: your choice, or automatic. Speeding up is immediate;
                # slowing down (auto only) waits MODE_MIN_SECONDS so that it does not flip back and forth.
                wanted, note = decide_speed(control)
                mode = control["mode"]
                if mode is None or wanted != mode:
                    slower = mode is not None and SPEED_RANK[wanted] < SPEED_RANK[mode]
                    if (mode is None or not slower or control["speed"] != "auto"
                            or time.monotonic() - control["mode_since"] >= MODE_MIN_SECONDS):
                        mode = wanted
                if mode != control["mode"]:
                    control["mode"] = mode
                    control["mode_since"] = time.monotonic()
                    how = "AUTO" if control["speed"] == "auto" else "MANUAL"
                    print(f"\n>> {how} speed: {SPEED_TEXT[mode]}   ({note})\n")
                if mode != "boost" and control["checking"] > 0:      # one check at a time
                    await asyncio.sleep(0.2)
                    continue
                if (mode == "slow" and control["last_start"] is not None
                        and time.monotonic() - control["last_start"] < SLOW_INTERVAL):
                    await asyncio.sleep(0.5)                          # wait for the next slow check
                    continue

                started = False
                for _ in range(len(chosen)):
                    n, pg = chosen[sched["i"] % len(chosen)]
                    sched["i"] += 1
                    if (not busy[n] and n not in control["dead"] and n not in control["locked"]
                            and n not in control["manual"]):
                        busy[n] = True
                        control["checking"] += 1
                        control["last_start"] = time.monotonic()
                        spawn(run(n, pg))
                        started = True
                        break
                if not started:
                    await asyncio.sleep(0.2)
                    continue
                if mode == "boost":
                    usable = [n for n, _ in chosen if n not in control["dead"] and n not in control["locked"]
                              and n not in control["manual"]]
                    gap = boost_gap(control, len(usable))
                    if sched["gap"] is None or abs(gap - sched["gap"]) > max(0.05, 0.15 * sched["gap"]):
                        sched["gap"] = gap
                        print(f">> Boost: a new check starts every {gap:.2f} s (average of the last "
                              f"{len(control['check_times'])} checks: {average_check_time(control):.1f} s, "
                              f"{len(usable)} tabs)")
                    await asyncio.sleep(gap)
                else:
                    sched["gap"] = None
                    await asyncio.sleep(0.2)

        # The tool never exits by itself: whatever goes wrong, it goes on HOLD and keeps running.
        # It ends only when you type q.
        while not stop.is_set():
            try:
                await scheduler()
            except asyncio.CancelledError:
                raise
            except Exception as e:
                control["paused"] = True
                control["hold"] = True
                sched["announced"] = True
                print(f"\n!!! Unexpected problem: {e!r}")
                print(traceback.format_exc()[-700:])
                print("    HOLD. The tool keeps running - type r to try again, or q to quit.\n")
                notify("⚠️ 程序出错 Tool error", f"{str(e)[:90]} - on hold, please look at the Mac.", "timeSensitive")
                await asyncio.sleep(1.0)

        await asyncio.gather(*tasks, return_exceptions=True)
        listener.cancel()
        watcher.cancel()

        if control["booked"]:
            # keep Chrome open so you can still work on the booked page
            print("Chrome stays open so you can finish on the page.")
            print("Press Enter here when you are done (this closes Chrome).")
            await queue.get()


if __name__ == "__main__":
    while True:
        try:
            asyncio.run(main())
            break
        except KeyboardInterrupt:
            print("\nStopped with Ctrl+C.")
            break
        except Exception:
            traceback.print_exc()
            print("\n!!! The tool hit a problem it could not handle by itself.")
            if input("Press Enter to start it again, or type q + Enter to quit: ").strip().lower() == "q":
                break
