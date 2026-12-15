"""
Piano room monitor (新校区琴房) - auto tabs, fast parallel setup, interruptible retime,
staggered checks, auto time shift.

What it does:
  * Paste the booking link -> opens N tabs for you.
  * Fast parallel setup: sets 预计使用时段, 预约时长, and 预约琴型 across tabs concurrently
    with smart polling (auto-falls back to foreground mode if needed).
  * Interruptible start time: entering a new start time (s 15:30) while an earlier setup
    or time change is still running immediately cancels the outdated operation and switches
    to the new time.
  * Dynamic live tabs: type `tabs 10` (or `tabs +3` / `tabs -2`) anytime to add/close tabs
    in parallel with automatic time, duration, and 预约琴型 setup.
  * Hardware-adaptive concurrency: auto-detects Mac CPU/RAM and remembers the tuned value;
    set `conc 0` (manual unlimited) to open & configure all tabs at once with zero cap.
  * Staggered checks, auto speed, peak mode, auto cancel/recalc, daily mode, iPhone push.

Run (Mac):
  python3 piano_monitor.py
"""

import asyncio
import json
import os
import platform
import re
import subprocess
import sys
import threading
import time
import traceback
import unicodedata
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
SETUP_CONCURRENCY = 0        # 0 = all tabs in parallel (match tab count); set a positive int to cap
PROFILE_DIR = os.path.expanduser("~/piano-chrome-profile")             # Google Chrome: keeps your login
PROFILE_DIR_CHROMIUM = os.path.expanduser("~/piano-chromium-profile")  # built-in browser: keeps your login
VERSION = "0.5.3"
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
ROLLING_CHECKS = 10          # boost: the interval is calculated from the average of the last 10 checks
MIN_STEP = 0.05              # (not used any more)
# Checking speed. Three speeds:
#   slow  : ONE tab, one check every SLOW_INTERVAL seconds
#   normal: ONE tab after another (no pause)
#   boost : ALL tabs, staggered
SLOW_MARGIN = 10             # auto: less than target + 10 away -> at least normal
BOOST_MARGIN = 5             # auto: less than target + 5  away -> boost
AUTO_SEQ_ETA = 180           # auto: target reached in under 3 minutes (at the current speed of falling) -> normal
AUTO_BOOST_ETA = 45          # auto: target reached in under 45 seconds -> boost
RATE_WINDOW = 180            # seconds of readings used to measure how fast the number falls
MODE_MIN_SECONDS = 30        # auto: stay at least this long in a faster speed before slowing down
SLOW_INTERVAL = 60           # seconds between two checks in the slow speed

# Chromium flags so background tabs render & animate pickers at full speed without needing focus
CHROME_ARGS = [
    "--disable-background-timer-throttling",
    "--disable-renderer-backgrounding",
    "--disable-backgrounding-occluded-windows",
]
# =====================================================================


def detect_hardware_profile():
    """Detect Mac CPU/RAM/architecture to compute a sensible default concurrency."""
    cores = os.cpu_count() or 4
    arch = platform.machine().lower()
    ram_gb = 8
    chip = "Apple Silicon" if arch == "arm64" else "Intel Mac"
    try:
        mem_bytes = int(subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True).strip())
        ram_gb = max(4, round(mem_bytes / (1024 ** 3)))
    except Exception:
        pass
    try:
        brand = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
        if brand:
            chip = brand.replace("(R)", "").replace("(TM)", "").strip()
            if len(chip) > 26:
                chip = " ".join(chip.split()[:4])
    except Exception:
        pass

    if arch == "arm64":
        if ram_gb >= 32:
            rec = min(20, max(12, cores + 4))
        elif ram_gb >= 24:
            rec = min(14, max(10, cores + 2))
        elif ram_gb >= 16:
            rec = min(10, max(6, cores))
        else:
            rec = min(6, max(4, cores - 2))
    else:
        if ram_gb >= 32:
            rec = min(12, max(8, cores))
        elif ram_gb >= 16:
            rec = min(8, max(5, cores))
        else:
            rec = min(4, max(3, cores // 2))

    rec = max(3, min(24, int(rec)))
    return {
        "chip": chip,
        "cores": cores,
        "ram_gb": ram_gb,
        "arch": arch,
        "recommended": rec,
        "summary": f"{chip} · {cores} cores · {ram_gb}GB RAM",
    }


HW_PROFILE = detect_hardware_profile()


def effective_concurrency(control):
    """Returns 0 for unlimited (manual 0), or a positive integer cap."""
    if control.get("concurrency_mode", "auto") == "auto":
        return max(1, int(control.get("auto_concurrency") or HW_PROFILE["recommended"]))
    return max(0, int(control.get("concurrency", 0)))


def apply_concurrency(control):
    global SETUP_CONCURRENCY
    SETUP_CONCURRENCY = effective_concurrency(control)
    return SETUP_CONCURRENCY


def concurrency_label(control):
    eff = effective_concurrency(control)
    if control.get("concurrency_mode", "auto") == "auto":
        return f"auto ({eff})"
    return "0 (manual unlimited)" if eff == 0 else f"{eff} (manual)"


def auto_tune_concurrency(control, batch_size, elapsed_sec, had_fallback):
    """In auto mode, tune concurrency from observed speed and remember it for next time.
    Never modifies anything when the user chose manual concurrency (including 0)."""
    if control.get("concurrency_mode", "auto") != "auto" or batch_size < 3:
        return
    cur = int(control.get("auto_concurrency") or HW_PROFILE["recommended"])
    rec = HW_PROFILE["recommended"]
    per_tab = elapsed_sec / max(1, batch_size)
    new_val = cur
    if had_fallback or elapsed_sec > max(18.0, batch_size * 4.5):
        new_val = max(3, cur - 2)
    elif batch_size >= cur and per_tab < 1.8 and cur < min(24, rec + 4):
        new_val = cur + 1
    if new_val != cur:
        control["auto_concurrency"] = new_val
        apply_concurrency(control)
        remember(control, concurrency_mode="auto", auto_concurrency=new_val)
        print(f">> [Auto Concurrency] Adjusted recommended concurrency to {new_val} "
              f"(based on {batch_size} tabs in {elapsed_sec:.1f}s) and saved for next time.")

TIME_PATTERN = r"^(\d{2}|:)$"
DURATION_PATTERN = r"^([\d.]+\s*(小时)?|小时)$"
TYPE_PATTERN = r".+"

MODES = ["click", "locator", "scrolltop", "jsevents", "mouse", "touch", "wheel"]
WORKING_MODE = None                            # remembered once one works
BURST_CLICK_GAP = 0.065                        # seconds between burst clicks (auto-tunes if site drops clicks)
BURST_CLICK_GAP_MAX = 0.22
DEBUG_PICKER = False                           # verbose picker diagnostics
PICKER_LOCK = None                             # created in main() / GUI worker
BACKGROUND_PICKER_OK = True                    # auto-flips False if site strictly needs active tab
_BG_FAIL_STREAK = 0
_BG_EVER_OK = False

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


async def wait_until(predicate, timeout=1.5, interval=0.05):
    """Poll async `predicate()` every `interval` seconds until truthy or `timeout`."""
    deadline = time.monotonic() + timeout
    while True:
        res = await predicate()
        if res:
            return res
        if time.monotonic() >= deadline:
            return res
        await asyncio.sleep(interval)


async def is_picker_open(page):
    return await page.locator(f"{PICKER_OK} >> visible=true").count() > 0


async def dump_html(page, tab_no):
    name = f"debug_tab{tab_no}.html"
    with open(name, "w", encoding="utf-8") as f:
        f.write(await page.content())
    print(f"tab {tab_no}: saved {name} (page HTML, for debugging)")


async def close_picker(page):
    try:
        if not await is_picker_open(page):
            return
        await page.locator(PICKER_CANCEL).last.click(timeout=1200)
        await wait_until(lambda: _picker_is_closed(page), timeout=0.9, interval=0.05)
    except Exception:
        pass


async def _picker_is_closed(page):
    return not await is_picker_open(page)


# ---------------------------------------------------------------- interruption helpers

def cancel_active_time_tasks(control):
    """Immediately cancel any in-progress setup/retime batch or individual shift tasks."""
    cancelled = False
    rt = control.get("retime_task")
    if rt and not rt.done():
        rt.cancel()
        cancelled = True
    for st in list(control.get("shift_tasks", {}).values()):
        if st and not st.done():
            st.cancel()
            cancelled = True
    return cancelled


def request_retime(control, start):
    """Set a single canonical start time and immediately interrupt any outdated time configuration."""
    control["base_start"] = start
    control["retime"] = start
    control["retime_gen"] = control.get("retime_gen", 0) + 1
    return cancel_active_time_tasks(control)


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


async def drag(page, mode, x, y0, y1, slow=False):
    steps = 10 if slow else 6
    step_sleep = 0.02 if slow else 0.012
    hold_sleep = 0.24 if slow else 0.12
    if mode == "mouse":
        await page.mouse.move(x, y0)
        await page.mouse.down()
        for i in range(1, steps + 1):
            await page.mouse.move(x, y0 + (y1 - y0) * i / steps)
            await asyncio.sleep(step_sleep)
        await asyncio.sleep(hold_sleep)    # hold still so there is no flick momentum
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
                await asyncio.sleep(step_sleep)
            await asyncio.sleep(hold_sleep)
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
        await loc.scroll_into_view_if_needed(timeout=1500)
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


def _pick_col_state(items, which, target):
    cols = build_columns(items)
    if not cols:
        return None
    if which == "any":
        col = next((c for c in cols if any(matches(i["t"], target) for i in c)), None)
        if col is None:
            col = max(cols, key=len)
    else:
        col = cols[0] if which == "first" else cols[-1]
    tgt = next((i for i in col if matches(i["t"], target)), None)
    ys = selection_y(items, col, cols)
    rows = row_height(col)
    selected = tuple(i["t"] for i in col if i["orange"])
    return cols, col, tgt, ys, rows, selected


def _col_motion_sig(col, ys, rows):
    """Fingerprint of visible rows around `ys` (2px bucket) to detect whether wheel animation is still moving."""
    if ys is None:
        return ()
    near = [i for i in col if abs(i["y"] - ys) <= 3.2 * rows]
    return tuple((i["t"], round(i["y"] / 2)) for i in near)


def _estimate_delta_rows(col, sel, tgt, ys, rows, target):
    """Calculate the exact signed row distance from the currently selected item to `target`.
    Positive = target is below center (scroll down); negative = target is above center (scroll up).
    Works even when `tgt` is scrolled off the top/bottom of the visible DOM (e.g. hours 16 -> 04 or 03 -> 20)."""
    if sel is not None and tgt is not None:
        idx_diff = col.index(tgt) - col.index(sel)
        px_diff = int(round((tgt["y"] - sel["y"]) / rows))
        return idx_diff if abs(idx_diff - px_diff) <= 1 else px_diff
    if tgt is not None and ys is not None:
        return int(round((tgt["y"] - ys) / rows))
    target_n = as_number(target)
    sel_n = as_number(sel["t"]) if sel is not None else None
    if target_n is not None and sel_n is not None:
        nums = [as_number(i["t"]) for i in col]
        step_diffs = [b - a for a, b in zip(nums, nums[1:])
                      if a is not None and b is not None and abs(b - a) > 1e-9]
        if step_diffs:
            col_step = median(step_diffs)
            if abs(col_step) > 1e-9:
                est = (target_n - sel_n) / col_step
                if abs(est - round(est)) < 0.08:
                    return int(round(est))
    return None


def _plan_click_burst(delta_rows, has_stride2=True, max_stride=2, max_clicks=12):
    """Decompose `delta_rows` into the fastest exact sequence of (stride_rows, click_count).
    Example: +17 rows -> [(+2, 8), (+1, 1)]  (03 -> 19 in 8 fast 2-row clicks, then +1 to 20).
    Example: -12 rows -> [(-2, 6)]           (16 -> 04 in 6 fast 2-row clicks)."""
    if not delta_rows:
        return []
    sign = 1 if delta_rows > 0 else -1
    rem = abs(int(delta_rows))
    plan = []
    clicks_left = max_clicks
    if has_stride2 and max_stride >= 2 and rem >= 2:
        n_two = min(rem // 2, clicks_left)
        if n_two > 0:
            plan.append((sign * 2, n_two))
            rem -= n_two * 2
            clicks_left -= n_two
    if rem > 0 and clicks_left > 0:
        n_one = min(rem, clicks_left)
        plan.append((sign * 1, n_one))
    return plan


async def _wait_col_still(page, title, pattern, visible_only, which, target, expect_cols=1,
                          need_stable=2, max_wait=0.55):
    """Wait until a picker column finishes its CSS/momentum animation and stops moving."""
    deadline = time.monotonic() + max_wait
    last_sig = None
    stable = 0
    while True:
        items = await page.evaluate(GATHER_JS, [title, pattern, visible_only])
        if not items and visible_only:
            items = await page.evaluate(GATHER_JS, [title, pattern, False])
        if items:
            st = _pick_col_state(items, which, target)
            if st is not None and len(st[0]) >= expect_cols:
                _, col, _, ys, rows, selected = st
                sig = (selected, _col_motion_sig(col, ys, rows))
                if sig == last_sig:
                    stable += 1
                    if stable >= need_stable:
                        return
                else:
                    stable = 0
                    last_sig = sig
        if time.monotonic() >= deadline:
            return
        await asyncio.sleep(0.05)


async def _wait_wheel_step(page, title, pattern, visible_only, which, target, prev_sig,
                           precision=False, max_wait=None):
    """Wait for a wheel burst/drag to finish moving and settle cleanly."""
    if max_wait is None:
        max_wait = 0.75 if precision else 0.55
    need_stable = 2
    deadline = time.monotonic() + max_wait
    last_sig = None
    stable = 0
    await asyncio.sleep(0.08 if precision else 0.05)
    while True:
        items = await page.evaluate(GATHER_JS, [title, pattern, visible_only])
        if not items and visible_only:
            items = await page.evaluate(GATHER_JS, [title, pattern, False])
        if items:
            st = _pick_col_state(items, which, target)
            if st is not None:
                _, col, tgt, ys, rows, selected = st
                sig = (selected, _col_motion_sig(col, ys, rows))
                if tgt is not None and ys is not None and abs(ys - tgt["y"]) < rows * 0.35:
                    if sig == last_sig:
                        stable += 1
                        if stable >= 2:
                            return
                    else:
                        stable = 0
                        last_sig = sig
                    if time.monotonic() >= deadline:
                        return
                    await asyncio.sleep(0.05)
                    continue
                if sig != prev_sig:
                    if sig == last_sig:
                        stable += 1
                        if stable >= need_stable:
                            return
                    else:
                        stable = 0
                        last_sig = sig
        if time.monotonic() >= deadline:
            return
        await asyncio.sleep(0.05)


async def wheel_select(page, title, pattern, which, target, visible_only=False, hint=None,
                       expect_cols=1):
    """Move one picker column until `target` sits on the highlighted row.
    In `click` mode, calculates the exact row count to the target (e.g. 03 -> 20 = 17 rows ->
    8 rapid 2-row clicks + 1 exact 1-row click), fires the burst, settles once, and micro-adjusts
    only if needed (with automatic burst-gap calibration and overshoot-to-1-row protection).
    Returns True if the wheel was moved, False if `target` was already selected."""
    global WORKING_MODE, BURST_CLICK_GAP
    modes = list(MODES)
    if WORKING_MODE in modes:
        modes.remove(WORKING_MODE)
        modes.insert(0, WORKING_MODE)

    for mode in modes:
        prev = None
        last_burst = None                # (start_delta, planned_rows, total_clicks)
        max_stride = 2
        waited = 0
        for _ in range(32):
            items = await page.evaluate(GATHER_JS, [title, pattern, visible_only])
            if not items and visible_only:
                items = await page.evaluate(GATHER_JS, [title, pattern, False])
            if not items:
                if waited < 10:
                    waited += 1
                    await asyncio.sleep(0.08)
                    continue
                raise RuntimeError(f"picker '{title}' not found")
            cols = build_columns(items)
            if len(cols) < expect_cols and waited < 18:
                waited += 1
                await asyncio.sleep(0.1)
                continue
            if not cols:
                raise RuntimeError("no picker columns found")
            if which == "any":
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

            delta_rows = _estimate_delta_rows(col, sel, tgt, ys, rows, target)

            if tgt is not None:
                dy = ys - tgt["y"]
                kind, value = "tgt", tgt["y"]
                if abs(dy) < rows * 0.35:                 # already on the highlighted row
                    if prev is not None and WORKING_MODE != mode:
                        print(f"  (picker wheel works with mode '{mode}')")
                        WORKING_MODE = mode
                    return prev is not None
            else:
                direction = hint
                if direction not in ("top", "bottom") and delta_rows is not None and delta_rows != 0:
                    direction = "top" if delta_rows < 0 else "bottom"
                if direction not in ("top", "bottom"):
                    raise RuntimeError(f"option '{target}' not found in the picker")
                kind, value = "hint", selected
                sign = 1 if direction == "bottom" else -1
                dy = -sign * (abs(delta_rows) if delta_rows else 3) * rows

            # Self-calibrate after a click burst: detect overshoot (switch to 1-row) or undershoot (tune gap)
            if mode == "click" and last_burst is not None and delta_rows is not None:
                prev_delta, planned_rows, prev_clicks = last_burst
                last_burst = None
                if prev_delta * delta_rows < 0:
                    # Overshot target (e.g. bouncy wheel jumped 4 rows on a 2-row click) -> lock to 1-row stride!
                    max_stride = 1
                    BURST_CLICK_GAP = min(BURST_CLICK_GAP_MAX, round(BURST_CLICK_GAP + 0.025, 3))
                    if DEBUG_PICKER:
                        print(f"  [{title}] overshoot ({prev_delta} -> {delta_rows}); switching to 1-row steps")
                elif prev_clicks >= 2 and planned_rows >= 4:
                    actual_moved = abs(prev_delta) - abs(delta_rows)
                    if 0 < actual_moved < planned_rows * 0.72:
                        # Site's wheel animation dropped some rapid clicks -> slightly relax burst gap
                        BURST_CLICK_GAP = min(BURST_CLICK_GAP_MAX, round(BURST_CLICK_GAP + 0.035, 3))
                        if DEBUG_PICKER:
                            print(f"  [{title}] moved {actual_moved}/{planned_rows} rows; burst gap -> {BURST_CLICK_GAP:.3f}s")

            if DEBUG_PICKER:
                print(f"  [{title}] mode={mode} target={target} found={tgt is not None} "
                      f"selected={list(selected)} delta={delta_rows} stride<={max_stride} gap={BURST_CLICK_GAP:.3f}s")

            if tgt is None and mode in ("locator", "scrolltop", "jsevents"):
                break
            if prev is not None and prev[0] == kind:
                if (kind == "tgt" and abs(value - prev[1]) < 4) or (kind == "hint" and value == prev[1]):
                    break
            prev = (kind, value)
            prev_sig = (selected, _col_motion_sig(col, ys, rows))

            if mode == "click":
                if delta_rows is not None and delta_rows != 0:
                    sign = 1 if delta_rows > 0 else -1
                    # Check whether a 2-row offset sits inside the visible clickable wheel area
                    has_s2 = any(1.55 * rows <= (i["y"] - ys) * sign <= 2.55 * rows for i in col)
                    plan = _plan_click_burst(delta_rows, has_stride2=has_s2, max_stride=max_stride)
                    if not plan:
                        break
                    total_clicks = sum(cnt for _, cnt in plan)
                    planned_rows = sum(abs(st) * cnt for st, cnt in plan)
                    last_burst = (delta_rows, planned_rows, total_clicks)

                    if DEBUG_PICKER:
                        print(f"  [{title}] burst plan for delta={delta_rows}: {plan}")

                    # Fire the exact calculated burst rapidly!
                    fired = 0
                    for stride, count in plan:
                        # If single exact click onto visible target, hit target's exact center y
                        if total_clicks == 1 and tgt is not None and 0.35 * rows < abs(tgt["y"] - ys) <= 2.5 * rows:
                            click_y = tgt["y"]
                        else:
                            click_y = ys + stride * rows
                        for _ in range(count):
                            await page.mouse.click(x, click_y)
                            fired += 1
                            if fired < total_clicks:
                                await asyncio.sleep(BURST_CLICK_GAP)
                else:
                    # Unknown non-numeric distance (target scrolled off screen): probe 2 clicks of stride 2
                    side = [i for i in col if 0.35 * rows < (i["y"] - ys) * sign <= 2.5 * rows]
                    if not side:
                        break
                    step = max(side, key=lambda i: (i["y"] - ys) * sign)
                    for k in range(2):
                        await page.mouse.click(x, step["y"])
                        if k == 0:
                            await asyncio.sleep(BURST_CLICK_GAP)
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
                precision = (max_stride == 1) or (delta_rows is not None and abs(delta_rows) <= 2)
                max_step = 1.0 * rows if precision else 3.0 * rows
                chunk = max(-max_step, min(max_step, dy))
                await drag(page, mode, x, ys, ys + chunk, slow=precision)
            await _wait_wheel_step(page, title, pattern, visible_only, which, target, prev_sig,
                                   precision=(max_stride == 1))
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
    """Changing the hour refreshes the minute wheel (it jumps back to the old minute).
    Wait until the minute wheel stops changing before touching it."""
    last = None
    stable = 0
    for _ in range(18):
        items = await page.evaluate(GATHER_JS, [PICKER_TITLE, TIME_PATTERN, False]) or []
        cols = build_columns(items)
        cur = tuple((i["t"], round(i["y"])) for i in cols[-1] if i["orange"]) if len(cols) >= 2 else None
        if cur is not None and cur == last:
            stable += 1
            if stable >= 2:
                return
        else:
            stable = 0
            last = cur
        await asyncio.sleep(0.1)


async def pick_time(page, old_time, new_time, slot_index=None):
    """Switch to the start or end time (by its current text), then pick the new time."""
    try:
        await page.get_by_text(old_time, exact=True).last.click(timeout=1500)
    except Exception:
        pass
    await asyncio.sleep(0.14)
    hh, mm = new_time.split(":")
    await _wait_col_still(page, PICKER_TITLE, TIME_PATTERN, False, "first", hh,
                          expect_cols=2, need_stable=2, max_wait=0.50)
    hour_changed = await wheel_select(page, PICKER_TITLE, TIME_PATTERN, "first", hh, expect_cols=2)
    if hour_changed:
        # Minute wheel refreshes and rolls only when the hour actually changed
        await asyncio.sleep(0.22)
        await settle(page)

    async def header_matches():
        rng = await read_range(page)
        if not rng:
            return False
        if slot_index is not None:
            return rng[slot_index] == new_time
        return new_time in rng

    for attempt in range(3):
        if attempt > 0:
            await settle(page)
        await wheel_select(page, PICKER_TITLE, TIME_PATTERN, "last", mm, expect_cols=2)
        ok = await wait_until(header_matches, timeout=0.8, interval=0.06)
        if ok:
            if hour_changed:
                # Confirm no late minute-wheel snapback after hour refresh
                await asyncio.sleep(0.22)
                if await header_matches():
                    return
            else:
                return


# ---------------------------------------------------------------- automatic setup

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
    """Click the field called `label` and wait until its picker is open (fast polling)."""
    if await is_picker_open(page):
        await close_picker(page)
    loc = page.locator(f"text={label} >> visible=true").first
    attempts = [
        lambda: loc.click(timeout=2000),
        lambda: loc.click(timeout=2000, force=True),
        lambda: click_center(page, label),
    ]
    for attempt in attempts:
        try:
            await attempt()
        except Exception:
            pass
        if await wait_until(lambda: is_picker_open(page), timeout=0.9, interval=0.05):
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
    """Open the picker behind `label`, choose `target`, confirm. Verifies the page really
    shows the new value; retries up to 3 times, then tries clicking the option text directly."""
    last_err = None

    async def confirmed():
        if await is_picker_open(page):
            return False
        return True if check is None else await check(page)

    for attempt in range(1, 4):
        try:
            await open_picker(page, label)
            await wheel_select(page, label, pattern, which, target, visible_only, hint)
            await page.locator(PICKER_OK).last.click(timeout=4000)
            if await wait_until(confirmed, timeout=1.3, interval=0.06):
                return
            last_err = RuntimeError(f"page still does not show {target}")
        except Exception as e:
            last_err = e
            await close_picker(page)
            await asyncio.sleep(0.15)
        if DEBUG_PICKER:
            print(f"  [{label}] attempt {attempt} failed: {str(last_err)[:110]}")

    # last resort: click the option's text directly
    try:
        await open_picker(page, label)
        await page.get_by_text(target, exact=True).last.click(timeout=2500)
        await asyncio.sleep(0.15)
        await page.locator(PICKER_OK).last.click(timeout=4000)
        if await wait_until(confirmed, timeout=1.3, interval=0.06):
            return
    except Exception:
        await close_picker(page)
    raise last_err


async def set_range_exact(tab_no, page, new_s, new_e):
    """Open 预计使用时段 and make it exactly new_s - new_e (start first, then the end if needed)."""
    if await is_picker_open(page):
        await close_picker(page)
    if await read_main_range(page) == (new_s, new_e):
        return
    await open_picker(page, LABEL_TIME)
    await page.wait_for_selector(f"text={PICKER_TITLE}", timeout=4000)
    current = await wait_until(lambda: read_range(page), timeout=1.2, interval=0.05)
    if not current:
        raise RuntimeError("could not read the time range in the picker")
    old_s, old_e = current
    if old_s != new_s:
        await pick_time(page, old_s, new_s, slot_index=0)
    rng = await read_range(page)
    if rng and rng[1] != new_e:              # the end time did not follow the start time
        await pick_time(page, rng[1], new_e, slot_index=1)
        rng = await read_range(page)
    if rng != (new_s, new_e):
        raise RuntimeError(f"time picker ended at {rng}, wanted {(new_s, new_e)}")
    await page.locator(PICKER_OK).last.click(timeout=4000)

    async def range_confirmed():
        if await is_picker_open(page):
            return False
        return await read_main_range(page) == (new_s, new_e)

    await wait_until(range_confirmed, timeout=1.3, interval=0.06)


async def apply_plan(tab_no, page, new_s, new_e, dur_text):
    """Set time range + duration. The site refuses numbers when the range is SHORTER than the
    duration, so: a longer duration -> range first; a shorter duration -> duration first."""
    if await is_picker_open(page):
        await close_picker(page)
    new_dur = float(dur_text)
    cur_dur = await read_duration(page)
    same_dur = cur_dur is not None and abs(cur_dur - new_dur) < 1e-9

    async def do_duration():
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


def _batch_concurrency(n_tasks, parallel=True):
    """Concurrency for tab setup/retime: 0 means full parallelism (all tabs at once)."""
    if not (parallel and BACKGROUND_PICKER_OK):
        return 1
    if not SETUP_CONCURRENCY or SETUP_CONCURRENCY <= 0:
        return max(1, n_tasks)
    return min(max(1, n_tasks), SETUP_CONCURRENCY)


async def _run_with_bg_fallback(page, action_coro_factory, verify_coro_factory, parallel=True):
    """Run picker configuration in background when parallel=True; if a tab fails or does not verify,
    retry just that tab in foreground (PICKER_LOCK + bring_to_front). Only disables parallel mode if
    background pickers have never succeeded and fail 3 times in a row."""
    global BACKGROUND_PICKER_OK, _BG_FAIL_STREAK, _BG_EVER_OK
    if parallel and BACKGROUND_PICKER_OK:
        try:
            await action_coro_factory()
            if await verify_coro_factory():
                _BG_FAIL_STREAK = 0
                _BG_EVER_OK = True
                return True
        except asyncio.CancelledError:
            raise
        except Exception:
            await close_picker(page)
        # Background attempt failed or did not verify -> retry this tab in foreground under PICKER_LOCK
        async with PICKER_LOCK:
            await page.bring_to_front()
            await close_picker(page)
            await action_coro_factory()
            ok = await verify_coro_factory()
            if ok and not _BG_EVER_OK:
                _BG_FAIL_STREAK += 1
                if _BG_FAIL_STREAK >= 3:
                    BACKGROUND_PICKER_OK = False
                    print("  (switching to foreground setup mode for higher reliability)")
            return ok
    else:
        async with PICKER_LOCK:
            await page.bring_to_front()
            await action_coro_factory()
            return await verify_coro_factory()


async def setup_tab(tab_no, page, plan, parallel=True):
    new_s, new_e, dur_text = plan
    t0 = time.monotonic()
    failed = []

    async def do_all():
        await apply_plan(tab_no, page, new_s, new_e, dur_text)
        if not await check_type(page):
            # 公用琴房 is the 9th of 11 options, i.e. third from the bottom -> hint="bottom"
            await set_choice(page, LABEL_TYPE, TYPE_PATTERN, WANT_TYPE, "any", False,
                             check=check_type, hint="bottom")

    async def verify_all():
        return (await plan_applied(page, new_s, new_e, dur_text)) and (await check_type(page))

    try:
        ok = await _run_with_bg_fallback(page, do_all, verify_all, parallel=parallel)
        if not ok:
            failed.append("verify")
    except asyncio.CancelledError:
        raise
    except Exception as e:
        failed.append(str(e)[:120])
        print(f"tab {tab_no}: could not finish setup: {str(e)[:150]}")
        await close_picker(page)

    body = await page_text(page)
    rng = await read_main_range(page)
    dur = await read_duration(page)
    ok_rng = rng == (new_s, new_e)
    ok_dur = dur is not None and abs(dur - float(dur_text)) < 1e-9
    ok_type = re.search(rf"{LABEL_TYPE}\s*{WANT_TYPE}", body) is not None
    shown_type = re.search(rf"{LABEL_TYPE}\s*(\S+)", body)
    rng_txt = f"{rng[0]}-{rng[1]}" if rng else "?"
    dur_txt = f"{dur:g}小时" if dur is not None else "?"
    elapsed = time.monotonic() - t0
    print(f"tab {tab_no}: time {rng_txt} {'OK' if ok_rng else 'CHECK (wanted ' + new_s + '-' + new_e + ')'}"
          f" | duration {dur_txt} {'OK' if ok_dur else 'CHECK (wanted ' + dur_text + '小时)'}"
          f" | room type {'OK' if ok_type else 'CHECK'} (page shows: "
          f"{shown_type.group(1) if shown_type else '?'})  [{elapsed:.1f}s]")
    if failed:
        await dump_html(page, tab_no)
    return ok_rng and ok_dur and ok_type


async def setup_tabs_batch(chosen, plans, control, parallel=True):
    """Configure all tabs in `plans` concurrently (interruptible via task cancellation).
    Runs tab 1 first if WORKING_MODE is not yet known so mode probing only happens once."""
    targets = [(n, pg, plans[n]) for n, pg in chosen if plans.get(n) is not None]
    if not targets:
        return
    t0 = time.monotonic()
    first = None
    rest = targets
    if WORKING_MODE is None and len(targets) > 1:
        first = targets[0]
        rest = targets[1:]

    async def _setup_and_verify(n, pg, pl):
        ok = await setup_tab(n, pg, pl, parallel=parallel)
        rng = await read_main_range(pg)
        if not ok or rng != (pl[0], pl[1]):
            print(f"tab {n}: 时段/琴型未完全对齐目标 {pl[0]}-{pl[1]}，自动切前台重试一次...")
            ok = await setup_tab(n, pg, pl, parallel=False)
            rng = await read_main_range(pg)
        if rng == (pl[0], pl[1]):
            control["slots"][n] = rng
            control["locked"].discard(n)
            control["needs_reset"].discard(n)
        else:
            # Never leave a mismatched tab (e.g. stuck on page default 02:40) in active monitoring!
            control["slots"].pop(n, None)
            control["locked"].add(n)
            control["needs_reset"].add(n)
            print(f"tab {n}: ⚠️ 仍未对齐到 {pl[0]}-{pl[1]}（当前页面显示 {rng}），已锁定不参与监控；输入 r 或 s {pl[0]} 可重试。")

    if first is not None:
        n, pg, pl = first
        await _setup_and_verify(n, pg, pl)

    if not rest:
        return

    conc = _batch_concurrency(len(rest), parallel=parallel)
    sem = asyncio.Semaphore(conc)

    async def worker(idx, n, pg, pl):
        if conc > 1 and idx > 0:
            await asyncio.sleep(min(idx * 0.03, 0.6))
        async with sem:
            await _setup_and_verify(n, pg, pl)

    subtasks = [asyncio.create_task(worker(idx, n, pg, pl)) for idx, (n, pg, pl) in enumerate(rest)]
    try:
        await asyncio.gather(*subtasks)
    except asyncio.CancelledError:
        for t in subtasks:
            if not t.done():
                t.cancel()
        await asyncio.gather(*subtasks, return_exceptions=True)
        raise
    print(f">> Setup finished for {len(targets)} tab(s) in {time.monotonic() - t0:.1f}s.")


# ---------------------------------------------------------------- monitoring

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
    found = re.findall(rf"(?<!\d)(\d+)\s*个\s*{REMAINING_LABEL}", body)
    return int(found[-1]) if found else None


HELP = ("输入 ? / m / i 查看完整功能状态与快捷键面板 | "
        "p-暂停 h-挂起 r-继续 q-退出 | a/w/n/f-速度 | "
        "t/room/floor/s/peak/tabs/conc/stagger/setup/url/daily/notify")


def _disp_width(text):
    """Display column width in monospace Terminal (CJK = 2, ASCII = 1)."""
    w = 0
    for ch in text:
        w += 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
    return w


def _pad_col(text, width):
    pad = width - _disp_width(text)
    return text + (" " * max(2, pad))


def _short_url(url, max_len=24):
    if not url:
        return "未设置"
    u = re.sub(r"^https?://", "", url)
    return u if len(u) <= max_len else (u[:max_len - 3] + "...")


def apply_stagger_setting(control, enabled):
    """Update 2-group 5-minute stagger across all live tabs and save to settings.json."""
    chosen = control.get("chosen") or []
    control["stagger"] = bool(enabled)
    control["group_b"].clear()
    for idx, (n, _) in enumerate(chosen):
        if enabled and len(chosen) >= 2:
            control["shift_by"][n] = 2 * SHIFT_MINUTES
            if idx % 2 == 1:
                control["group_b"].add(n)
        else:
            control["shift_by"][n] = SHIFT_MINUTES
    remember(control, stagger="y" if enabled else "n")


def format_dashboard(control):
    """Render a clean, categorized one-feature-per-line live status + shortcut cheat-sheet
    covering EVERY setting in the tool."""
    # 1. Run state
    if control.get("hold"):
        run_state = "[挂起 HOLD]"
    elif control.get("paused"):
        run_state = "[已暂停·顺延]"
    else:
        run_state = "[运行中]"

    # 2. Speed
    spd_setting = control.get("speed", "auto")
    spd_mode_map = {"slow": "slow", "seq": "normal", "boost": "boost"}
    running_mode = spd_mode_map.get(control.get("mode"), "-")
    if spd_setting == "auto":
        spd_val = f"auto (当前 {running_mode})"
    else:
        spd_val = f"{spd_mode_map.get(spd_setting, spd_setting)} (手动锁定)"

    # 3. Target & last remaining
    rem = control.get("last_remaining")
    rem_txt = f"  [当前剩余 {rem}]" if rem is not None else ""
    target_val = f"t {control.get('target', '?')}{rem_txt}"

    # 4. Room & floor
    room_val = f"room {control['room']}" if control.get("room") else "room off (任意)"
    floor_val = f"floor {control['floor']}" if control.get("floor") else "floor any (任意)"

    # 5. Single canonical start time
    pending_retime = control.get("retime")
    active_slots = sorted(
        {rng[0] for n, rng in (control.get("slots") or {}).items()
         if rng and n not in (control.get("locked") or ()) and n not in (control.get("dead") or ())},
        key=to_min,
    )
    base_s = pending_retime or (active_slots[0] if active_slots else control.get("base_start"))
    if pending_retime:
        slot_val = f"s {pending_retime} (切换中)"
    elif base_s:
        stagger_active = bool(control.get("group_b")) and len(active_slots) >= 2 and (
            (to_min(active_slots[-1]) - to_min(active_slots[0])) % (24 * 60) == SHIFT_MINUTES
        )
        slot_val = f"s {base_s}" + (" (+5m)" if stagger_active else "")
    else:
        slot_val = "s 未读取"

    # 6. Peak mode
    if control.get("peak"):
        peak_val = "peak auto (当前开·自动)" if control.get("peak_by_auto") else "peak on (强制开)"
    elif control.get("peak_auto"):
        peak_val = "peak auto (当前关)"
    else:
        peak_val = "peak off (默认关闭)"

    # 7. Pending high-room confirm
    pending = control.get("confirm")
    if pending and not pending["future"].done():
        left = max(0, int(pending["deadline"] - time.monotonic()))
        confirm_val = f"[待确认] 房{pending['room']} 剩{left}s"
    else:
        confirm_val = "y / n (无待确认)"

    # 8. Tabs count
    chosen = control.get("chosen") or []
    n_tabs = len(chosen)
    n_dead = len(control.get("dead") or ())
    n_locked = len(control.get("locked") or ())
    tab_extra = []
    if n_locked:
        tab_extra.append(f"锁定{n_locked}")
    if n_dead:
        tab_extra.append(f"结束{n_dead}")
    tabs_val = f"tabs {n_tabs}" + (f" ({'/'.join(tab_extra)})" if tab_extra else "")

    # 9. Concurrency
    eff_c = effective_concurrency(control)
    if control.get("concurrency_mode", "auto") == "auto":
        conc_val = f"conc {eff_c} (自动推荐)"
    elif eff_c == 0:
        conc_val = "conc 0 (不限·全速)"
    else:
        conc_val = f"conc {eff_c} (手动固定)"

    # 10. 2-group 5-min stagger
    if control.get("stagger"):
        n_b = len(control.get("group_b") or ())
        stagger_val = f"stagger on (2组·隔{SHIFT_MINUTES}m)" if n_b else f"stagger on (隔{SHIFT_MINUTES}m)"
    else:
        stagger_val = "stagger off (同步换时)"

    # 11. Auto setup (time / duration / room type)
    setup_val = "setup on (时段/时长/琴型)" if control.get("auto_setup", True) else "setup off (纯手动)"

    # 12. Booking URL
    url_val = f"url {_short_url(control.get('url', ''))}"

    # 13. Daily restart
    daily_val = f"daily {control['daily_time']}" if control.get("daily_time") else "daily off"

    # 14. iPhone notification
    n_parts = []
    if NOTIFY.get("bark"):
        n_parts.append("Bark")
    if NOTIFY.get("ntfy"):
        n_parts.append("ntfy")
    notify_val = f"notify on ({'+'.join(n_parts)})" if n_parts else "notify off"

    sections = [
        ("【运行与抢房】", [
            ("运行状态", run_state,   "p-暂停  h-挂起手动  r-继续  q-退出"),
            ("查询速度", spd_val,     "a-auto  w-slow  n-normal  f-boost"),
            ("目标剩余", target_val,  "t <数> / 直接输数字，如 t 60"),
            ("指定房号", room_val,    "room <4位数> / 直接输4位数 / room off"),
            ("指定楼层", floor_val,   "floor <层数> / floor any"),
            ("起始时段", slot_val,    "s 15:30 · 立即打断并切换全部标签页"),
            ("高峰模式", peak_val,    "peak-开  peak off-关  peak auto-自动"),
            ("高号确认", confirm_val, "约到高房号时: y-保留  n-取消"),
        ]),
        ("【标签页与性能】", [
            ("标签页数", tabs_val,    "tabs <数> / tabs +N / tabs -N 并发增减"),
            ("并发数量", conc_val,    "conc auto / conc 0(不限) / conc <数>"),
            ("两组错峰", stagger_val, "stagger on / off · 分两组错开5分钟换时段"),
            ("自动配置", setup_val,   "setup on / off · 自动设时段/时长/公用琴房"),
        ]),
        ("【长期设置】", [
            ("琴房链接", url_val,     "url 查看完整链接 / url <新链接> 更换并重载"),
            ("每日重启", daily_val,   "daily 12:40 / daily off"),
            ("手机通知", notify_val,  "notify <Bark/ntfy> / notify off / notify test"),
        ]),
    ]

    _, note = auto_speed(control["history"], control["target"], time.monotonic())
    avg_s = average_check_time(control)

    all_rows = [row for _, rows in sections for row in rows]
    col_w = max(_disp_width(val) for _, val, _ in all_rows) + 2
    col_w = max(col_w, 28)

    lines = [
        "",
        f"==================== 琴房监控 v{VERSION} · 全部设置与快捷键 ====================",
    ]
    for sec_title, rows in sections:
        lines.append(f"  {sec_title}")
        for label, val, hint in rows:
            lines.append(f"    {label}  {_pad_col(val, col_w)}({hint})")
    lines.append("------------------------------------------------------------------------------")
    lines.append(f"  监控概览: 均耗 {avg_s:.1f}s | {note}")
    lines.append("  呼出面板: 输入 ? / m / i + 回车，随时查看全部设置并刷新状态")
    lines.append("==============================================================================")
    return "\n".join(lines)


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
        raw_words = line.split()
        words = [w.lower() for w in raw_words]
        if not words:
            continue
        cmd = {"pause": "p", "resume": "r", "hold": "h", "quit": "q", "exit": "q", "？": "?"}.get(words[0], words[0])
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
            cancel_active_time_tasks(control)
            print("Holding... (no checks and NO automatic time changes, so you can edit the tabs by hand)")
        elif cmd == "r":
            control["paused"] = False
            control["hold"] = False
            control["reread"] = True        # you may have changed times by hand: read them again
            print("Resumed.")
        elif (cmd in ("t", "target") and len(words) > 1 and words[1].isdigit()) or cmd.isdigit():
            new_t = int(words[1]) if not cmd.isdigit() else int(cmd)
            control["target"] = new_t
            control["wrong_rooms"] = 0
            if control.get("peak") and new_t > 1:
                control["peak"] = False
                control["peak_by_auto"] = False
                control["next_window"] = None
                remember(control, target=new_t, peak="n")
                print(f"Target changed to {new_t} (高峰模式已自动关闭，仅在剩余 == {new_t} 时预约)")
            else:
                remember(control, target=new_t)
                if control.get("peak"):
                    print(f"Target changed to {new_t} (注意: 当前高峰模式为 ON，剩余 1~{PEAK_AUTO_OFF_AT - 1} 间即会预约；输入 peak off 可切回精确目标)")
                else:
                    print(f"Target changed: will book when remaining == {control['target']}")
        elif cmd in ("a", "auto"):
            set_speed(control, "auto")
        elif cmd in ("w", "slow"):
            set_speed(control, "slow")
        elif cmd in ("n", "normal", "seq"):
            set_speed(control, "seq")
        elif cmd in ("f", "fast", "boost"):
            set_speed(control, "boost")
        elif cmd in ("?", "m", "menu", "k", "keys", "help", "i", "info", "status"):
            print(format_dashboard(control))
        elif cmd in ("tabs", "tab"):
            if len(words) < 2:
                print(f"Currently {len(control.get('chosen') or [])} tab(s). "
                      f"Type:  tabs 10   or   tabs +3   or   tabs -2")
                continue
            arg = words[1]
            cur_n = len(control.get("chosen") or [])
            if arg.startswith(("+", "-")) and arg[1:].isdigit():
                new_n = cur_n + int(arg)
            elif arg.isdigit():
                new_n = int(arg)
            else:
                print("Type:  tabs 10   or   tabs +3   or   tabs -2")
                continue
            new_n = max(1, min(30, new_n))
            if new_n == cur_n:
                print(f"Already running {cur_n} tab(s).")
            elif control.get("ctx") is None or control.get("chosen") is None:
                print("Browser is not ready yet.")
            else:
                remember(control, tabs=new_n)
                asyncio.create_task(adjust_live_tabs(new_n, control))
        elif cmd in ("conc", "concurrency"):
            if len(words) < 2:
                print(f"Concurrency: {concurrency_label(control)} | hardware: {HW_PROFILE['summary']} "
                      f"(recommended {HW_PROFILE['recommended']}). Type:  conc auto  |  conc 0  |  conc 8")
                continue
            arg = words[1]
            if arg == "auto":
                control["concurrency_mode"] = "auto"
                if not control.get("auto_concurrency"):
                    control["auto_concurrency"] = HW_PROFILE["recommended"]
                eff = apply_concurrency(control)
                remember(control, concurrency_mode="auto", auto_concurrency=eff)
                print(f"Concurrency set to AUTO ({eff}, remembered for next time).")
            elif arg.isdigit():
                val = max(0, min(30, int(arg)))
                control["concurrency_mode"] = "manual"
                control["concurrency"] = val
                apply_concurrency(control)
                remember(control, concurrency_mode="manual", concurrency=val)
                if val == 0:
                    print("Concurrency set to MANUAL 0 (unlimited: all tabs open & configure at once, "
                          "no automatic adjustment).")
                else:
                    print(f"Concurrency set to MANUAL {val} (fixed, no automatic adjustment).")
            else:
                print("Type:  conc auto  |  conc 0 (unlimited)  |  conc 8")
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
                remember(control, peak="n")
                print(f"PEAK mode ON (仅本次生效，下次启动仍默认关闭): checking only for "
                      f"{RELEASE_WINDOW_SECONDS // 60} minutes after each release (every {RELEASE_STEP} minutes), "
                      f"booking when 1~{PEAK_AUTO_OFF_AT - 1} rooms are free.")
        elif cmd == "daily":
            arg = words[1] if len(words) > 1 else ""
            if arg in ("off", "no", "none"):
                control["daily_time"] = None
                remember(control, daily="")
                print("Daily mode OFF.")
            elif parse_clock(arg):
                control["daily_time"] = parse_clock(arg)
                remember(control, daily=control["daily_time"])
                try:
                    subprocess.Popen(["caffeinate", "-d", "-i", "-s", "-w", str(os.getpid())])
                except Exception:
                    pass
                print(f"Daily mode ON: every day at {control['daily_time']} the tabs are refreshed and the tool "
                      f"starts again with your saved settings.")
            else:
                print("Type:  daily 12:40   (or  daily off)")
        elif cmd == "notify":
            if len(raw_words) < 2:
                cur = []
                if NOTIFY["bark"]:
                    cur.append(f"Bark ({NOTIFY['bark']})")
                if NOTIFY["ntfy"]:
                    cur.append(f"ntfy ({NOTIFY['ntfy']})")
                print("Notification: " + (" + ".join(cur) if cur else "OFF")
                      + " | Type:  notify <BarkKey或链接|ntfy:主题>  |  notify off  |  notify test")
            elif words[1] == "test":
                if NOTIFY["bark"] or NOTIFY["ntfy"]:
                    notify("琴房监控", "Test: notifications work 通知正常 ✅", "timeSensitive")
                    print("A test message was sent to your iPhone.")
                else:
                    print("No iPhone notification is set up yet. Type:  notify <BarkKey或链接>  or  notify ntfy:yourtopic")
            elif words[1] in ("off", "none", "clear"):
                NOTIFY["bark"], NOTIFY["ntfy"] = "", ""
                remember(control, notify="")
                print("iPhone notifications OFF (saved).")
            else:
                raw_key = " ".join(raw_words[1:]).strip()
                NOTIFY["bark"], NOTIFY["ntfy"] = parse_notify(raw_key)
                remember(control, notify=raw_key)
                notify("琴房监控", "Notifications updated 通知已更新 ✅", "timeSensitive")
                print(f"iPhone notifications updated & saved (Bark={NOTIFY['bark'] or '-'}, ntfy={NOTIFY['ntfy'] or '-'}). "
                      f"A test message was sent.")
        elif cmd in ("stagger", "group"):
            if len(words) < 2:
                st = "ON (2 groups, 5 min apart)" if control.get("stagger") else "OFF (all tabs same slot)"
                print(f"Stagger: {st} | Type:  stagger on  |  stagger off")
                continue
            arg = words[1]
            if arg in ("on", "y", "yes", "1"):
                apply_stagger_setting(control, True)
                print(f"Stagger ON: tabs split into 2 groups, {SHIFT_MINUTES} minutes apart (saved).")
                if control.get("auto_setup", True) and not control.get("hold"):
                    base_now = _current_base_start(control)
                    request_retime(control, base_now)
                    print(f">> Aligning tabs to {base_now} / {add_minutes(base_now, SHIFT_MINUTES)}...")
            elif arg in ("off", "n", "no", "0"):
                apply_stagger_setting(control, False)
                print("Stagger OFF: all tabs share the same start time (saved).")
                if control.get("auto_setup", True) and not control.get("hold"):
                    base_now = _current_base_start(control)
                    request_retime(control, base_now)
                    print(f">> Aligning all tabs to {base_now}...")
            else:
                print("Type:  stagger on   or   stagger off")
        elif cmd in ("setup", "autoset"):
            if len(words) < 2:
                st = "ON" if control.get("auto_setup", True) else "OFF"
                print(f"Auto setup (time/duration/公用琴房): {st} | Type:  setup on  |  setup off")
                continue
            arg = words[1]
            if arg in ("on", "y", "yes", "1"):
                control["auto_setup"] = True
                remember(control, auto="y")
                print("Auto setup ON: time range, 预约时长 & 公用琴房 will be configured automatically (saved).")
            elif arg in ("off", "n", "no", "0"):
                control["auto_setup"] = False
                remember(control, auto="n")
                print("Auto setup OFF: new/reloaded tabs will not auto-pick time/duration/琴型 (saved).")
            else:
                print("Type:  setup on   or   setup off")
        elif cmd in ("url", "link"):
            if len(raw_words) < 2:
                print(f"Current booking URL:\n  {control.get('url', '')}")
                print("To change it:  url https://...")
                continue
            new_url = raw_words[1].strip()
            if not new_url.startswith("http"):
                print("URL must start with http:// or https://")
                continue
            control["url"] = new_url
            remember(control, url=new_url)
            for n, _ in list(control.get("chosen") or []):
                if n not in control["dead"]:
                    control["needs_reset"].add(n)
            cancel_active_time_tasks(control)
            print(f"Booking URL updated & saved:\n  {new_url}")
            if control["paused"] or control["hold"]:
                print(">> All tabs marked to reload to the new URL when you type r.")
            else:
                print(">> Reloading all tabs to the new URL now...")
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
                interrupted = request_retime(control, start)
                if interrupted:
                    print(f">> New start time {start} accepted: IMMEDIATELY cancelling previous time setup "
                          f"and switching to {start}!")
                else:
                    print(f"New start time {start} accepted: all tabs will be moved to {start} now "
                          f"(if on HOLD, after you type r).")
            else:
                print(err)
        elif cmd == "q":
            print("Quitting...")
            stop.set()
            cancel_active_time_tasks(control)
            return
        else:
            print(format_dashboard(control))


SPEED_RANK = {"slow": 0, "seq": 1, "boost": 2}
SPEED_TEXT = {"slow": f"SLOW - one tab, one check every {SLOW_INTERVAL} s",
              "seq": "NORMAL - one tab after another",
              "boost": "BOOST - all tabs"}


def note_check_time(control, seconds):
    """Remember how long a (successful) check took. Only the last ROLLING_CHECKS checks count."""
    times = control["check_times"]
    times.append(seconds)
    del times[:-ROLLING_CHECKS]


def average_check_time(control):
    """The average of the last ROLLING_CHECKS checks (a first guess until the first check is done)."""
    times = control["check_times"]
    return sum(times) / len(times) if times else FIRST_GUESS_CYCLE


def boost_gap(control, n_tabs):
    """Boost: seconds between the starts of two checks."""
    return min(BOOST_MAX_GAP, max(BOOST_MIN_GAP, average_check_time(control) / max(1, n_tabs)))


def record_reading(control, value):
    """Remember every number that was read (about the last 5 minutes)."""
    now = time.monotonic()
    control["last_remaining"] = value
    control["history"] = [(t, v) for t, v in control["history"] if now - t <= 300] + [(now, value)]


def falling_rate(history, now):
    """How many rooms per SECOND the remaining number has been falling over the last RATE_WINDOW seconds."""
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
    """Pick a speed from the distance to the target and from how fast the number is falling."""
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
    """Today's date + a 'HH:MM' start time (bookings are always for today, ending by LATEST_END)."""
    h, m = map(int, hhmm.split(":"))
    return now.replace(hour=h, minute=m, second=0, microsecond=0)


def is_due(control, tab_no, seconds_early=0):
    """True when the system clock has reached (or is about to reach) this tab's start time."""
    slot = control["slots"].get(tab_no)
    if not slot:
        return False
    now = datetime.now()
    return now >= slot_start_dt(slot[0], now) - timedelta(seconds=seconds_early)


async def refresh_slots(chosen, control):
    """Read every active tab's current start/end time from the page (concurrently)."""
    async def _read(n, pg):
        if n in control["dead"] or n in control["locked"]:
            control["slots"].pop(n, None)
            return
        try:
            rng = await read_main_range(pg)
        except Exception:
            rng = None
        if rng:
            control["slots"][n] = rng
        else:
            control["slots"].pop(n, None)

    await asyncio.gather(*(_read(n, pg) for n, pg in list(chosen)))


def mark_finished(control, tab_no):
    control["dead"].add(tab_no)
    control["slots"].pop(tab_no, None)
    print(f"tab {tab_no}: no booking slot is left before {LATEST_END} - this tab is finished")


async def move_to(tab_no, page, control, new_start, why, parallel=True):
    """Set this tab to start at new_start, with the longest 预约时长 that still ends by 22:00.
    Interruptible: CancelledError propagates cleanly without pausing or alerting."""
    plan = plan_for_start(new_start)
    if plan is None:
        mark_finished(control, tab_no)
        return False
    new_s, new_e, dur_text = plan
    t0 = time.monotonic()

    async def do_move():
        await apply_plan(tab_no, page, new_s, new_e, dur_text)

    async def verify_move():
        return await plan_applied(page, new_s, new_e, dur_text)

    try:
        ok = await _run_with_bg_fallback(page, do_move, verify_move, parallel=parallel)
        if not ok:
            raise RuntimeError(f"the page does not show {new_s}-{new_e} / {dur_text}小时")
        control["slots"][tab_no] = (new_s, new_e)
        print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: {why}; now {new_s}-{new_e} ({dur_text}小时) "
              f"[{time.monotonic() - t0:.1f}s]")
        return True
    except asyncio.CancelledError:
        raise
    except Exception as e:
        await dump_html(page, tab_no)
        await close_picker(page)
        control["slots"].pop(tab_no, None)
        control["paused"] = True
        control["locked"].add(tab_no)
        control["needs_reset"].add(tab_no)
        print(f"\n!!! Tab {tab_no} could not move to {new_s}-{new_e} ({str(e)[:100]}).")
        print("    PAUSED. Fix the time on that tab by hand (or just type r: the tab is reloaded and "
              "set up again).\n")
        alert("⚠️ 修改时间失败 Time change failed", f"Tab {tab_no} could not move to {new_s}. Paused.", "timeSensitive")
        return False


async def do_shift(tab_no, page, control, why, min_start=None):
    """Move this tab to its next time slot (one step later, keeping the group's rhythm)."""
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
    else:
        start_dt = None
        ref = now + timedelta(seconds=SETUP_BUFFER_SECONDS)
        cand = ref.replace(second=0, microsecond=0) + timedelta(minutes=5 - (ref.minute % 5))

    if min_start is not None:
        while cand < min_start:
            cand += timedelta(minutes=step)

    if cand > last_dt:
        cand = last_dt if (last_dt > now + lead and (start_dt is None or start_dt < last_dt)) else None
    if cand is None or plan_for_start(cand.strftime("%H:%M")) is None:
        mark_finished(control, tab_no)
        return
    moved = await move_to(tab_no, page, control, cand.strftime("%H:%M"), why, parallel=True)
    if moved and tab_no not in control["group_b"]:
        cur_b = control.get("base_start")
        if cur_b is None or slot_start_dt(cur_b, now) <= now + timedelta(seconds=SHIFT_LEAD_SECONDS + 30):
            control["base_start"] = cand.strftime("%H:%M")


def tab_start(control, tab_no, base):
    """Start time for a tab that is set up again: ALWAYS follows the single canonical base_start
    (with +5m offset for group B when staggered), never falling back to a stale/unrelated time."""
    offset = SHIFT_MINUTES if tab_no in control["group_b"] else 0
    now = datetime.now()
    if base:
        return add_minutes(base, offset)
    saved_base = control.get("base_start")
    if saved_base and slot_start_dt(saved_base, now) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 30):
        return add_minutes(saved_base, offset)
    slot = control["slots"].get(tab_no)
    if slot and slot_start_dt(slot[0], now) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 60):
        return slot[0]
    return add_minutes(next_slot_start(now + timedelta(seconds=SETUP_BUFFER_SECONDS)), offset)


async def reset_and_retime(chosen, control, allow_reset=True):
    """Run after you type r (reload booked tabs) and/or when a new start time is chosen with `s`.
    Runs tabs concurrently and is IMMEDIATELY interruptible if a newer start time is entered."""
    base = control["retime"]
    control["retime"] = None
    if base:
        control["base_start"] = base
    reset = set(control["needs_reset"]) if allow_reset else set()
    t0 = time.monotonic()

    work = [
        (n, pg) for n, pg in list(chosen)
        if n not in control["dead"] and (
            n in reset or (base and (allow_reset or n not in control["locked"]))
        )
    ]
    if not work:
        return

    conc = _batch_concurrency(len(work), parallel=True)
    sem = asyncio.Semaphore(conc)

    async def process_tab(idx, n, pg):
        if conc > 1 and idx > 0:
            await asyncio.sleep(min(idx * 0.03, 0.6))
        async with sem:
            if n in reset:
                try:
                    await pg.goto(control["url"])
                    await wait_until(lambda: is_visible(pg, LABEL_TIME), timeout=5.0, interval=0.1)
                except asyncio.CancelledError:
                    raise
                except Exception as e:
                    control["paused"] = True
                    control["hold"] = True
                    print(f"tab {n}: could not reload the page ({str(e)[:80]}). HOLD - fix it by hand, then type r.")
                    return
                if not control.get("auto_setup", True) and not base:
                    rng = await read_main_range(pg)
                    if rng:
                        control["slots"][n] = rng
                    control["needs_reset"].discard(n)
                    control["locked"].discard(n)
                    print(f"tab {n}: reloaded (auto setup is OFF).")
                    return
                start = tab_start(control, n, base)
                plan = plan_for_start(start)
                if plan is None:
                    mark_finished(control, n)
                    control["needs_reset"].discard(n)
                    control["locked"].discard(n)
                    return
                print(f"tab {n}: reloaded, setting it up again for {plan[0]}-{plan[1]} ...")
                ok = await setup_tab(n, pg, plan, parallel=True)
                rng = await read_main_range(pg)
                if not ok or rng != (plan[0], plan[1]):
                    ok = await setup_tab(n, pg, plan, parallel=False)
                    rng = await read_main_range(pg)
                if rng == (plan[0], plan[1]):
                    control["slots"][n] = rng
                    control["needs_reset"].discard(n)
                    control["locked"].discard(n)
                else:
                    control["slots"].pop(n, None)
                    print(f"tab {n}: ⚠️ 重载后仍未对齐到 {plan[0]}-{plan[1]}，保持锁定。")
            elif base:
                if control["hold"]:
                    return
                await move_to(n, pg, control, tab_start(control, n, base), "new start time chosen", parallel=True)

    subtasks = [asyncio.create_task(process_tab(idx, n, pg)) for idx, (n, pg) in enumerate(work)]
    cancelled = False
    try:
        await asyncio.gather(*subtasks)
    except asyncio.CancelledError:
        cancelled = True
        for t in subtasks:
            if not t.done():
                t.cancel()
        await asyncio.gather(*subtasks, return_exceptions=True)
        print(">> Previous time change cancelled.")
        raise
    finally:
        if not cancelled:
            if not control["needs_reset"]:
                control["booking"] = False
            control["last_remaining"] = None
            control["history"] = []
            control["mode"] = None
            control["reread"] = False
            await refresh_slots(chosen, control)
            if base:
                print(f">> All {len(work)} tab(s) updated to base {base} in {time.monotonic() - t0:.1f}s.")


async def run_interruptible_setup(chosen, control, base, default_start_fn, stop):
    """Run initial tab setup across all tabs; if the user enters a new `s HH:MM` while setup
    is running, immediately cancel the outdated setup and restart with the new start time."""
    while not stop.is_set():
        cur_base = base if base else default_start_fn()
        control["base_start"] = cur_base
        plans = {
            n: plan_for_start(add_minutes(cur_base, SHIFT_MINUTES if n in control["group_b"] else 0))
            for n, _ in chosen
        }
        skipped = [n for n, _ in chosen if plans[n] is None]
        control["dead"].clear()
        control["dead"].update(skipped)
        if skipped:
            print(f"No slot fits before {LATEST_END} for tab(s) {skipped} - they wait for tomorrow.")
        if len(skipped) == len(chosen):
            print(f"Too late for today: a booking must end by {LATEST_END} and the shortest one is "
                  f"{min(DURATION_OPTIONS):g}小时. The tool stays open (type q to quit).")
            return
        print(f"\nPlan for base {cur_base} (obeying the {LATEST_END} limit):")
        for n, _ in chosen:
            if plans[n] is None:
                continue
            s0, e0, d0 = plans[n]
            print(f"  tab {n}: {s0}-{e0}  预约时长 {d0}小时" + ("   (group B)" if n in control["group_b"] else ""))
        active_count = len(chosen) - len(skipped)
        conc = _batch_concurrency(active_count, parallel=True)
        conc_txt = f"all {active_count} at once" if conc >= active_count else f"up to {conc} at once"
        print(f"\nConfiguring {active_count} tab(s) in parallel ({conc_txt}). "
              f"Type `s HH:MM` anytime to interrupt and switch start time...")

        rt = asyncio.create_task(setup_tabs_batch(chosen, plans, control, parallel=True))
        control["retime_task"] = rt
        try:
            await rt
            return
        except asyncio.CancelledError:
            if stop.is_set():
                return
            if control["retime"]:
                base = control["retime"]
                control["retime"] = None
                print(f"\n>> Interrupted! Switching immediately to new start time {base}...\n")
                continue
            return
        finally:
            if control.get("retime_task") is rt:
                control["retime_task"] = None


def _current_base_start(control):
    now = datetime.now()
    saved_base = control.get("base_start")
    if saved_base and slot_start_dt(saved_base, now) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 30):
        return saved_base
    if control.get("slots"):
        valid = [
            s for n, (s, _) in control["slots"].items()
            if n not in control.get("locked", ()) and slot_start_dt(s, now) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 30)
        ]
        if valid:
            return min(valid, key=to_min)
    start = next_slot_start(now + timedelta(seconds=SETUP_BUFFER_SECONDS))
    if control.get("peak"):
        later = peak_min_start(now).strftime("%H:%M")
        if to_min(later) > to_min(start):
            start = later
    return start


async def configure_new_tab(tab_no, page, plan, control, busy):
    """Reliably configure time range, duration, AND 预约琴型=公用琴房 on a dynamically added tab."""
    ready_ok = False
    try:
        async def form_ready():
            return (await is_visible(page, LABEL_TIME)) and (await is_visible(page, LABEL_TYPE))

        await wait_until(form_ready, timeout=12.0, interval=0.1)
        await asyncio.sleep(0.25)

        ok = await setup_tab(tab_no, page, plan, parallel=True)
        type_ok = await check_type(page)
        plan_ok = await plan_applied(page, *plan)

        if not (ok and type_ok and plan_ok):
            print(f"tab {tab_no}: time/duration or 预约琴型 not applied in background, retrying in foreground...")
            await setup_tab(tab_no, page, plan, parallel=False)
            type_ok = await check_type(page)

        if not type_ok:
            print(f"tab {tab_no}: fixing 预约琴型 -> {WANT_TYPE} in foreground...")
            async with PICKER_LOCK:
                await page.bring_to_front()
                await close_picker(page)
                await set_choice(
                    page, LABEL_TYPE, TYPE_PATTERN, WANT_TYPE, "any", False,
                    check=check_type, hint="bottom"
                )
            type_ok = await check_type(page)

        rng = await read_main_range(page)
        if rng:
            control["slots"][tab_no] = rng

        if type_ok:
            ready_ok = True
            print(f"tab {tab_no}: ready (time + duration + {WANT_TYPE} verified) - joined monitoring.")
        else:
            print(f"tab {tab_no}: WARNING 预约琴型 is still not {WANT_TYPE}; tab stays locked - check Chrome.")
        return ready_ok
    except asyncio.CancelledError:
        control["needs_reset"].add(tab_no)
        raise
    except Exception as e:
        print(f"tab {tab_no}: new tab setup failed ({str(e)[:110]}) - tab stays locked.")
        return False
    finally:
        if ready_ok:
            control["locked"].discard(tab_no)
        if tab_no in busy:
            busy[tab_no] = False


async def adjust_live_tabs(target_n, control):
    """True parallel batch add/remove of Chrome tabs while running."""
    tab_lock = control["tab_lock"]
    chosen = control["chosen"]
    busy = control["busy"]
    ctx = control["ctx"]

    async with tab_lock:
        cur_n = len(chosen)
        if target_n == cur_n:
            return

        if target_n > cur_n:
            add_count = target_n - cur_n
            url = control["url"]
            stagger = control.get("stagger", True)
            need_config = control.get("auto_setup", True)
            base = _current_base_start(control) if need_config else None

            next_no = max((n for n, _ in chosen), default=0) + 1
            new_nos = [next_no + i for i in range(add_count)]
            cur_len_start = len(chosen)

            plans = {}
            for offset_idx, n in enumerate(new_nos):
                busy[n] = True if need_config else False
                if need_config:
                    control["locked"].add(n)
                control["shift_by"][n] = (2 * SHIFT_MINUTES) if stagger else SHIFT_MINUTES
                if stagger and (cur_len_start + offset_idx) % 2 == 1:
                    control["group_b"].add(n)
                if need_config:
                    plans[n] = plan_for_start(
                        add_minutes(base, SHIFT_MINUTES if n in control["group_b"] else 0)
                    )

            eff_conc = apply_concurrency(control)
            sem = asyncio.Semaphore(eff_conc) if eff_conc > 0 else None

            async def open_and_setup_one(n):
                async def _work():
                    pg = await ctx.new_page()
                    chosen.append((n, pg))
                    chosen.sort(key=lambda item: item[0])
                    await pg.goto(url, wait_until="domcontentloaded", timeout=25000)
                    if not need_config:
                        return True
                    plan = plans.get(n)
                    if plan is None:
                        mark_finished(control, n)
                        control["locked"].discard(n)
                        busy[n] = False
                        return True
                    return await configure_new_tab(n, pg, plan, control, busy)

                try:
                    if sem is not None:
                        async with sem:
                            return await _work()
                    return await _work()
                except Exception as e:
                    print(f"tab {n}: could not open/configure ({str(e)[:100]})")
                    busy.pop(n, None)
                    control["locked"].discard(n)
                    return False

            t0 = time.monotonic()
            print(f">> Adding {add_count} tab(s) in parallel (concurrency={concurrency_label(control)})...")
            results = await asyncio.gather(*(open_and_setup_one(n) for n in new_nos), return_exceptions=True)
            elapsed = time.monotonic() - t0
            had_fail = any(r is not True for r in results)
            print(f">> Added {add_count} tab(s) in {elapsed:.1f}s (total now: {len(chosen)} tab(s)).")
            if need_config:
                auto_tune_concurrency(control, add_count, elapsed, had_fail)
        else:
            remove_count = cur_n - target_n
            removed = 0
            pages_to_close = []
            for _ in range(remove_count):
                if len(chosen) <= 1:
                    break
                idx = len(chosen) - 1
                for i in range(len(chosen) - 1, -1, -1):
                    if chosen[i][0] not in control["locked"]:
                        idx = i
                        break
                n, pg = chosen.pop(idx)
                busy.pop(n, None)
                st = control.get("shift_tasks", {}).pop(n, None)
                if st and not st.done():
                    st.cancel()
                for s_key in ("dead", "locked", "manual", "needs_reset", "group_b"):
                    control[s_key].discard(n)
                control["slots"].pop(n, None)
                control["shift_by"].pop(n, None)
                pages_to_close.append(pg)
                removed += 1

            await asyncio.gather(*(pg.close() for pg in pages_to_close), return_exceptions=True)
            print(f">> Closed {removed} tab(s) in parallel (total now: {len(chosen)} tab(s)).")


def room_candidates(text, digits):
    """Room numbers (numbers with `digits` digits) in a page text."""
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
    cmode = a.get("concurrency_mode", "auto")
    if cmode == "manual":
        cval = a.get("concurrency", "0")
        conc_txt = "0 (unlimited)" if str(cval) == "0" else f"{cval} (manual)"
    else:
        cval = a.get("auto_concurrency") or HW_PROFILE["recommended"]
        conc_txt = f"auto ({cval})"
    auto_txt = "off" if a.get("auto", "y").lower() == "n" else "on"
    stag_txt = "off" if a.get("stagger", "y").lower() == "n" else "on (2 groups, 5m)"
    return [f"  link: {a.get('url', '?')[:60]}   tabs: {a.get('tabs') or DEFAULT_TABS}   concurrency: {conc_txt}",
            f"  auto setup: {auto_txt}   stagger: {stag_txt}   "
            f"peak mode: {'auto' if a.get('peak_auto') == 'y' else 'off (默认关闭)'}",
            f"  exact remaining number: {a.get('target', '?')}   room: {a.get('room') or 'any'}   "
            f"floor: {a.get('floor') or DEFAULT_FLOOR}",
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
    control["peak"] = False
    control["peak_auto"] = a.get("peak_auto", "n").strip().lower() in ("y", "yes")
    control["peak_by_auto"] = False
    control["zero_count"] = 0
    control["speed"] = a.get("speed", "auto")


def auto_peak_check(control, remaining):
    """Recognise peak time by itself: remaining 0 twice -> peak ON; plenty of rooms (>= PEAK_AUTO_OFF_AT) -> peak OFF."""
    if remaining == 0:
        if not control.get("peak_auto"):
            return
        control["zero_count"] += 1
        if not control["peak"] and control["zero_count"] >= PEAK_AUTO_ZEROS:
            control["peak"] = True
            control["peak_by_auto"] = True
            control["next_window"] = None
            print("\n>> The remaining number is 0 - that is PEAK time. PEAK mode is ON now (automatically): "
                  f"checking only right after each release (every {RELEASE_STEP} minutes), booking when 1~{PEAK_AUTO_OFF_AT - 1} rooms are free.\n")
            notify("琴房监控", "Remaining number is 0: peak mode switched on 已自动进入高峰模式", "passive")
    else:
        control["zero_count"] = 0
        if control["peak"] and remaining >= PEAK_AUTO_OFF_AT:
            was_auto = control.get("peak_by_auto", False)
            control["peak"] = False
            control["peak_by_auto"] = False
            if not was_auto:
                remember(control, peak="n")
            print(f"\n>> 当前剩余 {remaining} 间 (>= {PEAK_AUTO_OFF_AT})，非高峰期，已自动退出高峰模式！"
                  f"将严格按目标 remaining == {control['target']} 预约。\n")
            notify("琴房监控", f"当前剩余 {remaining} 间，已自动退出高峰模式", "passive")


def daily_due(control, now):
    """True once on every new day, when the daily start time has come."""
    daily = control.get("daily_time")
    if not daily or control["cycle_date"] >= now.date():
        return False
    return to_min(now.strftime("%H:%M")) >= to_min(daily)


def day_start(control):
    """The start time for a new day: the next free slot."""
    now = datetime.now()
    start = next_slot_start(now + timedelta(seconds=SETUP_BUFFER_SECONDS))
    if control["peak"]:
        later = peak_min_start(now).strftime("%H:%M")
        if to_min(later) > to_min(start):
            start = later
    return start


async def daily_rollover(chosen, control):
    """A new day: back to the settings you chose, refresh every tab and set it up again in parallel."""
    today = datetime.now().date()
    control["cycle_date"] = today
    print(f"\n=== NEW DAY ({today}): refreshing the tabs and starting again with your saved settings ===")
    apply_base(control)
    for key in ("dead", "locked", "needs_reset", "slots"):
        control[key].clear()
    control.update({"retime": None, "booking": False, "confirm": None, "history": [], "mode": None,
                    "wrong_rooms": 0, "next_window": None, "last_remaining": None, "booked": False,
                    "paused": False, "hold": False, "rolled": True})
    base = day_start(control)
    control["base_start"] = base
    problems = []

    async def reload_one(n, pg):
        plan = plan_for_start(add_minutes(base, SHIFT_MINUTES if n in control["group_b"] else 0))
        if plan is None:
            mark_finished(control, n)
            return None
        try:
            await pg.goto(control["url"])
            await wait_until(lambda: is_visible(pg, LABEL_TIME), timeout=6.0, interval=0.1)
            return (n, plan)
        except Exception as e:
            print(f"tab {n}: could not reload ({str(e)[:80]})")
            problems.append(n)
            return None

    results = await asyncio.gather(*(reload_one(n, pg) for n, pg in chosen))
    plans = {n: pl for item in results if item is not None for n, pl in [item]}
    await setup_tabs_batch(chosen, plans, control, parallel=True)
    await refresh_slots(chosen, control)
    for n, _ in chosen:
        if n in plans and n not in control["slots"]:
            problems.append(n)

    if problems:
        control["paused"] = True
        print(f"\n!!! Tab(s) {problems} could not be prepared (is the login still valid?). "
              f"PAUSED - look at Chrome, then type r.\n")
        alert("⚠️ 新的一天 new day: problem", f"Tab {problems} not ready - maybe login expired. Please check Chrome.")
    else:
        print(f"=== ready: target {control['target']}, room {control['room'] or 'any'}, floor {control['floor'] or 'any'}, "
              f"peak mode {'ON' if control['peak'] else 'off'} ===\n")
        notify("琴房监控", f"New day {today}: ready, target {control['target']} room {control['room'] or 'any'} 新的一天已准备好", "passive")


def room_floor(room):
    """1841 -> '18', 2211 -> '22'."""
    return room[:-2] if len(room) >= 3 else ""


def judge_room(room, wanted, floor, peak):
    if floor and room_floor(room) != floor:
        return "wrong_floor"
    if not wanted or room == wanted:
        return "keep"
    if int(room) > int(wanted):
        return "ask"
    return "keep" if peak else "recalc"


def should_book(control, remaining, target):
    if remaining is None:
        return False
    if control["peak"]:
        # Safety guard: peak mode is ONLY for scarce releases (1 ~ PEAK_AUTO_OFF_AT-1 rooms).
        # Never misfire when plenty of rooms (e.g. 263) are available!
        return 1 <= remaining < PEAK_AUTO_OFF_AT
    return remaining == target


def in_release_window(now):
    sec = (now.minute % RELEASE_STEP) * 60 + now.second
    return sec < RELEASE_WINDOW_SECONDS or sec >= RELEASE_STEP * 60 - RELEASE_EARLY_SECONDS


def next_release_time(now):
    base = now.replace(second=0, microsecond=0)
    return base + timedelta(minutes=RELEASE_STEP - (now.minute % RELEASE_STEP))


def peak_min_start(now):
    release = next_release_time(now)
    window_end = release + timedelta(seconds=RELEASE_WINDOW_SECONDS)
    ref = window_end + timedelta(seconds=SHIFT_LEAD_SECONDS + 1)
    return ref.replace(second=0, microsecond=0) + timedelta(minutes=5 - (ref.minute % 5))


def in_preshift_phase(now):
    if in_release_window(now):
        return False
    until = (next_release_time(now) - now).total_seconds()
    return RELEASE_EARLY_SECONDS < until <= PEAK_PRESHIFT_SECONDS


def needs_preshift(control, tab_no, now):
    if not control["peak"] or not in_preshift_phase(now):
        return False
    slot = control["slots"].get(tab_no)
    return bool(slot) and slot_start_dt(slot[0], now) < peak_min_start(now)


async def read_booked_room(page, digits, before):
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
    return await page.locator(f'text="{label}" >> visible=true').count() > 0


async def click_label(page, label):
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
    if attempt > 1:
        await page.goto(control["url"])
        await asyncio.sleep(1.0)
    await click_label(page, "关闭")
    await asyncio.sleep(0.8)

    if not await is_visible_exact(page, "取消预约"):
        if not await click_label(page, "我的预约"):
            raise RuntimeError("could not find the button 我的预约")
        await asyncio.sleep(1.5)

    if not await is_visible_exact(page, "取消预约"):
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

    if room not in await page_text(page):
        if attempt > 1:
            print("   (the latest record is not that room any more - it is probably cancelled already)")
            return
        raise RuntimeError(f"the latest booking record is not room {room} - I will not cancel it")

    url_before = page.url
    clicked = False
    for sel in ('p.single-btn:has-text("取消预约")', '.order-btn >> text="取消预约"'):
        try:
            await page.locator(f"{sel} >> visible=true").first.click(timeout=2500)
            clicked = True
            break
        except Exception:
            pass
    if not clicked and not await click_label(page, "取消预约"):
        raise RuntimeError("could not click 取消预约")

    confirmed = False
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

    for _ in range(16):
        await asyncio.sleep(0.5)
        if await page.locator(".mint-msgbox-wrapper >> visible=true").count() > 0:
            continue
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
    await wait_until(lambda: is_visible(page, LABEL_TIME), timeout=5.0, interval=0.1)
    plan = plan_for_start(tab_start(control, tab_no, None))
    if plan is None:
        mark_finished(control, tab_no)
        return
    print(f"tab {tab_no}: page reloaded, setting it up again for {plan[0]}-{plan[1]} ...")
    await setup_tab(tab_no, page, plan, parallel=True)
    rng = await read_main_range(page)
    if rng:
        control["slots"][tab_no] = rng


def booked_ok(tab_no, control, room, wanted, remaining):
    control["needs_reset"].add(tab_no)
    control["locked"].add(tab_no)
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
    peak = control["peak"]
    try:
        if decision == "ask":
            if await ask_keep(control, tab_no, room, wanted):
                booked_ok(tab_no, control, room, wanted, n_booked)
                return
            decision = "declined"

        after = "continue"
        if decision == "wrong_floor":
            print(f"\n>>> Tab {tab_no}: booked room {room}, but that is floor {room_floor(room)}, "
                  f"not floor {control['floor']}. Cancelling it.")
            after = "window" if peak else "pause"
        elif peak:
            print(f"    Cancelling room {room}.")
            after = "window"
        else:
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
        control["history"] = []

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
        control["paused"] = True
        print(f"\n!!! Tab {tab_no}: could not cancel room {room} by itself ({str(e)[:110]}).")
        print("    PAUSED. Cancel it by hand in Chrome (我的预约 -> 取消预约 -> 确定), then type r.\n")
        alert(f"⚠️ 取消失败 Cancel failed (room {room})", "Please cancel it by hand in Chrome, then type r.", "critical")


async def after_booking(tab_no, page, control, n_booked, before):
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
    while not stop.is_set():
        for n, pg in list(chosen):
            try:
                if busy.get(n) or n in control["locked"] or n in control["dead"]:
                    continue
                visible = await pg.locator(f"text={REMAINING_LABEL} >> visible=true").count() > 0
                if visible and n not in control["manual"]:
                    await read_manual_popup(n, pg, control)
                elif not visible and n in control["manual"]:
                    control["manual"].discard(n)
            except Exception:
                pass
        await asyncio.sleep(0.5)


async def read_manual_popup(tab_no, page, control):
    control["manual"].add(tab_no)
    value = await read_remaining(page)
    if value is not None:
        record_reading(control, value)
        auto_peak_check(control, value)
        print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: you checked by hand: remaining = {value}")


async def safe_listener(queue, control, stop, done):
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
            if tab_no not in control["manual"]:
                await read_manual_popup(tab_no, page, control)
            return
        await page.click(FIND_BUTTON, timeout=15000)
        state = await wait_state(page)

        if state == "expired":
            await do_shift(tab_no, page, control, "website says the start time expired")
            return

        remaining = await read_remaining(page)
        target = control["target"]
        if remaining is not None:
            record_reading(control, remaining)
            auto_peak_check(control, remaining)

        if (should_book(control, remaining, target) and not control["booking"] and not control["paused"]
                and not control["hold"] and is_due(control, tab_no, 1)):
            print(f"tab {tab_no}: remaining = {remaining}, but this tab's start time has arrived - "
                  f"moving its time instead of booking")
            await page.locator(CLOSE_BUTTON).last.click(timeout=5000)
            await do_shift(tab_no, page, control, "system time reached the start time")
            return

        if (should_book(control, remaining, target) and not control["booking"] and not control["paused"]
                and not control["hold"]):
            control["booking"] = True
            print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: 命中条件，准备预约! "
                  f"remaining = {remaining} | target = {target} | peak = {'ON' if control['peak'] else 'off'}")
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
        try:
            await page.locator(f"text={REMAINING_LABEL} >> visible=true").first.wait_for(state="hidden", timeout=3000)
        except Exception:
            pass

        cycle = time.monotonic() - t0
        stats["avg"] = 0.7 * stats["avg"] + 0.3 * cycle
        note_check_time(control, cycle)
        print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: remaining = {remaining}  "
              f"(check took {cycle:.1f}s)")
    except asyncio.CancelledError:
        raise
    except Exception as e:
        print(f"tab {tab_no}: error (will retry): {str(e)[:120]}")
        try:
            await page.locator(CLOSE_BUTTON).last.click(timeout=1500)
        except Exception:
            pass


async def main():
    global PICKER_LOCK, SETUP_CONCURRENCY
    PICKER_LOCK = asyncio.Lock()
    print(f"琴房监控 Piano Room Monitor  v{VERSION}  ({HW_PROFILE['summary']}, recommended concurrency: {HW_PROFILE['recommended']})")

    async with async_playwright() as p:
        ctx = None
        while ctx is None:
            last_error = None
            for channel, folder in (("chrome", PROFILE_DIR), (None, PROFILE_DIR_CHROMIUM)):
                try:
                    options = dict(headless=False, no_viewport=True,
                                   args=CHROME_ARGS,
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

        url = ""
        while not url.startswith("http"):
            url = await ask("url", "Paste the booking website link: ")
        n_in = await ask("tabs", f"How many tabs? [{DEFAULT_TABS}]: ")
        n_tabs = max(1, int(n_in)) if n_in.isdigit() else DEFAULT_TABS

        saved_a = saved["answers"] if (saved and isinstance(saved.get("answers"), dict)) else {}
        saved_auto_c = int(saved_a["auto_concurrency"]) if str(saved_a.get("auto_concurrency", "")).isdigit() and int(saved_a["auto_concurrency"]) >= 1 else HW_PROFILE["recommended"]
        if reuse and "concurrency_mode" in saved_a:
            conc_mode = saved_a["concurrency_mode"] if saved_a["concurrency_mode"] in ("auto", "manual") else "auto"
            auto_conc = saved_auto_c
            manual_conc = int(saved_a["concurrency"]) if str(saved_a.get("concurrency", "")).isdigit() else 0
            c_disp = f"auto ({auto_conc})" if conc_mode == "auto" else ("0 (unlimited)" if manual_conc == 0 else str(manual_conc))
            print(f"Concurrency for tabs?  -> {c_disp}   (saved)")
        else:
            raw_c = (await async_input(
                f"Concurrency for opening & configuring tabs? Press Enter for AUTO (recommended {saved_auto_c} for this Mac),\n"
                f"  type 0 for unlimited (all tabs at once, no interference), or type a number [auto]: "
            )).strip().lower()
            if raw_c == "" or raw_c == "auto":
                conc_mode = "auto"
                auto_conc = saved_auto_c
                manual_conc = 0
            elif raw_c.isdigit():
                conc_mode = "manual"
                auto_conc = saved_auto_c
                manual_conc = max(0, min(30, int(raw_c)))
            else:
                conc_mode = "auto"
                auto_conc = saved_auto_c
                manual_conc = 0
        answers["concurrency_mode"] = conc_mode
        answers["auto_concurrency"] = str(auto_conc)
        answers["concurrency"] = str(manual_conc)
        eff_conc = auto_conc if conc_mode == "auto" else manual_conc
        SETUP_CONCURRENCY = eff_conc

        open_sem = asyncio.Semaphore(eff_conc) if eff_conc > 0 else None

        async def open_tab(first_page=None):
            async def _go():
                pg = first_page or await ctx.new_page()
                await pg.goto(url, wait_until="domcontentloaded", timeout=30000)
                return pg
            if open_sem is not None:
                async with open_sem:
                    return await _go()
            return await _go()

        blank = ctx.pages[0] if ctx.pages else None
        jobs = [open_tab(blank)] + [open_tab() for _ in range(n_tabs - 1)]
        pages_future = asyncio.ensure_future(asyncio.gather(*jobs))

        shift_by = {n: SHIFT_MINUTES for n in range(1, n_tabs + 1)}
        group_b = set()
        if reuse:
            peak = False
            peak_auto_choice = saved_a.get("peak_auto", "n") == "y"
            answers["peak"] = "n"
            print(f"Peak mode (高峰模式)  -> {'auto (自动识别)' if peak_auto_choice else 'n (默认关闭)'}")
        else:
            raw = (await async_input(
                f"\n是否开启高峰模式 (PEAK mode)? 每 {RELEASE_STEP} 分钟放号窗口抢房\n"
                f"  直接按回车默认 n (关闭) | 输入 y 开启本次高峰模式 | 输入 auto 剩余0自动开启 [n/y/auto]: "
            )).strip().lower()
            peak = raw in ("y", "yes")
            peak_auto_choice = (raw == "auto")
            answers["peak"] = "n"   # 永远不把高峰模式持久化为 y，确保下次启动默认仍为关闭

        def default_start():
            start = next_slot_start(datetime.now() + timedelta(seconds=SETUP_BUFFER_SECONDS))
            if peak:
                later = peak_min_start(datetime.now()).strftime("%H:%M")
                if to_min(later) > to_min(start):
                    start = later
            return start

        auto = (await ask("auto", f"Set the time range, 预约时长 and 预约琴型 automatically? A booking must end by "
                                  f"{LATEST_END}, so the longest allowed 预约时长 is used. [Y/n]: ")).lower()
        typed_start = ""
        stagger_on = False
        if auto != "n":
            if n_tabs >= 2:
                ans = (await ask("stagger", "Stagger the tabs in 2 groups, 5 minutes apart, so only half of them "
                                            "change time at once? [Y/n]: ")).lower()
                stagger_on = ans != "n"
                if stagger_on:
                    group_b = {n for n in range(1, n_tabs + 1) if (n - 1) % 2 == 1}
                    for n in shift_by:
                        shift_by[n] = 2 * SHIFT_MINUTES
            else:
                stagger_on = saved_a.get("stagger", "y").lower() != "n"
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
                            + (" (peak mode books at 1~9 rooms - just type 1)" if peak else "") + ": ")
            if raw.isdigit():
                target = int(raw)
            else:
                print("  Please type a whole number, for example 40.")
        if peak and target > 1:
            peak = False
            answers["peak"] = "n"
            print(f"  >> 提示: 你设置了精确目标 target = {target}，已自动关闭上次残留的高峰模式，仅在剩余 == {target} 时预约。")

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
        answers["peak"] = "n"
        answers["peak_auto"] = "y" if peak_auto_choice else "n"
        answers["speed"] = "auto"
        answers.pop("start", None)
        save_settings(answers)
        if daily_time:
            try:
                subprocess.Popen(["caffeinate", "-d", "-i", "-s", "-w", str(os.getpid())])
            except Exception:
                pass

        # ---- 2. wait for user login, then start command listener BEFORE initial setup so `s HH:MM` can interrupt it
        pages = await pages_future
        chosen = list(enumerate(pages, 1))
        input(f"\nAll your settings are saved. {n_tabs} tabs are open. If you need to log in, log in on one tab and "
              f"refresh the others.\nPress Enter when the pages are ready - then the tabs are set up...")

        loop = asyncio.get_running_loop()
        queue = asyncio.Queue()
        start_input_thread(loop, queue)

        stop = asyncio.Event()
        done = asyncio.Event()
        busy = {n: False for n, _ in chosen}
        control = {"target": target, "paused": False, "booked": False, "shift_by": shift_by,
                   "slots": {}, "reread": False, "dead": set(),
                   "last_remaining": None, "checking": 0, "mode": None, "hold": False,
                   "last_start": None, "booking": False, "needs_reset": set(), "retime": None,
                   "base_start": None,
                   "retime_gen": 0, "retime_task": None, "shift_tasks": {},
                   "url": url, "group_b": group_b,
                   "speed": answers["speed"], "history": [], "mode_since": 0.0,
                   "check_times": [], "manual": set(),
                   "answers": answers, "daily_time": daily_time, "cycle_date": datetime.now().date(),
                   "peak_auto": answers["peak_auto"] == "y", "peak_by_auto": False, "zero_count": 0,
                   "room": room, "locked": set(), "wrong_rooms": 0, "room_log": [], "spawn": None,
                   "floor": floor, "peak": peak, "next_window": None, "confirm": None,
                   "ctx": ctx, "chosen": chosen, "busy": busy, "tab_lock": asyncio.Lock(),
                   "auto_setup": auto != "n", "stagger": stagger_on,
                   "concurrency_mode": conc_mode, "auto_concurrency": auto_conc, "concurrency": manual_conc}
        apply_concurrency(control)
        stats = {"avg": FIRST_GUESS_CYCLE}
        tasks = []

        # Start listener early so `s HH:MM` or `q` works immediately during initial setup!
        listener = asyncio.create_task(safe_listener(queue, control, stop, done))

        if auto != "n":
            base = None
            if typed_start:
                choice, err = check_start_choice(typed_start, datetime.now())
                if choice:
                    base = choice
                else:
                    print(f"Your start time {typed_start} is not possible any more ({err.lower()}) - "
                          f"using the next free slot instead.")
            t_setup0 = time.monotonic()
            bg_before = BACKGROUND_PICKER_OK
            await run_interruptible_setup(chosen, control, base, default_start, stop)
            auto_tune_concurrency(control, len(chosen), time.monotonic() - t_setup0, bg_before and not BACKGROUND_PICKER_OK)
        else:
            print("Automatic setup skipped: set the tabs yourself. (No staggering in this mode.)")

        if stop.is_set():
            listener.cancel()
            return

        await refresh_slots(chosen, control)
        print("\nStart time of each tab: " + ", ".join(
            f"tab {n} {control['slots'][n][0]}" if n in control["slots"] else f"tab {n} ?" for n, _ in chosen))
        print("Each tab's time is moved forward by the SYSTEM clock "
              f"({SHIFT_LEAD_SECONDS}s before its start time).")
        print(f"\nMonitoring {len(chosen)} tab(s), staggered. "
              f"Will book when remaining == {target}.")
        peak_desc = "ON" if peak else ("auto" if control["peak_auto"] else "off")
        print(f"Floor: {floor or 'any'} | wanted room: {room or 'any'} | peak mode: {peak_desc} | "
              f"daily start: {daily_time or 'off'} | "
              f"iPhone notifications: {'on' if (NOTIFY['bark'] or NOTIFY['ntfy']) else 'off'}")
        print(format_dashboard(control) + "\n")
        watcher = asyncio.create_task(watch_manual_checks(chosen, control, busy, stop))

        async def run(n, pg):
            busy[n] = True
            try:
                await check_once(n, pg, control, stop, stats)
            finally:
                if n in busy:
                    busy[n] = False
                control["checking"] = max(0, control["checking"] - 1)

        async def run_shift(n, pg, why):
            try:
                min_start = peak_min_start(datetime.now()) if control["peak"] else None
                await do_shift(n, pg, control, why, min_start=min_start)
            except asyncio.CancelledError:
                pass
            finally:
                if n in busy:
                    busy[n] = False
                control["shift_tasks"].pop(n, None)

        sched = {"i": 0, "announced": False, "dead_announced": False, "window_open": None, "gap": None}

        def spawn(coro):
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
            return task

        control["spawn"] = spawn

        async def scheduler():
            while not stop.is_set():
                if daily_due(control, datetime.now()):
                    if control["checking"] > 0 or any(busy.values()):
                        await asyncio.sleep(0.2)
                        continue
                    await daily_rollover(chosen, control)
                    sched["announced"] = False
                    sched["dead_announced"] = False
                    sched["window_open"] = None
                    continue
                if chosen and all(n in control["dead"] for n, _ in list(chosen)):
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
                if control["hold"]:
                    if not sched["announced"] and not any(busy.values()):
                        print(f"\n== HOLD ==  No checks and no automatic time changes (target is {control['target']}).")
                        print("   Edit the tabs by hand if you need to.")
                        print("   Then type r + Enter to resume, or t 60 + Enter to change the target.\n")
                        sched["announced"] = True
                    await asyncio.sleep(0.3)
                    continue

                # Interruptible reset & retime: `s HH:MM` applies immediately (unless on HOLD);
                # booked/needs_reset tabs reload on resume (not paused).
                need_retime_now = bool(control["retime"]) or (bool(control["needs_reset"]) and not control["paused"])
                if need_retime_now:
                    if control["checking"] > 0 or any(busy.values()):
                        await asyncio.sleep(0.1)
                        continue
                    rt = asyncio.create_task(reset_and_retime(chosen, control, allow_reset=not control["paused"]))
                    control["retime_task"] = rt
                    try:
                        await rt
                    except asyncio.CancelledError:
                        if stop.is_set():
                            raise
                        # Interrupted by a newer `s HH:MM` -> immediately loop to apply the new time
                    finally:
                        if control.get("retime_task") is rt:
                            control["retime_task"] = None
                    continue

                if control.get("reread"):
                    control["reread"] = False
                    await refresh_slots(chosen, control)

                now_dt = datetime.now()
                due = None
                for n, pg in list(chosen):
                    if busy.get(n) or n in control["dead"] or n in control["locked"] or n in control["manual"]:
                        continue
                    if is_due(control, n, SHIFT_LEAD_SECONDS):
                        due = (n, pg, "system time reached the start time")
                        break
                    if needs_preshift(control, n, now_dt):
                        due = (n, pg, f"peak mode: start time moved before the release at "
                                      f"{next_release_time(now_dt):%H:%M}")
                        break
                if due:
                    busy[due[0]] = True
                    control["shift_tasks"][due[0]] = spawn(run_shift(*due))
                    await asyncio.sleep(0.1)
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

                if control["peak"]:
                    now_dt = datetime.now()
                    if control["next_window"] and now_dt < control["next_window"]:
                        await asyncio.sleep(0.5)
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
                if mode != "boost" and control["checking"] > 0:
                    await asyncio.sleep(0.2)
                    continue
                if (mode == "slow" and control["last_start"] is not None
                        and time.monotonic() - control["last_start"] < SLOW_INTERVAL):
                    await asyncio.sleep(0.5)
                    continue

                snapshot_chosen = list(chosen)
                if not snapshot_chosen:
                    await asyncio.sleep(0.2)
                    continue
                started = False
                for _ in range(len(snapshot_chosen)):
                    n, pg = snapshot_chosen[sched["i"] % len(snapshot_chosen)]
                    sched["i"] += 1
                    if (not busy.get(n) and n not in control["dead"] and n not in control["locked"]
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
                    usable = [n for n, _ in snapshot_chosen if n not in control["dead"] and n not in control["locked"]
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

        while not stop.is_set():
            try:
                await scheduler()
            except asyncio.CancelledError:
                if stop.is_set():
                    break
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
