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
import http.client
import json
import os
import platform
import re
import select
import signal
import socket
import ssl
import subprocess
import sys
import threading
import time
import traceback
import unicodedata
import urllib.parse
from concurrent.futures import ThreadPoolExecutor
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
LABEL_DATE = "预计使用日期"
DATE_PICKER_TITLE = "请选择使用日期"
LABEL_TIME = "预计使用时段"
LABEL_DURATION = "预约时长"
LABEL_TYPE = "预约琴型"
EARLIEST_START = "07:00"     # piano rooms open at 07:00 each day
LATEST_END = "22:00"         # a booking must end by this time
DURATION_OPTIONS = [2, 1.5, 1, 0.5]   # hours, longest first (the options of 预约时长)
SETUP_BUFFER_SECONDS = 60    # setting up takes a while, so start slots a little in the future
WANT_TYPE = "公用琴房"
SHIFT_MINUTES = 5
SHIFT_LEAD_SECONDS = 10      # start moving a tab's time this many seconds BEFORE its start time
DEFAULT_TABS = 3             # auto mode default (API-first: Tab 1 armed + Tab 2 relay + Tab 3 backup)
AUTO_TABS_API = 3            # lightweight tabs when API is primary
AUTO_TABS_BROWSER = 16       # auto-expanded tabs when running pure browser fallback
API_STALL_SECONDS = 4.5      # if API returns nothing for 4.5s in boost, tabs immediately step in
API_STALL_RESET_SECONDS = 12.0  # if API stays completely silent for 12s, trigger recovery
API_AUTOSCALE_UP_DELAY = 15.0   # continuous API downtime before auto-expanding tabs to 16
API_AUTOSCALE_DOWN_DELAY = 45.0 # stable API uptime before auto-shrinking excess tabs back to 3
RELAY_LEAD_SECONDS = 25      # pre-arm next-slot tab 25s before current slot expires (0ms booking handoff)
API_QUEUE_SIZE = 5           # pre-fetch this many future 5-min API templates into the sliding magazine
PRECAL_MAX_LEAD = 10         # pre-booking room calibration: max lead above target (STRICT <= 10)
PRECAL_MIN_LEAD = 4          # pre-booking room calibration: min headroom so cancel finishes before target hits
PRECAL_MIN_SLOT_LEAD_SECONDS = 150  # forbid pre-cal if < 150s (2.5m) before slot start (prevents 15-min lock)
PRECAL_RELEASE_BLOCK_AFTER = 90     # forbid pre-cal for 90s after each 5-min late-cancel release (:00/:05/...)
PRECAL_RELEASE_BLOCK_BEFORE = 15    # forbid pre-cal for 15s right before each 5-min late-cancel release
PRECAL_MAX_DEVIATION = 8            # max credible offset (rooms) from expected room; larger -> invalid & ignored
PRECAL_RETRY_COOLDOWN = 45.0        # cooldown seconds before retrying an invalid/failed pre-cal probe
SETUP_CONCURRENCY = 0        # 0 = all tabs in parallel (match tab count); set a positive int to cap
PROFILE_DIR = os.path.expanduser("~/piano-chrome-profile")             # Google Chrome: keeps your login
PROFILE_DIR_CHROMIUM = os.path.expanduser("~/piano-chromium-profile")  # built-in browser: keeps your login
VERSION = "0.8.1"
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
FIRST_GUESS_CYCLE = 4.0      # seconds; only used until the first check has been measured
BOOST_MAX_GAP = 0.50         # boost: max gap between launches (never slower than 2/s in boost)
BOOST_MIN_GAP = 0.04         # boost: min gap between launches (up to 25/s when rate/API allows)
ROLLING_CHECKS = 30          # boost: rolling window of pure query RTTs
DEFAULT_API_RATE = 5.0       # direct API auto target rate (checks/sec, zero-congestion sweet spot)
DEFAULT_BROWSER_RATE_MIN = 5.0   # browser auto target rate floor when enough tabs exist
DEFAULT_BROWSER_RATE_MAX = 12.0  # browser auto target rate ceiling
STANDBY_TABS_RESERVE = 2     # keep 2 standby tabs idle when usable >= 6 to prevent full-busy stalls
GAP_FILL_SILENCE = 0.65      # if no check returns for 0.65s in boost, immediately fire 1 standby probe
GAP_FILL_COOLDOWN = 0.35     # minimum interval between gap-fill probes
DIAG_LOG_DIR = os.path.expanduser("~/.piano-monitor/logs")
DIAG_LATEST_FILE = os.path.expanduser("~/.piano-monitor/latest_diag.log")
MIN_STEP = 0.05              # (not used any more)
# Checking speed. Three speeds:
#   slow  : ONE tab, one check every SLOW_INTERVAL seconds
#   normal: ONE tab after another (no pause)
#   boost : ALL tabs, staggered
SLOW_MARGIN = 10             # auto: less than target + 10 away -> at least normal
BOOST_MARGIN = 7             # auto: less than target + 7  away -> boost (warms up ahead of lead shot)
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
        pass

DATE_PATTERN = r"^(\d{4}[-/.年])?\d{1,2}[-/.月]\d{1,2}日?(\s*[\(（]?周[一二三四五六日天][\)）]?)?$"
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

_CHILD_PROCS = []
_EXIT_WATCHDOG = None


class _ShutdownRequested(BaseException):
    """Internal signal for clean immediate exit (Command+Q / Ctrl+C / Chrome closed)."""


def _start_caffeinate():
    try:
        proc = subprocess.Popen(["caffeinate", "-d", "-i", "-s", "-w", str(os.getpid())])
        _CHILD_PROCS.append(proc)
        return proc
    except Exception:
        return None


def _terminate_child_procs():
    for proc in list(_CHILD_PROCS):
        try:
            if proc.poll() is None:
                proc.terminate()
        except Exception:
            pass
    _CHILD_PROCS.clear()


def _arm_exit_watchdog(seconds=3.5):
    """Guarantee process exits cleanly within `seconds` during teardown even if Playwright/Chrome hangs on macOS."""
    global _EXIT_WATCHDOG
    if _EXIT_WATCHDOG is not None:
        return
    def _force_exit():
        _terminate_child_procs()
        try:
            sys.stdout.flush()
            sys.stderr.flush()
        except Exception:
            pass
        os._exit(0)
    t = threading.Timer(seconds, _force_exit)
    t.daemon = True
    t.start()
    _EXIT_WATCHDOG = t


def _cancel_exit_watchdog():
    global _EXIT_WATCHDOG
    if _EXIT_WATCHDOG is not None:
        try:
            _EXIT_WATCHDOG.cancel()
        except Exception:
            pass
        _EXIT_WATCHDOG = None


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


EARLIEST_START_MIN = to_min(EARLIEST_START)                                  # 07:00
LATEST_END_MIN = to_min(LATEST_END)
LAST_START_MIN = LATEST_END_MIN - int(round(min(DURATION_OPTIONS) * 60))     # 21:30


class DateNotAvailableError(RuntimeError):
    """Raised when the requested booking date is not present in the site's date picker."""


class PageNotReadyError(RuntimeError):
    """Raised when a tab stays broken (`暂无数据` / `-- 至 --`) and needs close+reopen, NOT foreground picker retry."""


def fmt_date_short(d):
    """Format a date as MM-DD (matching the booking page display, e.g. 11-27)."""
    return f"{d.month:02d}-{d.day:02d}"


def fmt_date_cn(d):
    """Format a date as M月D日 (matching the date picker display, e.g. 11月27日)."""
    return f"{d.month}月{d.day}日"


def parse_booking_date(text, now=None):
    """Parse 'today'/'tomorrow'/'+1'/'11-28'/'11月28日'/'1128' into a datetime.date (or None)."""
    if now is None:
        now = datetime.now()
    t = text.strip().lower()
    if t in ("today", "0", "今天", "今日"):
        return now.date()
    if t in ("tomorrow", "tmr", "+1", "1", "明天", "明日"):
        return now.date() + timedelta(days=1)
    if t in ("+2", "2", "后天"):
        return now.date() + timedelta(days=2)
    m = re.fullmatch(r"(\d{1,2})[-/.月](\d{1,2})日?", t)
    if m:
        mo, dy = int(m.group(1)), int(m.group(2))
    elif re.fullmatch(r"\d{4}", t):
        mo, dy = int(t[:2]), int(t[2:])
    else:
        return None
    for year_offset in (0, 1):
        try:
            cand = now.date().replace(year=now.year + year_offset, month=mo, day=dy)
            if cand >= now.date() - timedelta(days=1):
                return cand
        except ValueError:
            pass
    return None


def next_slot_start(dt):
    """The next 5-minute mark strictly after `dt`  (20:00 -> 20:05, 20:32 -> 20:35)."""
    return from_min((dt.hour * 60 + dt.minute) // 5 * 5 + 5)


def earliest_slot_for_date(now, booking_date):
    """Earliest valid 'HH:MM' start time on `booking_date` (>= EARLIEST_START, <= LAST_START_MIN),
    or None if no booking slot is left before LATEST_END on that date."""
    if booking_date > now.date():
        return EARLIEST_START
    if booking_date < now.date():
        return None
    ref = now + timedelta(seconds=SETUP_BUFFER_SECONDS)
    if ref.date() > booking_date:
        return None
    nxt_min = ((ref.hour * 60 + ref.minute) // 5 + 1) * 5
    start_min = max(EARLIEST_START_MIN, nxt_min)
    if start_min > LAST_START_MIN:
        return None
    return from_min(start_min)


def default_date_and_start(now, peak=False, booking_date=None):
    """Return (booking_date, start_hhmm). Automatically rolls over to tomorrow 07:00
    when no booking slot is left before 22:00 today."""
    bdate = booking_date if (booking_date is not None and booking_date >= now.date()) else now.date()
    start = earliest_slot_for_date(now, bdate)
    if start is not None and peak and bdate == now.date():
        later_dt = peak_min_start(now)
        if later_dt.date() > bdate or to_min(later_dt.strftime("%H:%M")) > LAST_START_MIN:
            start = None
        else:
            later = later_dt.strftime("%H:%M")
            if to_min(later) > to_min(start):
                start = later
    if start is None:
        bdate = now.date() + timedelta(days=1)
        start = EARLIEST_START
    return bdate, start


def plan_for_start(start):
    """(start, end, duration text) with the LONGEST duration that still ends by 22:00,
    e.g. 07:00 -> 09:00 (2小时), 20:05 -> 21:35 (1.5小时), 21:05 -> 21:35 (0.5小时).
    None if before EARLIEST_START or not even the shortest duration fits before LATEST_END."""
    s0 = to_min(start)
    if s0 < EARLIEST_START_MIN:
        return None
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


def check_start_choice(text, now, booking_date=None):
    """Check a start time typed by the user for `booking_date`. Returns (start, None) or (None, reason)."""
    start = parse_clock(text)
    if start is None:
        return None, "Please type a time like 07:00 or 15:30."
    if to_min(start) % 5 != 0:
        return None, "The minutes must be a multiple of 5 (for example 07:00 or 15:30)."
    if to_min(start) < EARLIEST_START_MIN:
        return None, f"Piano rooms open at {EARLIEST_START} - the earliest possible start is {EARLIEST_START}."
    bdate = booking_date if booking_date is not None else now.date()
    earliest = earliest_slot_for_date(now, bdate)
    if earliest is None:
        return None, f"No booking slot is left before {LATEST_END} on {fmt_date_short(bdate)} (use `date tomorrow` first)."
    if to_min(start) < to_min(earliest):
        return None, f"That is too early for {fmt_date_short(bdate)} - the earliest possible start is {earliest}."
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
    bgs = control.get("bg_setup_task")
    if bgs and not bgs.done():
        bgs.cancel()
        cancelled = True
    control["bg_setup_task"] = None
    cancel_api_magazine_loader(control)
    return cancelled


def request_retime(control, start):
    """Set a single canonical start time and immediately interrupt any outdated time configuration."""
    control["base_start"] = start
    control["retime"] = start
    control["retime_gen"] = control.get("retime_gen", 0) + 1
    invalidate_api_template(control, "切换日期/时段")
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
                        if DEBUG_PICKER:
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


async def read_room_type(page):
    """Read the currently selected value shown next to '预约琴型' on the main form."""
    try:
        val = await page.evaluate("""(label) => {
            const leaves = [...document.querySelectorAll('body *')].filter(e =>
                e.children.length === 0 && (e.textContent || '').trim() === label);
            for (const el of leaves) {
                const r = el.getBoundingClientRect();
                if (r.width === 0 || r.height === 0) continue;
                let row = el.parentElement;
                for (let d = 0; d < 4 && row && row !== document.body; d++) {
                    const txt = (row.innerText || '').replace(/\\s+/g, ' ').trim();
                    if (txt.length > label.length && txt.length < 80) {
                        const rest = txt.replace(label, '').trim();
                        if (rest) return rest;
                    }
                    row = row.parentElement;
                }
            }
            return null;
        }""", LABEL_TYPE)
        if val:
            return val
    except Exception:
        pass
    m = re.search(rf"{LABEL_TYPE}\s*(\S+)", await page_text(page))
    return m.group(1) if m else None


async def check_type(page):
    cur = await read_room_type(page)
    if cur is not None:
        return WANT_TYPE in cur
    return re.search(rf"{LABEL_TYPE}\s*{WANT_TYPE}", await page_text(page)) is not None


async def ensure_room_type(page):
    """Ensure 预约琴型 is set to WANT_TYPE (公用琴房). Retries wheel + direct text click."""
    if await check_type(page):
        return True
    await set_choice(page, LABEL_TYPE, TYPE_PATTERN, WANT_TYPE, "any", False,
                     check=check_type, hint="bottom")
    return await check_type(page)


async def read_main_date(page):
    """Read '预计使用日期' (e.g. '11-27', '2026-11-27', '11月27日') -> (month, day) or None."""
    m = re.search(rf"{LABEL_DATE}\s*(?:\d{{4}}[-/.年])?(\d{{1,2}})[-/.月](\d{{1,2}})日?", await page_text(page))
    return (int(m.group(1)), int(m.group(2))) if m else None


async def check_date(page, target_date):
    md = await read_main_date(page)
    return md == (target_date.month, target_date.day)


async def set_booking_date(page, target_date):
    """Open '预计使用日期' picker, select `target_date` (e.g. 11月29日 / 2026-11-29 / 11-29), and confirm.
    Raises DateNotAvailableError if the picker does not offer `target_date`."""
    if target_date is None:
        return
    if await is_picker_open(page):
        await close_picker(page)
    if await check_date(page, target_date):
        return

    want_re = re.compile(
        rf"^(?:{target_date.year}[-/.年])?0?{target_date.month}[-/.月]0?{target_date.day}日?(?:\s*[\(（]?周[一二三四五六日天][\)）]?)?$"
    )
    last_err = None

    async def gather_date_items():
        for title_try in (DATE_PICKER_TITLE, "使用日期"):
            it = await page.evaluate(GATHER_JS, [title_try, DATE_PATTERN, False])
            if it:
                return title_try, it
        return None

    async def confirmed():
        if await is_picker_open(page):
            return False
        return await check_date(page, target_date)

    for attempt in range(1, 4):
        try:
            await open_picker(page, LABEL_DATE)
            found = await wait_until(gather_date_items, timeout=1.2, interval=0.05)
            if not found:
                raise RuntimeError(f"picker '{DATE_PICKER_TITLE}' not found")
            matched_title, items = found
            match_item = next((i for i in items if want_re.fullmatch(i["t"])), None)
            if match_item is None:
                avail = [i["t"] for i in items]
                await close_picker(page)
                raise DateNotAvailableError(
                    f"日期选择器中暂无 {fmt_date_cn(target_date)} (当前可选: {', '.join(avail) or '无'})"
                )
            exact_opt = match_item["t"]
            if not match_item.get("orange"):
                if len({i["t"] for i in items}) >= 2:
                    await wheel_select(page, matched_title, DATE_PATTERN, "first", exact_opt, False)
                else:
                    await page.get_by_text(exact_opt, exact=True).last.click(timeout=2000)
                await asyncio.sleep(0.14)
            await page.locator(PICKER_OK).last.click(timeout=4000)
            if await wait_until(confirmed, timeout=1.5, interval=0.06):
                await asyncio.sleep(0.22)  # let site refresh time range options for the new date
                return
            last_err = RuntimeError(f"page still does not show date {fmt_date_short(target_date)}")
        except DateNotAvailableError:
            raise
        except Exception as e:
            last_err = e
            await close_picker(page)
            await asyncio.sleep(0.15)
        if DEBUG_PICKER:
            print(f"  [{LABEL_DATE}] attempt {attempt} failed: {str(last_err)[:110]}")

    # Last resort: click the date text directly
    try:
        await open_picker(page, LABEL_DATE)
        found = await gather_date_items()
        items = found[1] if found else []
        match_item = next((i for i in items if want_re.fullmatch(i["t"])), None)
        if match_item is None:
            await close_picker(page)
            raise DateNotAvailableError(f"日期选择器中暂无 {fmt_date_cn(target_date)}")
        await page.get_by_text(match_item["t"], exact=True).last.click(timeout=2500)
        await asyncio.sleep(0.18)
        await page.locator(PICKER_OK).last.click(timeout=4000)
        if await wait_until(confirmed, timeout=1.5, interval=0.06):
            await asyncio.sleep(0.22)
            return
    except DateNotAvailableError:
        raise
    except Exception:
        await close_picker(page)
    raise last_err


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
            await asyncio.sleep(0.12)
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
    retry just that tab in foreground (PICKER_LOCK + bring_to_front). Never retries foreground on
    closed pages or PageNotReadyError (`暂无数据` / `-- 至 --`)."""
    global BACKGROUND_PICKER_OK, _BG_FAIL_STREAK, _BG_EVER_OK
    if page is None or page.is_closed():
        raise PageNotReadyError("标签页已关闭")
    if parallel and BACKGROUND_PICKER_OK:
        try:
            await action_coro_factory()
            if await verify_coro_factory():
                _BG_FAIL_STREAK = 0
                _BG_EVER_OK = True
                return True
        except (asyncio.CancelledError, DateNotAvailableError, PageNotReadyError):
            raise
        except Exception as e:
            if page.is_closed() or "has been closed" in str(e) or "TargetClosed" in str(e):
                raise
            await close_picker(page)
        # Background attempt failed or did not verify -> retry this tab in foreground under PICKER_LOCK
        if page.is_closed():
            raise PageNotReadyError("标签页已关闭")
        async with PICKER_LOCK:
            if page.is_closed():
                raise PageNotReadyError("标签页已关闭")
            await page.bring_to_front()
            await close_picker(page)
            await action_coro_factory()
            ok = await verify_coro_factory()
            if ok and not _BG_EVER_OK:
                _BG_FAIL_STREAK += 1
                if _BG_FAIL_STREAK >= 3:
                    BACKGROUND_PICKER_OK = False
            return ok
    else:
        async with PICKER_LOCK:
            if page.is_closed():
                raise PageNotReadyError("标签页已关闭")
            await page.bring_to_front()
            await action_coro_factory()
            return await verify_coro_factory()


CHECK_PAGE_HEALTH_JS = r"""
() => {
  const url = String(location.href || '');
  const body = (document.body && document.body.innerText) ? document.body.innerText.replace(/\s+/g, ' ').trim() : '';
  const lowUrl = url.toLowerCase();
  if (/(login|cas\/|oauth|sso|authorize)/.test(lowUrl) && !lowUrl.includes('musical-room-order')) {
    return { status: 'login', reason: 'login_redirect', url: url };
  }
  if (document.querySelector('.noDataPic') || body.includes('暂无数据') || body.includes('请联系管理员')) {
    return { status: 'broken', reason: '暂无数据' };
  }
  if (body.includes('502 Bad Gateway') || body.includes('504 Gateway') || body.includes('503 Service')
      || body.includes('网络异常') || body.includes('系统异常') || body.includes('加载失败')) {
    return { status: 'broken', reason: '页面报错' };
  }
  const hasTimeLabel = body.includes('预计使用时段');
  const hasTypeLabel = body.includes('预约琴型');
  const hasQueryBtn = body.includes('自动分配查询');
  const hasRealRange = /\d{2}:\d{2}\s*至\s*\d{2}:\d{2}/.test(body);
  const hasDashRange = /--\s*至\s*--/.test(body);
  if (hasTimeLabel && hasTypeLabel && hasQueryBtn && hasRealRange && !hasDashRange) {
    return { status: 'ready', reason: 'ok' };
  }
  if (hasDashRange) {
    return { status: 'loading_dash', reason: '时段未加载(--至--)' };
  }
  if (!body) {
    return { status: 'blank', reason: '空白页' };
  }
  return { status: 'loading', reason: '表单未就绪' };
}
"""


async def check_page_health(page):
    try:
        if page.is_closed():
            return {"status": "closed", "reason": "closed"}
        res = await page.evaluate(CHECK_PAGE_HEALTH_JS)
        return res if isinstance(res, dict) else {"status": "loading", "reason": "eval"}
    except Exception as e:
        if page.is_closed() or "closed" in str(e) or "TargetClosed" in str(e):
            return {"status": "closed", "reason": "closed"}
        return {"status": "broken", "reason": str(e)[:40]}


async def ensure_booking_page_ready(page, url, tab_no, control=None, max_reloads=1, wait_timeout=5.5, force_reload=False):
    """Wait for the booking SPA to load its real form (`HH:MM 至 HH:MM` + `预约琴型` + `自动分配查询`).
    Does at most `max_reloads` (default 1) quick reload — NEVER loops endlessly pretending a broken
    tab is working; caller closes & reopens a brand-new tab via `replace_broken_tab()` if still broken!"""
    if not url and control:
        url = control.get("url")
    diag = control.get("diag") if control else None
    try:
        tab_seed = int(re.sub(r"\D", "", str(tab_no)) or "0")
    except Exception:
        tab_seed = 0

    for attempt in range(max_reloads + 1):
        if page.is_closed():
            return False
        if force_reload and attempt == 0 and url:
            if control:
                detach_decrypt_host(control, page, f"tab {tab_no} 异常刷新")
            try:
                await page.goto(url, wait_until="domcontentloaded", timeout=20000)
            except Exception as e:
                if page.is_closed() or "closed" in str(e) or "TargetClosed" in str(e):
                    return False

        deadline = time.monotonic() + wait_timeout
        last_reason = "表单未就绪"
        broken_seen = 0
        while True:
            if page.is_closed():
                return False
            st = await check_page_health(page)
            code = st.get("status")
            last_reason = st.get("reason") or code or "unknown"
            if code == "ready":
                return True
            if code in ("login", "closed"):
                if code == "login" and diag:
                    diag.log_anomaly(tab_no, "LOGIN_REDIRECT", st.get("url", ""))
                return False
            if code == "broken":
                broken_seen += 1
                if broken_seen >= 2:
                    break  # Instant bail on `.noDataPic` / `暂无数据` without wasting 5.5s!
            else:
                broken_seen = 0
            if time.monotonic() >= deadline:
                break
            await asyncio.sleep(0.15)

        if attempt >= max_reloads or not url or page.is_closed():
            if diag:
                diag.log_anomaly(tab_no, "PAGE_LOAD_FAIL", f"{last_reason} (after {attempt} reloads)")
            return False

        delay = 0.45 + 0.45 * attempt + (tab_seed % 5) * 0.2
        print(f"tab {tab_no}: 页面异常({last_reason}) -> 刷新 ({attempt + 1}/{max_reloads})")
        if diag:
            diag.log_tab(tab_no, "auto_reload_broken", f"{last_reason} ({attempt + 1}/{max_reloads})")
        await asyncio.sleep(delay)
        if page.is_closed():
            return False
        if control:
            detach_decrypt_host(control, page, f"tab {tab_no} 自动刷新")
        try:
            await page.goto(url, wait_until="domcontentloaded", timeout=20000)
        except Exception as e:
            if page.is_closed() or "closed" in str(e) or "TargetClosed" in str(e):
                return False
    return False


async def replace_broken_tab(tab_no, old_page, control, why="刷新失败"):
    """Close a wedged/broken Chrome tab (`-- 至 --` / `暂无数据` / reload fail) and open a brand-new
    fresh tab in its place keeping the same `tab_no`, WITHOUT interrupting remaining-count polling!
    Returns the new healthy `Page` object, or `None` if unable to recover."""
    if not control or control.get("browser_closed") or control.get("force_quit"):
        return None
    ctx = None
    try:
        ctx = old_page.context if (old_page is not None and not old_page.is_closed()) else None
    except Exception:
        ctx = None
    if ctx is None:
        ctx = control.get("ctx")
    if ctx is None:
        return None
    url = control.get("url")
    if not url:
        return None

    diag = control.get("diag")
    if diag:
        diag.log_tab(tab_no, "replace_broken_start", why)
    print(f">> tab {tab_no}: 刷新失败({why}) -> 关闭故障页并重开新页")

    # Open the replacement tab FIRST so closing `old_page` never leaves Chrome with 0 open pages!
    try:
        new_pg = await ctx.new_page()
    except Exception as e:
        if diag:
            diag.log_anomaly(tab_no, "REPLACE_NEW_PAGE_FAIL", str(e)[:120])
        return None

    # Swap into `control["chosen"]` in-place
    chosen = control.get("chosen")
    if chosen is not None:
        replaced = False
        for i, (cn, cpg) in enumerate(chosen):
            if cn == tab_no:
                chosen[i] = (tab_no, new_pg)
                replaced = True
                break
        if not replaced:
            chosen.append((tab_no, new_pg))
            chosen.sort(key=lambda item: item[0])

    # Clear armed / decrypt references pointing to old_page, then close old_page silently
    if control.get("armed_tab") == tab_no:
        control["armed_tab"] = None
    if control.get("next_armed_tab") == tab_no:
        control["next_armed_tab"] = None
    if old_page is not None:
        detach_decrypt_host(control, old_page, f"tab {tab_no} 关闭重开")
        control.setdefault("closing_pages", set()).add(id(old_page))
        try:
            if not old_page.is_closed():
                await old_page.close()
        except Exception:
            pass

    try:
        await new_pg.goto(url, wait_until="domcontentloaded", timeout=22000)
        ok = await ensure_booking_page_ready(new_pg, url, tab_no, control=control, max_reloads=1, wait_timeout=6.0)
        if ok:
            if diag:
                diag.log_tab(tab_no, "recovered", f"replaced_broken_tab:{why}")
            print(f">> tab {tab_no}: 新页已就绪")
            return new_pg
        if diag:
            diag.log_anomaly(tab_no, "REPLACE_NOT_READY", "fresh tab still not ready")
        return None
    except Exception as e:
        if diag:
            diag.log_anomaly(tab_no, "REPLACE_GOTO_FAIL", str(e)[:120])
        return None


def _live_page_for_tab(control, tab_no, fallback_page):
    if control and control.get("chosen"):
        for n_i, pg_i in list(control["chosen"]):
            if n_i == tab_no:
                return pg_i
    return fallback_page


async def setup_tab(tab_no, page, plan, parallel=True, target_date=None, url=None, control=None):
    new_s, new_e, dur_text = plan
    t0 = time.monotonic()
    failed = []
    eff_url = url or (control.get("url") if control else None)
    cur_pg = _live_page_for_tab(control, tab_no, page)

    async def do_all():
        ready = await ensure_booking_page_ready(cur_pg, eff_url, tab_no, control=control, max_reloads=1, wait_timeout=5.5)
        if not ready:
            raise PageNotReadyError("页面未加载就绪")
        if target_date is not None:
            await set_booking_date(cur_pg, target_date)
        await apply_plan(tab_no, cur_pg, new_s, new_e, dur_text)
        await ensure_room_type(cur_pg)

    async def verify_all():
        date_ok = True if target_date is None else await check_date(cur_pg, target_date)
        return date_ok and (await plan_applied(cur_pg, new_s, new_e, dur_text)) and (await check_type(cur_pg))

    for setup_try in range(2):
        failed.clear()
        if control and (control.get("browser_closed") or control.get("force_quit")):
            return False
        if cur_pg is None or cur_pg.is_closed():
            cur_pg = _live_page_for_tab(control, tab_no, cur_pg)
            if cur_pg is None or cur_pg.is_closed():
                return False
        try:
            ok = await _run_with_bg_fallback(cur_pg, do_all, verify_all, parallel=(parallel if setup_try == 0 else False))
            if ok:
                break
            failed.append("verify")
        except (asyncio.CancelledError, DateNotAvailableError):
            raise
        except Exception as e:
            err_s = str(e)
            failed.append(err_s[:120])
            if control and (control.get("browser_closed") or control.get("force_quit")):
                return False
            try:
                if not cur_pg.is_closed():
                    await close_picker(cur_pg)
            except Exception:
                pass
            if setup_try == 0 and control is not None and isinstance(tab_no, int):
                new_pg = await replace_broken_tab(tab_no, cur_pg, control, why=err_s[:40])
                # Always sync cur_pg to the live replacement page in `chosen`, even if new_pg wasn't ready!
                cur_pg = _live_page_for_tab(control, tab_no, new_pg or cur_pg)
                if new_pg is not None:
                    continue
            elif setup_try == 0 and eff_url and cur_pg is not None and not cur_pg.is_closed():
                reloaded = await ensure_booking_page_ready(
                    cur_pg, eff_url, tab_no, control=control, max_reloads=1, wait_timeout=5.5, force_reload=True
                )
                if reloaded:
                    continue
            print(f"tab {tab_no}: setup fail ({err_s[:90]})")
            break
        if failed and setup_try == 0 and control is not None and isinstance(tab_no, int):
            new_pg = await replace_broken_tab(tab_no, cur_pg, control, why="配置校验失败")
            cur_pg = _live_page_for_tab(control, tab_no, new_pg or cur_pg)
            if new_pg is not None:
                continue
        break

    page = _live_page_for_tab(control, tab_no, cur_pg)
    if page is None or page.is_closed():
        return False

    try:
        body = await page_text(page)
        md = await read_main_date(page)
        ok_date = True if target_date is None else (md == (target_date.month, target_date.day))
        rng = await read_main_range(page)
        dur = await read_duration(page)
        ok_rng = rng == (new_s, new_e)
        ok_dur = dur is not None and abs(dur - float(dur_text)) < 1e-9
        shown_type = re.search(rf"{LABEL_TYPE}\s*(\S+)", body)
        date_txt = f"{md[0]:02d}-{md[1]:02d}" if md else "?"
        rng_txt = f"{rng[0]}-{rng[1]}" if rng else "?"
        dur_txt = f"{dur:g}小时" if dur is not None else "?"
        date_part = (f"date {date_txt} {'OK' if ok_date else 'CHECK (wanted ' + fmt_date_short(target_date) + ')'} | "
                     if target_date is not None else "")
        shown_tp = await read_room_type(page) or (shown_type.group(1) if shown_type else "?")
        ok_type = WANT_TYPE in shown_tp
        if not (ok_date and ok_rng and ok_dur and ok_type):
            print(f"tab {tab_no}: {date_part}{rng_txt} | {dur_txt} | {shown_tp} [CHECK]")
        if failed:
            await dump_html(page, tab_no)
        return ok_date and ok_rng and ok_dur and ok_type
    except Exception:
        return False


async def setup_tabs_batch(chosen, plans, control, parallel=True, first_ready_ev=None):
    """Configure all tabs in `plans` concurrently (interruptible via task cancellation).
    When `first_ready_ev` is supplied, signals it the INSTANT the FIRST primary-slot tab finishes
    so remaining-count monitoring starts IMMEDIATELY without waiting for slower/faulty tabs!"""
    targets = [(n, pg, plans[n]) for n, pg in list(chosen) if plans.get(n) is not None]
    if not targets:
        if first_ready_ev is not None:
            first_ready_ev.set()
        return
    t0 = time.monotonic()
    bdate = control.get("booking_date")
    base_s = control.get("base_start")
    busy_map = control.get("busy") or {}

    async def _setup_and_verify(n, pg, pl):
        busy_map[n] = True
        control["locked"].add(n)
        try:
            ok = await setup_tab(n, pg, pl, parallel=parallel, target_date=bdate, control=control)
            pg = _live_page_for_tab(control, n, pg)
            pg_alive = pg is not None and not pg.is_closed()
            rng = (await read_main_range(pg)) if pg_alive else None
            date_ok = (True if bdate is None else await check_date(pg, bdate)) if pg_alive else False
            type_ok = (await check_type(pg)) if pg_alive else False
            if not type_ok and pg_alive and rng == (pl[0], pl[1]):
                try:
                    async with PICKER_LOCK:
                        if not pg.is_closed():
                            await pg.bring_to_front()
                            await close_picker(pg)
                            type_ok = await ensure_room_type(pg)
                except Exception:
                    type_ok = (await check_type(pg)) if not pg.is_closed() else False
            if ok and date_ok and rng == (pl[0], pl[1]) and type_ok:
                control["slots"][n] = rng
                control["locked"].discard(n)
                control["needs_reset"].discard(n)
                if first_ready_ev is not None and not first_ready_ev.is_set():
                    if base_s is None or rng[0] == base_s:
                        first_ready_ev.set()
            else:
                control["slots"].pop(n, None)
                control["locked"].add(n)
                control["needs_reset"].add(n)
                cur_tp = "?"
                if pg is not None and not pg.is_closed():
                    try:
                        cur_tp = await read_room_type(pg) or "?"
                    except Exception:
                        cur_tp = "?"
                else:
                    cur_tp = "closed"
                print(f"tab {n}: setup fail ({rng}, {cur_tp}) · 后台自动重开恢复")
        except (asyncio.CancelledError, DateNotAvailableError):
            raise
        except Exception as e:
            control["slots"].pop(n, None)
            control["locked"].add(n)
            control["needs_reset"].add(n)
            if not (control.get("browser_closed") or control.get("force_quit")):
                print(f"tab {n}: setup err ({str(e)[:60]}) · 后台自动重开恢复")
        finally:
            if n in busy_map:
                busy_map[n] = False

    # Prioritize primary-slot tabs (group A) before stagger tabs (group B) so first_ready_ev fires ASAP!
    targets.sort(key=lambda item: (1 if item[0] in control.get("group_b", ()) else 0, item[0]))

    conc = _batch_concurrency(len(targets), parallel=parallel)
    sem = asyncio.Semaphore(conc)

    async def worker(idx, n, pg, pl):
        if conc > 1 and idx > 0:
            await asyncio.sleep(min(idx * 0.08, 1.0))
        async with sem:
            await _setup_and_verify(n, pg, pl)

    subtasks = [asyncio.create_task(worker(idx, n, pg, pl)) for idx, (n, pg, pl) in enumerate(targets)]
    try:
        await asyncio.gather(*subtasks)
    except asyncio.CancelledError:
        for t in subtasks:
            if not t.done():
                t.cancel()
        await asyncio.gather(*subtasks, return_exceptions=True)
        raise
    finally:
        if first_ready_ev is not None and not first_ready_ev.is_set():
            first_ready_ev.set()
    ok_cnt = sum(1 for n, _, _ in targets if n in control["slots"] and n not in control["locked"])
    if ok_cnt == 0 and targets and not (control.get("browser_closed") or control.get("force_quit")):
        print(f">> setup: 0/{len(targets)} 页就绪 (网站持续返回异常/暂无数据，可能是链接过期、未登录或当前已过可预约时段；后台将继续自动重试，也可输 website <新链接> 或 q 退出)")
    else:
        print(f">> setup ok ({ok_cnt}/{len(targets)} tabs · {time.monotonic() - t0:.1f}s)")


# ---------------------------------------------------------------- diagnostics & turbo engine

_SENSITIVE_KEY_RE = re.compile(
    r"(cookie|auth|token|sign|secret|password|passwd|pwd|session|jsession|ticket|"
    r"userid|user_id|uid|stuno|stu_no|student|xh|card|phone|mobile|tel|openid|unionid|idcard)",
    re.IGNORECASE,
)
_STATIC_EXT_RE = re.compile(r"\.(js|css|png|jpg|jpeg|gif|svg|ico|woff2?|ttf|eot|map)(\?|$)", re.IGNORECASE)
_REMAINING_KEY_HINT_RE = re.compile(
    r"(unuse|remain|count|num|free|surplus|left|usable|avail|able|ky|sy|empty|rest)",
    re.IGNORECASE,
)


def _mask_val(val):
    s = str(val)
    if len(s) <= 4:
        return f"<REDACTED:{len(s)}>"
    return f"{s[:2]}***{s[-2:]}(len={len(s)})"


def _sanitize_mapping(d):
    if not isinstance(d, dict):
        return d
    out = {}
    for k, v in d.items():
        ks = str(k)
        if _SENSITIVE_KEY_RE.search(ks):
            out[ks] = _mask_val(v)
        elif isinstance(v, dict):
            out[ks] = _sanitize_mapping(v)
        elif isinstance(v, list):
            out[ks] = f"<list len={len(v)}>" if len(v) > 6 else [_sanitize_mapping(x) for x in v]
        elif isinstance(v, str) and len(v) > 120:
            out[ks] = v[:60] + f"...(len={len(v)})"
        else:
            out[ks] = v
    return out


def _sanitize_url(url):
    try:
        p = urllib.parse.urlsplit(url)
        qs = urllib.parse.parse_qsl(p.query, keep_blank_values=True)
        safe_qs = [(k, _mask_val(v) if _SENSITIVE_KEY_RE.search(k) else v) for k, v in qs]
        return urllib.parse.urlunsplit((p.scheme, p.netloc, p.path, urllib.parse.urlencode(safe_qs), ""))
    except Exception:
        return str(url)[:120]


def _sanitize_body_for_log(body):
    if not body:
        return ""
    s = body if isinstance(body, str) else body.decode("utf-8", errors="replace")
    try:
        obj = json.loads(s)
        return json.dumps(_sanitize_mapping(obj), ensure_ascii=False)[:600]
    except Exception:
        pass
    if "=" in s and "&" in s and not s.lstrip().startswith("<"):
        try:
            pairs = urllib.parse.parse_qsl(s, keep_blank_values=True)
            safe = [(k, _mask_val(v) if _SENSITIVE_KEY_RE.search(k) else v) for k, v in pairs]
            return urllib.parse.urlencode(safe)[:600]
        except Exception:
            pass
    return s[:300]


_CRYPTOJS_JUNK_KEYS = frozenset(("$super", "words", "sigBytes", "ciphertext", "blockSize", "ivSize", "keySize"))


def _is_cryptojs_junk_obj(obj):
    if not isinstance(obj, dict):
        return False
    if "$super" in obj or ("words" in obj and "sigBytes" in obj):
        return True
    ct = obj.get("ciphertext")
    if isinstance(ct, dict) and ("words" in ct or "sigBytes" in ct):
        return True
    return False


def _extract_json_paths_matching_int(obj, target_int, prefix=()):
    """Recursively find named JSON object key paths whose numeric value equals `target_int`.
    NEVER matches CryptoJS internal objects (words/sigBytes/ciphertext/$super) or raw list-index leaves."""
    if _is_cryptojs_junk_obj(obj):
        return []
    hits = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            if str(k) in _CRYPTOJS_JUNK_KEYS:
                continue
            path = prefix + (k,)
            if isinstance(v, bool):
                continue
            if isinstance(v, int) and v == target_int:
                hits.append(path)
            elif isinstance(v, str):
                vs = v.strip()
                if vs.isdigit() and int(vs) == target_int:
                    hits.append(path)
                elif vs.startswith(("{", "[")):
                    try:
                        inner = json.loads(vs)
                        if isinstance(inner, (dict, list)):
                            hits.extend(_extract_json_paths_matching_int(inner, target_int, path))
                    except Exception:
                        pass
            elif isinstance(v, (dict, list)):
                hits.extend(_extract_json_paths_matching_int(v, target_int, path))
    elif isinstance(obj, list):
        # Only traverse dicts inside lists (e.g. data.list[0].remainCount), NEVER treat list[idx] as a field!
        for idx, v in enumerate(obj[:20]):
            if isinstance(v, dict):
                hits.extend(_extract_json_paths_matching_int(v, target_int, prefix + (idx,)))
    return hits


def _score_json_path(path):
    """Higher score = much more likely to be the true 'remaining rooms' field (vs status code/id)."""
    if not path:
        return -10
    score = 0
    last = str(path[-1]).lower()
    full = ".".join(str(p).lower() for p in path)
    if _REMAINING_KEY_HINT_RE.search(last):
        score += 20
    if any(bad in last for bad in ("code", "status", "err", "errno", "ret", "flag", "id", "page", "limit", "type")):
        score -= 15
    if "data" in full or "result" in full or "body" in full:
        score += 3
    if last in ("data", "result"):
        score += 5
    return score


def _read_json_path(obj, path):
    cur = obj
    for key in path:
        if isinstance(cur, str):
            cs = cur.strip()
            if cs.startswith(("{", "[")):
                try:
                    cur = json.loads(cs)
                except Exception:
                    return None
        if isinstance(key, int) and isinstance(cur, list) and 0 <= key < len(cur):
            cur = cur[key]
        elif isinstance(cur, dict) and key in cur:
            cur = cur[key]
        else:
            return None
    if isinstance(cur, bool):
        return None
    if isinstance(cur, int):
        return cur
    if isinstance(cur, str) and cur.strip().isdigit():
        return int(cur.strip())
    return None


def _json_schema_summary(obj, depth=0):
    if depth >= 3:
        return type(obj).__name__
    if isinstance(obj, dict):
        return {k: (_mask_val(v) if _SENSITIVE_KEY_RE.search(str(k)) else _json_schema_summary(v, depth + 1))
                for k, v in list(obj.items())[:20]}
    if isinstance(obj, list):
        if not obj:
            return "[]"
        return f"[{len(obj)} x {_json_schema_summary(obj[0], depth + 1)}]"
    if isinstance(obj, str) and len(obj) > 40:
        return f"str(len={len(obj)})"
    return obj


# Known benign UI labels on the booking page (excluded when extracting unknown website text)
_KNOWN_UI_STRINGS = frozenset((
    "琴房预约", "预计使用日期", "预计使用时段", "预约时长", "预约琴型", "公用琴房",
    "自动分配查询", "开始自动分配", "我的预约", "取消预约", "取消", "确定", "确认", "关闭",
    "剩余可用数", "至", "小时", "请选择预计使用时段", "请选择使用日期", "请选择预约时长",
    "请选择预约琴型", "最新预约记录", "最新预约", "预约记录",
))
_OK_BACKEND_MSGS = frozenset((
    "", "获取成功！", "获取成功", "成功", "操作成功", "ok", "OK", "success", "SUCCESS",
    "处理中", "正在处理", "分配中", "排队中",
))

# Fast <1ms in-page anomaly / toast / unknown-text / login-redirect scanner
SCAN_PAGE_ANOMALIES_JS = r"""
([remLabel, expText]) => {
  const url = String(location.href || '');
  const body = (document.body && document.body.innerText) ? document.body.innerText.replace(/\s+/g, ' ').trim() : '';

  // 1) Known query outcomes
  const leaves = [...document.querySelectorAll('body *')].filter(e => {
    if (e.children.length > 0) return false;
    const t = (e.textContent || '').trim();
    if (!t) return false;
    const r = e.getBoundingClientRect();
    return r.width > 0 && r.height > 0;
  });

  let hasRem = false, hasExp = false;
  for (let i = leaves.length - 1; i >= 0; i--) {
    const t = (leaves[i].textContent || '').trim();
    if (t.includes(expText)) { hasExp = true; break; }
    if (t.includes(remLabel)) { hasRem = true; }
  }
  if (hasExp) return { state: 'expired', url: url, overlays: [], excerpt: '' };
  if (hasRem) return { state: 'ok', url: url, overlays: [], excerpt: '' };

  // 2) Login redirect / session expired URL check
  const lowUrl = url.toLowerCase();
  if (/(login|cas\/|oauth|sso|authorize|error|404|502|503)/.test(lowUrl) && !lowUrl.includes('musical-room-order')) {
    return { state: 'redirect', url: url, overlays: [body.slice(0, 220)], excerpt: body.slice(0, 260) };
  }

  // 3) Detect visible toasts / message boxes / alerts / high-z overlays
  const overlays = [];
  const seen = new Set();
  const sels = [
    '.mint-toast', '.mint-toast-text', '.mint-msgbox', '.mint-msgbox-message',
    '.van-toast', '.van-dialog', '.el-message', '.el-message-box',
    '.weui-toast', '.weui-dialog', '[role="alert"]', '.toast', '.alert', '.modal', '.dialog'
  ];
  for (const sel of sels) {
    for (const el of document.querySelectorAll(sel)) {
      const r = el.getBoundingClientRect();
      if (r.width === 0 || r.height === 0) continue;
      const st = getComputedStyle(el);
      if (st.display === 'none' || st.visibility === 'hidden' || parseFloat(st.opacity || '1') < 0.05) continue;
      const t = (el.innerText || el.textContent || '').replace(/\s+/g, ' ').trim();
      if (!t || t.includes('请选择') || t.includes(remLabel)) continue;
      const clean = t.slice(0, 240);
      if (!seen.has(clean)) { seen.add(clean); overlays.push({ sel: sel, text: clean }); }
    }
  }

  // Also check any fixed high-z element that isn't a wheel picker
  for (const el of document.querySelectorAll('body > div, body > section')) {
    const st = getComputedStyle(el);
    const z = parseInt(st.zIndex || '0', 10);
    if ((st.position === 'fixed' || st.position === 'absolute') && z >= 100) {
      const r = el.getBoundingClientRect();
      if (r.width === 0 || r.height === 0 || st.display === 'none' || st.visibility === 'hidden') continue;
      const t = (el.innerText || '').replace(/\s+/g, ' ').trim();
      if (!t || t.includes('请选择') || t.includes(remLabel) || t.includes('自动分配查询')) continue;
      const clean = t.slice(0, 240);
      if (!seen.has(clean)) { seen.add(clean); overlays.push({ sel: 'fixed-z' + z, text: clean }); }
    }
  }

  if (overlays.length) {
    return { state: 'unknown_overlay', url: url, overlays: overlays.slice(0, 5), excerpt: body.slice(0, 260) };
  }

  // 4) Broken/uninitialized page (`暂无数据`, `.noDataPic`, `-- 至 --`, or missing booking button) -> instant reload!
  if (document.querySelector('.noDataPic') || body.includes('暂无数据') || /--\s*至\s*--/.test(body)
      || (!body.includes('自动分配查询') && body.length > 0)) {
    return { state: 'unexpected_page', url: url, overlays: [{ sel: 'body', text: body.slice(0, 240) }], excerpt: body.slice(0, 260) };
  }

  return { state: 'waiting', url: url, overlays: [], excerpt: '' };
}
"""


def _filter_unknown_site_text(raw_text):
    """Strip known standard form labels and return unrecognized text (or empty string if all known)."""
    if not raw_text:
        return ""
    t = re.sub(r"\s+", " ", str(raw_text)).strip()
    if not t:
        return ""
    if t in _KNOWN_UI_STRINGS:
        return ""
    # Remove known static boilerplate tokens for checking if anything novel remains
    rem = t
    for w in sorted(_KNOWN_UI_STRINGS, key=len, reverse=True):
        rem = rem.replace(w, " ")
    rem = re.sub(r"[\d:\-/.()（）\[\]【】,\s]+", "", rem).strip()
    return t if rem else ""


def inspect_backend_json(plain_text, diag, src="API"):
    """Inspect decrypted/plaintext backend JSON for any unexpected code/result/message and log it immediately.
    Returns (is_ok, err_message_or_none, parsed_obj_or_none)."""
    if not plain_text:
        return False, "empty_response", None
    try:
        obj = json.loads(plain_text)
    except Exception:
        if diag:
            diag.log_site_text(0, f"backend_non_json:{src}", plain_text[:240])
        return False, "non_json", None

    if not isinstance(obj, dict):
        return True, None, obj

    code_top = obj.get("code_") if "code_" in obj else obj.get("code")
    res_top = obj.get("result_") if "result_" in obj else obj.get("result")
    msg_top = str(obj.get("message_") or obj.get("message") or obj.get("msg") or "").strip()

    inner = obj.get("body")
    inner_obj = None
    if isinstance(inner, str) and inner.strip().startswith("{"):
        try:
            inner_obj = json.loads(inner)
        except Exception:
            inner_obj = None
    elif isinstance(inner, dict):
        inner_obj = inner

    inner_res = inner_obj.get("result") if isinstance(inner_obj, dict) else None
    inner_msg = str(inner_obj.get("message") or inner_obj.get("msg") or "").strip() if isinstance(inner_obj, dict) else ""

    bad_top_code = (code_top is not None and str(code_top) not in ("0", "200"))
    bad_top_res = (res_top is not None and str(res_top).lower() not in ("true", "1"))
    bad_inner_res = (inner_res is not None and str(inner_res).lower() not in ("true", "1"))
    novel_top_msg = bool(msg_top and msg_top not in _OK_BACKEND_MSGS)
    novel_inner_msg = bool(inner_msg and inner_msg not in _OK_BACKEND_MSGS)

    combined = " / ".join(x for x in (msg_top if novel_top_msg else "", inner_msg if novel_inner_msg else "") if x)
    is_error = bad_top_code or bad_top_res or bad_inner_res
    if is_error:
        if diag:
            diag.log_api_msg(
                src,
                code=f"top={code_top},res={res_top},inner={inner_res}",
                msg=combined or "unexpected_status",
                body_excerpt=_sanitize_body_for_log(plain_text)[:360],
            )
            if combined:
                diag.log_site_text(0, f"api_msg:{src}", combined)
        return False, combined or f"code={code_top},inner={inner_res}", obj
    if combined and diag:
        # Unknown informational message on an otherwise successful response: silently log only!
        diag.log_site_text(0, f"api_msg:{src}", combined)
    return True, None, obj


class DiagLogger:
    """Privacy-safe, millisecond-precision diagnostic logger covering network RTT, booking flows,
    tab lifecycle, state changes, page anomalies, and ANY unrecognized website text/messages."""

    def __init__(self):
        os.makedirs(DIAG_LOG_DIR, exist_ok=True)
        stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        self.path = os.path.join(DIAG_LOG_DIR, f"diag_{stamp}.log")
        self.latest_path = DIAG_LATEST_FILE
        self.t0_mono = time.monotonic()
        self.protocol = "unknown"
        self.browser_protocol = "h2"
        self.probe_count = 0
        self.unknown_text_count = 0
        self.anomaly_count = 0
        self.book_attempts = 0
        self.book_ok = 0
        self.tab_closed_count = 0
        self.tab_recovered_count = 0
        self._recent_dedup = {}   # (tag, key) -> last_mono
        self.check_records = []   # (rel_launch_s, rel_ret_s, rtt_s, rem, src)
        self._fh = None
        self._fh_latest = None
        try:
            self._fh = open(self.path, "w", encoding="utf-8")
            self._fh_latest = open(self.latest_path, "w", encoding="utf-8")
        except Exception:
            pass

    def _write(self, line):
        ts = datetime.now().strftime("%H:%M:%S.%f")[:-3]
        full = f"{ts} | {line}\n"
        for fh in (self._fh, self._fh_latest):
            if fh:
                try:
                    fh.write(full)
                    fh.flush()
                except Exception:
                    pass

    def _should_log(self, tag, key, cooldown=2.5):
        now = time.monotonic()
        k = (tag, str(key)[:120])
        if now - self._recent_dedup.get(k, -1e9) < cooldown:
            return False
        self._recent_dedup[k] = now
        if len(self._recent_dedup) > 200:
            cutoff = now - 30.0
            self._recent_dedup = {kk: vv for kk, vv in self._recent_dedup.items() if vv >= cutoff}
        return True

    def log_event(self, tag, payload):
        try:
            txt = json.dumps(payload, ensure_ascii=False) if isinstance(payload, (dict, list)) else str(payload)
        except Exception:
            txt = str(payload)
        self._write(f"{tag:12s} | {txt}")

    def log_state(self, event, detail=""):
        self.log_event("STATE_CHG", {"event": event, "detail": detail})

    def log_tab(self, tab_no, event, detail=""):
        if event in ("manual_closed", "closed_detected", "crashed"):
            self.tab_closed_count += 1
        elif event == "recovered":
            self.tab_recovered_count += 1
        self.log_event("TAB_EVENT", {"tab": tab_no, "event": event, "detail": detail})

    def log_site_text(self, tab_no, source, text, url="", extra=None, announce=False):
        """Silently record any unrecognized website text/toast/dialog/error message to the diag log.
        Never spams stdout."""
        novel = _filter_unknown_site_text(text)
        if not novel:
            return False
        if not self._should_log("SITE_TEXT", f"{source}:{novel}", cooldown=60.0):
            return False
        self.unknown_text_count += 1
        payload = {
            "tab": tab_no,
            "source": source,
            "text": novel[:320],
            "url": _sanitize_url(url) if url else "",
        }
        if extra:
            payload.update(extra)
        self.log_event("SITE_TEXT", payload)
        return True

    def log_api_msg(self, src, code, msg, body_excerpt="", status=200):
        if not self._should_log("API_MSG", f"{src}:{code}:{msg}", cooldown=2.5):
            return
        self.anomaly_count += 1
        self.log_event("API_MSG", {
            "src": src, "status": status, "code": str(code),
            "msg": str(msg)[:200], "body": str(body_excerpt)[:360],
        })

    def log_anomaly(self, tab_no, kind, detail, page_excerpt="", url=""):
        if not self._should_log("ANOMALY", f"{tab_no}:{kind}:{str(detail)[:60]}", cooldown=2.0):
            return
        self.anomaly_count += 1
        payload = {"tab": tab_no, "kind": kind, "detail": str(detail)[:220]}
        if url:
            payload["url"] = _sanitize_url(url)
        if page_excerpt:
            payload["page_excerpt"] = re.sub(r"\s+", " ", str(page_excerpt))[:300]
        self.log_event("ANOMALY", payload)

    def log_book_flow(self, info):
        self.book_attempts += 1
        if info.get("outcome") in ("kept", "booked_no_check", "asked_kept"):
            self.book_ok += 1
        self.log_event("BOOK_FLOW", info)

    def log_net_probe(self, kind, url, method, status, rtt_ms, protocol, req_headers, post_data, resp_text,
                      matched_path=None, rem=None, extra=None):
        self.probe_count += 1
        if protocol and protocol != "unknown":
            self.protocol = protocol
            if protocol != "direct-http":
                self.browser_protocol = protocol
        resp_schema = ""
        try:
            resp_schema = json.dumps(_json_schema_summary(json.loads(resp_text)), ensure_ascii=False)[:500]
        except Exception:
            resp_schema = re.sub(r"\s+", " ", (resp_text or ""))[:250]
        info = {
            "kind": kind,
            "method": method,
            "url": _sanitize_url(url),
            "status": status,
            "protocol": protocol or "unknown",
            "rtt_ms": round(rtt_ms, 1),
            "req_headers": _sanitize_mapping({k: v for k, v in (req_headers or {}).items()
                                              if k.lower() in ("content-type", "accept", "x-requested-with",
                                                               "origin", "referer", "token", "authorization",
                                                               "x-token", "sign")}),
            "req_body": _sanitize_body_for_log(post_data),
            "matched_path": ".".join(str(p) for p in matched_path) if matched_path else None,
            "remaining": rem,
            "resp_schema": resp_schema,
        }
        if extra:
            info.update(extra)
        self.log_event("NET_PROBE", info)

    def log_check(self, src_tag, launch_mono, ret_mono, net_rtt, total_rtt, rem, inflight, status="ok", slot=""):
        rel_l = launch_mono - self.t0_mono
        rel_r = ret_mono - self.t0_mono
        self.check_records.append((rel_l, rel_r, net_rtt, rem, src_tag))
        if len(self.check_records) > 600:
            self.check_records = self.check_records[-400:]
        sl_txt = slot or "??:??"
        self._write(
            f"CHECK        | src={src_tag:<5s} | slot={sl_txt} | L={rel_l:7.3f}s | R={rel_r:7.3f}s | "
            f"net={net_rtt*1000:6.0f}ms | tot={total_rtt*1000:6.0f}ms | rem={str(rem):>4s} | "
            f"inf={inflight:2d} | {status}"
        )
        if net_rtt >= 8.0:
            self.log_anomaly(0, "RTT_SPIKE", f"{src_tag} net={net_rtt:.2f}s inf={inflight}")

    def summary_text(self, control, window_sec=15.0):
        now_rel = time.monotonic() - self.t0_mono
        recent = [r for r in self.check_records if now_rel - r[1] <= window_sec]
        alive = len(control.get("chosen") or ())
        if not recent:
            return (
                f"诊断日志: {self.latest_path}\n"
                f"  无近{int(window_sec)}s记录 | 存活={alive}页 | 异常={self.anomaly_count} | "
                f"未知提示={self.unknown_text_count} | 下单={self.book_ok}/{self.book_attempts}"
            )
        rets = sorted(r[1] for r in recent)
        rtts = sorted(r[2] for r in recent)
        rate = len(recent) / min(window_sec, max(1.0, now_rel - recent[0][1] + 0.5))
        gaps = [b - a for a, b in zip(rets, rets[1:])]
        max_gap = max(gaps) if gaps else 0.0
        burst = _max_1s_burst(rets, rets[0])
        p50 = _percentile(rtts, 0.50)
        p75 = _percentile(rtts, 0.75)
        p95 = _percentile(rtts, 0.95)
        sources = sorted({r[4] if r[4] == "API" else "TAB" for r in recent})
        return (
            f"诊断日志: {self.latest_path}  (存档: {self.path})\n"
            f"  近{int(window_sec)}s: {len(recent)}次 ({rate:.1f}/s) | 来源={'+'.join(sources)} | 协议={self.protocol} | 存活={alive}页\n"
            f"  RTT: P50={p50:.2f}s P75={p75:.2f}s P95={p95:.2f}s | 1s扎堆={burst} | 空窗={max_gap:.2f}s\n"
            f"  事件: 下单={self.book_ok}/{self.book_attempts} | 异常={self.anomaly_count} | 未知提示={self.unknown_text_count} | "
            f"关闭={self.tab_closed_count} | 恢复={self.tab_recovered_count}\n"
            f"  API: {api_status_text(control, verbose=True)}"
        )

    def close(self):
        for fh in (self._fh, self._fh_latest):
            if fh:
                try:
                    fh.close()
                except Exception:
                    pass
        self._fh = None
        self._fh_latest = None

class KeepAliveHttpPool:
    """Zero-dependency keep-alive HTTP/HTTPS connection pool (or aiohttp when installed).
    Breaks Chromium's 6-connection-per-origin limit with persistent TLS connections."""

    def __init__(self, max_workers=32):
        self._max_workers = max_workers
        self._aiohttp_session = None
        self._use_aiohttp = False
        self._executor = None
        self._tls_local = threading.local()
        self._ssl_ctx = ssl.create_default_context()
        self._closed = False
        self._conns_lock = threading.Lock()
        self._all_conns = set()
        try:
            import aiohttp  # noqa: F401
            self._use_aiohttp = True
        except Exception:
            self._use_aiohttp = False

    async def _ensure_aiohttp(self):
        if self._aiohttp_session is None or self._aiohttp_session.closed:
            import aiohttp
            conn = aiohttp.TCPConnector(limit=64, limit_per_host=64, ttl_dns_cache=300, enable_cleanup_closed=True)
            timeout = aiohttp.ClientTimeout(total=15.0, connect=5.0)
            self._aiohttp_session = aiohttp.ClientSession(connector=conn, timeout=timeout)
        return self._aiohttp_session

    def _drop_conn(self, conn):
        with self._conns_lock:
            self._all_conns.discard(conn)
        try:
            sock = getattr(conn, "sock", None)
            if sock is not None:
                try:
                    sock.shutdown(socket.SHUT_RDWR)
                except Exception:
                    pass
            conn.close()
        except Exception:
            pass

    def abort_all(self):
        """Immediately break all in-flight blocking HTTP sockets so worker threads wake up in <1ms."""
        self._closed = True
        with self._conns_lock:
            conns = list(self._all_conns)
            self._all_conns.clear()
        for conn in conns:
            try:
                sock = getattr(conn, "sock", None)
                if sock is not None:
                    try:
                        sock.shutdown(socket.SHUT_RDWR)
                    except Exception:
                        pass
                conn.close()
            except Exception:
                pass
        if self._executor:
            try:
                self._executor.shutdown(wait=False, cancel_futures=True)
            except TypeError:
                self._executor.shutdown(wait=False)
            except Exception:
                pass

    def _sync_request(self, method, url, headers, body_bytes):
        if self._closed:
            raise RuntimeError("http pool closed")
        parsed = urllib.parse.urlsplit(url)
        scheme = parsed.scheme.lower()
        host = parsed.hostname
        port = parsed.port or (443 if scheme == "https" else 80)
        path = parsed.path or "/"
        if parsed.query:
            path += "?" + parsed.query
        conn_key = (scheme, host, port)

        conns = getattr(self._tls_local, "conns", None)
        if conns is None:
            conns = {}
            self._tls_local.conns = conns

        conn_ts = getattr(self._tls_local, "conn_ts", None)
        if conn_ts is None:
            conn_ts = {}
            self._tls_local.conn_ts = conn_ts

        for attempt in range(2):
            if self._closed:
                raise RuntimeError("http pool closed")
            conn = conns.get(conn_key)
            if conn is not None and (time.monotonic() - conn_ts.get(conn_key, 0.0)) >= 45.0:
                self._drop_conn(conn)
                conns.pop(conn_key, None)
                conn_ts.pop(conn_key, None)
                conn = None
            if conn is None:
                if scheme == "https":
                    conn = http.client.HTTPSConnection(host, port, timeout=15, context=self._ssl_ctx)
                else:
                    conn = http.client.HTTPConnection(host, port, timeout=15)
                conns[conn_key] = conn
                with self._conns_lock:
                    self._all_conns.add(conn)
            try:
                conn.request(method, path, body=body_bytes, headers=headers)
                resp = conn.getresponse()
                raw = resp.read()
                status = resp.status
                ctype = resp.getheader("Content-Type", "")
                if resp.will_close or self._closed:
                    self._drop_conn(conn)
                    conns.pop(conn_key, None)
                    conn_ts.pop(conn_key, None)
                else:
                    conn_ts[conn_key] = time.monotonic()
                return status, ctype, raw.decode("utf-8", errors="replace")
            except Exception:
                self._drop_conn(conn)
                conns.pop(conn_key, None)
                if self._closed or attempt == 1:
                    raise

    async def request(self, method, url, headers, body_bytes=None):
        if self._closed:
            raise RuntimeError("http pool closed")
        if self._use_aiohttp:
            sess = await self._ensure_aiohttp()
            async with sess.request(method, url, headers=headers, data=body_bytes) as resp:
                text = await resp.text(errors="replace")
                return resp.status, resp.headers.get("Content-Type", ""), text
        if self._executor is None:
            self._executor = ThreadPoolExecutor(max_workers=self._max_workers, thread_name_prefix="pm-http")
        loop = asyncio.get_running_loop()
        return await loop.run_in_executor(self._executor, self._sync_request, method, url, headers, body_bytes)

    async def close(self):
        self.abort_all()
        if self._aiohttp_session and not self._aiohttp_session.closed:
            try:
                await asyncio.wait_for(self._aiohttp_session.close(), timeout=1.0)
            except Exception:
                pass
        self._executor = None


API_RETRY_MIN_DELAY = 5.0
API_RETRY_MAX_DELAY = 30.0


def is_api_allowed(control):
    """Direct API polling is ONLY allowed outside Peak mode.
    In Peak mode (0 -> 1 release windows), there is no pre-armed 「开始自动分配」 popup,
    so Peak mode MUST always run pure Browser Tab mode for 0ms instant booking."""
    return control.get("api_mode", "auto") != "off" and not bool(control.get("peak"))


def api_status_text(control, verbose=False):
    amode = control.get("api_mode", "auto")
    ae = control.get("api_engine") or {}
    st = ae.get("status", "idle")
    if amode == "off":
        return "off (纯浏览器)"
    if control.get("peak"):
        return "off (高峰纯Tab)"
    if st == "active":
        n_dec = len(ae.get("decrypt_pages") or [])
        q_want = desired_api_queue_slots(control)
        q_dict = ae.get("queue") or {}
        q_ready = [s[1][0] for s in q_want if s in q_dict]
        q_tot = len(q_want)
        if verbose:
            path = urllib.parse.urlsplit(ae.get("url", "")).path
            fld = ".".join(str(p) for p in (ae.get("json_path") or ()))
            dec_tag = f"/{n_dec}宿" if ae.get("enc_field") and n_dec else ""
            q_tag = f" | 弹夹{len(q_ready)}/{q_tot}" + (f":{','.join(q_ready)}" if q_ready else "") if q_tot else ""
            return f"ON ({path} -> {fld}{dec_tag}{q_tag})"
        if q_tot > 0:
            ld_tag = "装" if ae.get("queue_busy") else "弹"
            return f"on ({ld_tag}{len(q_ready)}/{q_tot}·{n_dec}宿)" if (ae.get("enc_field") and n_dec) else f"on ({ld_tag}{len(q_ready)}/{q_tot})"
        return f"on ({n_dec}宿热备)" if (ae.get("enc_field") and n_dec) else "on (已启用)"
    if st == "cooldown":
        left = max(0, int(round(ae.get("retry_at", 0.0) - time.monotonic())))
        if verbose:
            rsn = (ae.get("reason") or "异常")[:24]
            return f"重连({left}s/{rsn})"
        return f"重连中 ({left}s)"
    if st == "probing":
        return "连接中..."
    return "auto (待启用)"


def disarm_tab_by_key(control, key="armed_tab"):
    """Safely clear `control[key]` (`armed_tab` or `next_armed_tab`) AND close its open popup
    asynchronously so `watch_manual_checks()` NEVER mistakes our own popup for a manual check!"""
    old_no = control.get(key)
    control[key] = None
    if old_no is None:
        return
    control.setdefault("disarming_tabs", set()).add(old_no)
    control.get("manual", set()).discard(old_no)
    pg = None
    for n_i, pg_i in list(control.get("chosen") or ()):
        if n_i == old_no:
            pg = pg_i
            break
    if pg is None:
        control["disarming_tabs"].discard(old_no)
        return
    async def _close_it(tab_i=old_no, page_i=pg):
        try:
            if not page_i.is_closed():
                await fast_close_popup(page_i)
                await asyncio.sleep(0.15)
        except Exception:
            pass
        finally:
            control.get("manual", set()).discard(tab_i)
            control.get("disarming_tabs", set()).discard(tab_i)
    if control.get("spawn"):
        control["spawn"](_close_it())
    else:
        try:
            asyncio.get_running_loop().create_task(_close_it())
        except Exception:
            control["disarming_tabs"].discard(old_no)


def disarm_armed_tab(control, include_next=True):
    disarm_tab_by_key(control, "armed_tab")
    if include_next:
        disarm_tab_by_key(control, "next_armed_tab")


def cancel_api_magazine_loader(control):
    ae = control.get("api_engine")
    if not ae:
        return
    qt = ae.get("queue_task")
    if qt and not qt.done():
        qt.cancel()
    ae["queue_task"] = None
    ae["queue_busy"] = False
    ae["queue_loader_tab"] = None
    ae["queue_gen"] = ae.get("queue_gen", 0) + 1


def invalidate_api_template(control, why="", keep_sniffer=False):
    """Invalidate captured direct-API template on date/time/URL change.
    When `keep_sniffer=True` (e.g. `api off`), keeps passive XHR decryptor & path so pure browser
    mode STILL reads remaining in <1ms without 500ms DOM rendering lag!"""
    ae = control.get("api_engine")
    if not ae:
        return
    cancel_api_magazine_loader(control)
    disarm_armed_tab(control, include_next=True)
    upd = {
        "status": "idle",
        "slot_gen": ae.get("slot_gen", 0) + 1,
        "queue": {},
        "queue_busy": False,
        "queue_loader_tab": None,
        "queue_task": None,
        "queue_gen": ae.get("queue_gen", 0) + 1,
        "prearm_busy": False,
        "url": None,
        "method": None,
        "headers": None,
        "body": None,
        "json_path": None,
        "slot_sig": None,
        "fail_streak": 0,
        "stale_strikes": 0,
        "capture_busy": False,
        "backup_dec_busy": False,
        "capture_attempts": 0,
        "probing": False,
        "retry_at": 0.0,
        "retry_backoff": API_RETRY_MIN_DELAY,
        "active_since": 0.0,
        "last_ok_at": 0.0,
        "down_since": 0.0,
        "relay_busy": False,
        "stall_announced": False,
        "reason": "",
    }
    if not keep_sniffer:
        upd.update({
            "enc_field": None,
            "decrypt_page": None,
            "decrypt_pages": [],
            "cipher_cache": {},
        })
    ae.update(upd)
    diag = control.get("diag")
    if diag and why:
        diag.log_state("api_reset", why)


def schedule_api_recovery(control, reason, immediate=False):
    """Self-healing API recovery: NEVER gives up permanently!
    - immediate=True: 0s hot-reacquire on the very next browser query (e.g., decrypt host reloaded / stale reading).
    - immediate=False: short auto-retry cooldown (5s -> 10s -> 20s -> 30s max), then automatically re-captures."""
    ae = control.get("api_engine")
    if not ae or not is_api_allowed(control):
        return
    prev_st = ae.get("status")
    disarm_armed_tab(control)
    if immediate:
        ae.update({
            "status": "idle",
            "reason": reason[:80],
            "fail_streak": 0,
            "stale_strikes": 0,
            "capture_busy": False,
            "backup_dec_busy": False,
            "capture_attempts": 0,
            "probing": False,
            "retry_at": 0.0,
            "decrypt_page": None,
            "decrypt_pages": [],
        })
        if prev_st == "active":
            print(">> api off · tab on")
        return

    delay = float(ae.get("retry_backoff") or API_RETRY_MIN_DELAY)
    next_backoff = min(API_RETRY_MAX_DELAY, delay * 2.0)
    now_m = time.monotonic()
    ae.update({
        "status": "cooldown",
        "reason": reason[:80],
        "fail_streak": 0,
        "stale_strikes": 0,
        "capture_busy": False,
        "backup_dec_busy": False,
        "relay_busy": False,
        "capture_attempts": 0,
        "probing": False,
        "active_since": 0.0,
        "stall_announced": False,
        "down_since": ae.get("down_since") or now_m,
        "retry_at": now_m + delay,
        "retry_backoff": next_backoff,
    })
    if prev_st != "cooldown":
        print(f">> api off · tab on (retry {int(delay)}s)")


def check_api_auto_recover(control):
    """Automatically wake API engine from cooldown back to idle when retry timer expires."""
    ae = control.get("api_engine")
    if not ae or not is_api_allowed(control):
        return False
    if ae.get("status") == "cooldown" and time.monotonic() >= ae.get("retry_at", 0.0):
        ae.update({
            "status": "idle",
            "fail_streak": 0,
            "stale_strikes": 0,
            "capture_busy": False,
            "backup_dec_busy": False,
            "capture_attempts": 0,
            "probing": False,
            "retry_at": 0.0,
        })
        pass
        return True
    return False


def detach_decrypt_host(control, page, why="标签页重载"):
    """Remove a navigating/reloading/closing page from decrypt_pages; seamlessly fail over to a
    backup decrypt host if one exists, or trigger 0s hot-reacquire if none remain."""
    ae = control.get("api_engine")
    if not ae:
        return
    pages = ae.get("decrypt_pages") or []
    changed = False
    if page in pages:
        pages[:] = [p for p in pages if p is not page]
        ae["decrypt_pages"] = pages
        changed = True
    if ae.get("decrypt_page") is page:
        ae["decrypt_page"] = pages[0] if pages else None
        changed = True
    if changed and ae.get("status") == "active" and ae.get("enc_field") and ae.get("decrypt_page") is None:
        schedule_api_recovery(control, f"{why}，热重建解密宿主", immediate=True)


def _cookie_header_for_url(cookies, url):
    parsed = urllib.parse.urlsplit(url)
    host = (parsed.hostname or "").lower()
    path = parsed.path or "/"
    pairs = []
    for c in cookies or []:
        dom = (c.get("domain") or "").lstrip(".").lower()
        cpath = c.get("path") or "/"
        if dom and (host == dom or host.endswith("." + dom)) and path.startswith(cpath):
            pairs.append(f"{c['name']}={c['value']}")
    return "; ".join(pairs)


def _extract_totalnum_from_payload(text):
    """Extract integer `totalnum` from decrypted API JSON if present (detects 267 -> 266 room shifts)."""
    if not text:
        return None
    try:
        obj = json.loads(text)
    except Exception:
        return None
    if not isinstance(obj, dict):
        return None
    val = _read_json_path(obj, ("body", "data", "totalnum"))
    if val is None:
        val = _read_json_path(obj, ("data", "totalnum"))
    return val if (isinstance(val, int) and val > 0) else None


def load_precal_memory(answers):
    """Load total_rooms-keyed calibration memory dict from settings answers:
    { "<room>": {"total_rooms": 265, "target": 26, "probe_rem": 33, "probe_room": "1834", "updated": "..."} }"""
    if not isinstance(answers, dict):
        return {}
    raw = answers.get("precal_memory", "")
    if not raw:
        return {}
    if isinstance(raw, dict):
        return dict(raw)
    try:
        obj = json.loads(raw)
        return obj if isinstance(obj, dict) else {}
    except Exception:
        return {}


def save_precal_memory(control):
    mem = control.get("precal_memory") or {}
    remember(control, precal_memory=json.dumps(mem, ensure_ascii=False))


def get_precal_memory(control, room):
    if not room:
        return None
    mem = control.get("precal_memory") or {}
    rec = mem.get(str(room))
    return rec if isinstance(rec, dict) else None


def update_precal_memory(control, room, total_rooms, target, probe_rem=None, probe_room=None):
    """Persist a VERIFIED, CREDIBLE calibration mapping associated with `total_rooms`."""
    if not room or target is None or int(target) < 1:
        return
    mem = control.setdefault("precal_memory", {})
    rec = {
        "total_rooms": int(total_rooms) if total_rooms is not None else None,
        "target": int(target),
        "updated": datetime.now().strftime("%Y-%m-%d %H:%M"),
    }
    if probe_rem is not None:
        rec["probe_rem"] = int(probe_rem)
    if probe_room is not None:
        rec["probe_room"] = str(probe_room)
    mem[str(room)] = rec
    save_precal_memory(control)


def _cal_tracker(control):
    ct = control.get("cal_tracker")
    if ct is None:
        ct = {
            "slot_start": None,
            "last_rem": None,
            "spike_dirty": False,
            "spike_floor": None,
            "last_spike_at": 0.0,
            "drops_since_spike": 0,
            "last_drop_at": 0.0,
        }
        control["cal_tracker"] = ct
    return ct


def _precal_state(control):
    ps = control.get("precal_state")
    if ps is None:
        ps = {
            "running": False,
            "done_key": None,
            "announced_skip_key": None,
            "announced_need_key": None,
            "attempts_key": None,
            "attempts": 0,
            "last_attempt_at": 0.0,
            "last_result": None,
        }
        control["precal_state"] = ps
    return ps


def update_cal_tracker(control, value, slot_start=None, now_m=None):
    """Track steady downward descent vs sudden upward spikes on the active slot.
    If remaining suddenly increases (e.g. late-cancel release), flags `spike_dirty=True` and resets
    `drops_since_spike=0` so pre-calibration NEVER uses discontinuous post-spike numbers."""
    if value is None:
        return
    if now_m is None:
        now_m = time.monotonic()
    ct = _cal_tracker(control)
    if slot_start is None:
        ae = control.get("api_engine") or {}
        sig = ae.get("slot_sig")
        if ae.get("status") == "active" and sig and len(sig) >= 2 and sig[1]:
            slot_start = sig[1][0]
        else:
            es = earliest_active_slot(control)
            slot_start = es[0] if es else control.get("base_start")

    if slot_start and ct.get("slot_start") and slot_start != ct["slot_start"]:
        # Switched to a different 5-min slot: reset streak so we confirm fresh downward drops on this slot
        ct["slot_start"] = slot_start
        ct["last_rem"] = value
        ct["drops_since_spike"] = 0
        ct["spike_dirty"] = False
        ct["spike_floor"] = None
        return

    ct["slot_start"] = slot_start or ct.get("slot_start")
    prev = ct.get("last_rem")
    ct["last_rem"] = value
    if prev is None:
        return
    if value > prev:
        ct["spike_dirty"] = True
        ct["drops_since_spike"] = 0
        ct["last_spike_at"] = now_m
        prev_sf = ct.get("spike_floor")
        ct["spike_floor"] = prev if prev_sf is None else min(prev_sf, prev)
        if control.get("diag"):
            control["diag"].log_event("PRECAL_SPIKE", {
                "prev": prev, "now": value, "spike_floor": ct["spike_floor"], "slot": ct["slot_start"],
            })
    elif value < prev:
        ct["drops_since_spike"] = ct.get("drops_since_spike", 0) + 1
        ct["last_drop_at"] = now_m
        if ct.get("spike_dirty"):
            sf = ct.get("spike_floor")
            # MUST strictly break BELOW the pre-spike low watermark `spike_floor` (e.g. 33->36 must reach <=32!)
            # AND confirm steady downward drops before clearing `spike_dirty`!
            below_floor = (sf is None) or (value < sf)
            if below_floor and (ct["drops_since_spike"] >= 2 or (ct["drops_since_spike"] >= 1 and (now_m - ct.get("last_spike_at", 0.0)) >= 20.0)):
                ct["spike_dirty"] = False
                ct["spike_floor"] = None


def in_late_release_block(now_dt=None):
    """True during every 5-min late-cancellation release danger zone:
    [XX:X4:45 - XX:X6:30) and [XX:X9:45 - XX:X1:30) (covers e.g. 13:35-13:36 release spikes!)."""
    if now_dt is None:
        now_dt = datetime.now()
    sec_in_5m = (now_dt.minute % RELEASE_STEP) * 60 + now_dt.second
    return sec_in_5m < PRECAL_RELEASE_BLOCK_AFTER or sec_in_5m >= (RELEASE_STEP * 60 - PRECAL_RELEASE_BLOCK_BEFORE)


def compute_precal_lead(control, now_m=None):
    """Adaptive pre-calibration lead (rooms above target), ALWAYS clamped to [4, 10].
    Faster descent -> larger lead (up to 10) so book+read+cancel finishes before target hits;
    slower descent -> tighter lead (4-6) for maximum mapping accuracy."""
    if now_m is None:
        now_m = time.monotonic()
    r_sec = falling_rate(control.get("history") or [], now_m)
    lead = int(round(r_sec * 35.0 + PRECAL_MIN_LEAD))
    return max(PRECAL_MIN_LEAD, min(PRECAL_MAX_LEAD, lead))


def evaluate_precal_result(wanted, floor, old_target, rem_booked, actual_room, mid_spike=False, no_self_drop=False):
    """Evaluate credibility of a pre-booking calibration probe:
    - Example: wanted=1841, old_target=26, rem_booked=33 -> expected=1834.
      * actual_room=1834 -> valid, new_target=26 (exact match).
      * actual_room=1836 -> valid, new_target=28 (offset +2, recalibrated!).
      * actual_room=1841 -> hit_target=True (keep room immediately; only save memory if clean!).
      * actual_room=1712 (wrong floor), 1810 (deviation > 8), mid_spike=True, OR no_self_drop=True -> INVALID!"""
    if not wanted or not actual_room or not str(actual_room).isdigit():
        return {"valid": False, "hit_target": False, "save_memory": False, "new_target": None, "expected_room": None, "deviation": None, "reason": "bad_room"}
    w_int = int(wanted)
    a_int = int(actual_room)
    expected_room = w_int - (int(rem_booked) - int(old_target))
    if str(actual_room) == str(wanted):
        clean_mem = (not mid_spike) and (not no_self_drop)
        return {
            "valid": True, "hit_target": True, "save_memory": clean_mem, "new_target": int(rem_booked),
            "expected_room": expected_room, "deviation": abs(int(rem_booked) - int(old_target)),
            "reason": "exact_hit" if clean_mem else "exact_hit_unclean_mem",
        }
    if floor and room_floor(str(actual_room)) != str(floor):
        return {
            "valid": False, "hit_target": False, "save_memory": False, "new_target": None,
            "expected_room": expected_room, "deviation": abs(a_int - expected_room),
            "reason": f"wrong_floor({room_floor(str(actual_room))}!={floor})",
        }
    if no_self_drop:
        return {
            "valid": False, "hit_target": False, "save_memory": False, "new_target": None,
            "expected_room": expected_room, "deviation": abs(a_int - expected_room),
            "reason": f"no_self_drop(预约后剩余未从{rem_booked}下降)",
        }
    if mid_spike:
        return {
            "valid": False, "hit_target": False, "save_memory": False, "new_target": None,
            "expected_room": expected_room, "deviation": abs(a_int - expected_room),
            "reason": "mid_probe_spike",
        }
    new_target = int(rem_booked) - (w_int - a_int)
    deviation = abs(new_target - int(old_target))
    if new_target < 1:
        return {
            "valid": False, "hit_target": False, "save_memory": False, "new_target": None,
            "expected_room": expected_room, "deviation": deviation,
            "reason": f"new_target_lt_1({new_target})",
        }
    if deviation > PRECAL_MAX_DEVIATION:
        return {
            "valid": False, "hit_target": False, "save_memory": False, "new_target": None,
            "expected_room": expected_room, "deviation": deviation,
            "reason": f"deviation_too_large({deviation}>{PRECAL_MAX_DEVIATION})",
        }
    return {
        "valid": True, "hit_target": False, "save_memory": True, "new_target": new_target,
        "expected_room": expected_room, "deviation": deviation,
        "reason": "ok",
    }


def on_total_rooms_updated(control, new_tot, prev_tot):
    """React to newly observed `totalnum` (e.g. 265):
    - In `auto` mode: compare against saved memory for `control['room']`.
      * Same total -> apply saved memory (if user didn't manually override) and skip pre-cal.
      * Changed total (or no memory) -> arm pre-cal for the next safe steady-descent window.
    - In `on` mode: if total changed live, re-arm pre-cal."""
    mode = control.get("precal_mode", "auto")
    wanted = control.get("room")
    if not wanted or mode == "off":
        return
    ps = _precal_state(control)
    mem = get_precal_memory(control, wanted)
    key = (wanted, new_tot)
    if mode == "auto":
        if mem and mem.get("total_rooms") == new_tot and isinstance(mem.get("target"), int) and mem["target"] >= 1:
            ps["done_key"] = key
            if ps.get("announced_skip_key") != key:
                ps["announced_skip_key"] = key
                if not control.get("manual_target_override") and control["target"] != mem["target"]:
                    old_t = control["target"]
                    control["target"] = mem["target"]
                    print(f">> precal auto: 总数未变({new_tot}) · 应用记忆 target {old_t} -> {mem['target']} (跳过提前校验)")
                else:
                    print(f">> precal auto: 总数未变({new_tot}) · 记忆匹配 target={mem['target']} (跳过提前校验)")
        else:
            if ps.get("done_key") != key:
                ps["done_key"] = None
            if ps.get("announced_need_key") != key:
                ps["announced_need_key"] = key
                if mem and mem.get("total_rooms") is not None:
                    print(f">> precal auto: 总数变化({mem['total_rooms']}->{new_tot}) · 将在稳定下降时自动提前校验房 {wanted}")
                else:
                    print(f">> precal auto: 房 {wanted} 无总数{new_tot}校准记忆 · 将在稳定下降时自动提前校验")
    elif mode == "on":
        if prev_tot is not None and prev_tot != new_tot:
            ps["done_key"] = None


def precal_need_and_gate(control, now_dt=None, now_m=None):
    """Determine if pre-booking room calibration should trigger RIGHT NOW.
    Returns `(should_fire: bool, reason: str, lead: int, active_slot: tuple|None)`."""
    if now_dt is None:
        now_dt = datetime.now()
    if now_m is None:
        now_m = time.monotonic()
    mode = control.get("precal_mode", "auto")
    lead = compute_precal_lead(control, now_m)
    if mode == "off":
        return False, "off", lead, None
    ps = _precal_state(control)
    if (control.get("peak") or control.get("paused") or control.get("hold")
            or control.get("booking") or ps.get("running")):
        return False, "busy_or_peak", lead, None
    wanted = control.get("room")
    if not wanted or not str(wanted).isdigit():
        return False, "no_room", lead, None

    tot = control.get("total_rooms")
    key = (wanted, tot)
    if mode == "auto":
        if tot is None:
            return False, "wait_total_rooms", lead, None
        mem = get_precal_memory(control, wanted)
        if ps.get("done_key") == key or (mem and mem.get("total_rooms") == tot):
            return False, "memory_match_skip", lead, None
    else:  # mode == "on"
        if ps.get("done_key") == key:
            return False, "already_calibrated", lead, None

    if ps.get("attempts_key") == key and ps.get("attempts", 0) >= 2:
        return False, "max_attempts", lead, None
    if ps.get("last_attempt_at", 0.0) > 0 and (now_m - ps["last_attempt_at"]) < PRECAL_RETRY_COOLDOWN:
        return False, "retry_cooldown", lead, None

    # Active slot lookup
    ae = control.get("api_engine") or {}
    sig = ae.get("slot_sig")
    if ae.get("status") == "active" and sig and len(sig) >= 2 and sig[1]:
        active_slot = sig[1]
    else:
        active_slot = earliest_active_slot(control)
    if not active_slot:
        return False, "no_slot", lead, None

    # Hard safety guard 1: NEVER book if < 150s before slot start (prevents 15-min lock!)
    bdate = control.get("booking_date") or now_dt.date()
    secs_to_start = (slot_start_dt(active_slot[0], now_dt, bdate) - now_dt).total_seconds()
    if secs_to_start < PRECAL_MIN_SLOT_LEAD_SECONDS:
        return False, f"near_slot_start({int(secs_to_start)}s<{PRECAL_MIN_SLOT_LEAD_SECONDS}s)", lead, active_slot

    # Hard safety guard 2: NEVER calibrate during every 5-min late-cancellation release window!
    if in_late_release_block(now_dt):
        return False, "release_window_block", lead, active_slot

    # Hard safety guard 3: ONLY valid during steady downward descent (never right after sudden increase!)
    rem = control.get("last_remaining")
    ct = _cal_tracker(control)
    sf = ct.get("spike_floor")
    if sf is not None and (rem is None or rem >= sf):
        return False, f"wait_below_spike_floor({rem}>={sf})", lead, active_slot
    if ct.get("spike_dirty"):
        return False, f"wait_drop_after_spike(floor={sf})", lead, active_slot
    if ct.get("drops_since_spike", 0) < 2:
        return False, f"need_steady_drops({ct.get('drops_since_spike', 0)}/2)", lead, active_slot
    if ct.get("last_spike_at", 0.0) > 0 and (now_m - ct["last_spike_at"]) < 25.0:
        return False, "spike_cooldown", lead, active_slot

    # Trigger window: target + 4 <= rem <= target + lead (lead <= 10)
    tgt = control["target"]
    if rem is None:
        return False, "no_rem", lead, active_slot
    if rem > tgt + lead:
        return False, f"too_high({rem}>{tgt + lead})", lead, active_slot
    if rem < tgt + PRECAL_MIN_LEAD:
        return False, f"too_close({rem}<{tgt + PRECAL_MIN_LEAD})", lead, active_slot
    return True, "ready", lead, active_slot


def precal_status_text(control, verbose=False):
    mode = control.get("precal_mode", "auto")
    ps = _precal_state(control)
    wanted = control.get("room")
    tot = control.get("total_rooms")
    mem = get_precal_memory(control, wanted) if wanted else None
    if mode == "off":
        return "off (已关闭)" if verbose else "off"
    if ps.get("running"):
        return f"{mode} (校验中...)"
    if not verbose:
        if wanted and mem and tot is not None and mem.get("total_rooms") == tot:
            return f"{mode} (已记忆·总{tot}->t{mem['target']})"
        if ps.get("done_key") and ps["done_key"][0] == wanted:
            return f"{mode} (本轮已校)"
        return f"{mode} (待校验·<=+{PRECAL_MAX_LEAD})"
    ok, rsn, lead, sl = precal_need_and_gate(control)
    ct = _cal_tracker(control)
    lines = [
        f"提前校验模式: {mode} | 目标房号: {wanted or '未设'} | 当前目标: {control.get('target')} | 当前总数: {tot or '待读取'}",
        f"  当前状态: {'就绪' if ok else rsn} | 动态提前量: +{lead} (上限 +{PRECAL_MAX_LEAD}) | 下降步数: {ct.get('drops_since_spike', 0)} | 突变脏标记: {ct.get('spike_dirty')} (水位线<{ct.get('spike_floor')})",
    ]
    if mem:
        lines.append(f"  历史记忆(房{wanted}): 总数={mem.get('total_rooms')} -> target={mem.get('target')} (探针剩{mem.get('probe_rem')}->房{mem.get('probe_room')} · {mem.get('updated')})")
    else:
        lines.append(f"  历史记忆(房{wanted or '?'}): 暂无")
    lines.append("用法: precal on / auto / off / clear")
    return "\n".join(lines)


async def run_precal_probe(tab_no, page, control, busy, rem_before, slot_rng):
    """Execute one pre-booking room calibration probe on `tab_no` WITHOUT pausing or blocking
    remaining-count monitoring! Evaluates credibility, updates target & memory if valid,
    and cancels the probe room in the background while live monitoring continues uninterrupted."""
    ps = _precal_state(control)
    wanted = control.get("room")
    floor = control.get("floor")
    old_target = control["target"]
    tot = control.get("total_rooms")
    key = (wanted, tot)
    diag = control.get("diag")

    ps["running"] = True
    ps["last_attempt_at"] = time.monotonic()
    if ps.get("attempts_key") != key:
        ps["attempts_key"] = key
        ps["attempts"] = 1
    else:
        ps["attempts"] = ps.get("attempts", 0) + 1

    # Lock booking ONLY to prevent double-booking on Account 1 while holding probe room.
    # NEVER set `booking_active = True` during read/cancel so remaining-count monitoring runs 100% non-stop!
    control["booking"] = True
    control["locked"].add(tab_no)
    kept_jackpot = False
    probe_room = None
    try:
        print(f"{time.strftime('%H:%M:%S')}  >> precal 开始校验: [{slot_rng[0]}] 剩{rem_before} (目标{old_target}/房{wanted}) · tab {tab_no} (监测持续运行)")
        if diag:
            diag.log_event("PRECAL_START", {"tab": tab_no, "slot": slot_rng[0], "rem": rem_before, "target": old_target, "room": wanted, "total_rooms": tot})

        # Ensure tab is on the exact active slot and open popup if not already armed
        pre_armed = await is_visible(page, "开始自动分配")
        if not pre_armed:
            await ensure_popup_closed(page)
            if control["slots"].get(tab_no) != slot_rng:
                pl = plan_for_start(slot_rng[0])
                if pl is None:
                    return
                ok_s = await setup_tab(tab_no, page, pl, parallel=True, target_date=control.get("booking_date"), control=control)
                page = _live_page_for_tab(control, tab_no, page)
                if not ok_s:
                    return
                control["slots"][tab_no] = slot_rng
            await fast_click_text(page, "自动分配查询", timeout=8000)
            st_p = await wait_state(page, tab_no=tab_no, diag=diag, timeout=20)
            if st_p != "ok":
                await dismiss_any_modal(page)
                return
            rem_now, body_text = await read_remaining_with_text(page)
            if rem_now is not None:
                rem_before = rem_now
        else:
            if control.get("armed_tab") == tab_no:
                control["armed_tab"] = None
            body_text = await page_text(page)

        # Final micro-check right before clicking book: slot still >= 120s away & not in release window!
        now_ck = datetime.now()
        bdate = control.get("booking_date") or now_ck.date()
        if ((slot_start_dt(slot_rng[0], now_ck, bdate) - now_ck).total_seconds() < 120
                or in_late_release_block(now_ck)):
            await fast_close_popup(page)
            print(">> precal 中止: 临近开场或放号窗口，放弃本次校验")
            return

        digits = len(wanted) if wanted else ROOM_DIGITS
        before = set(room_candidates(body_text, digits))
        t_click = time.monotonic()
        await fast_click_text(page, "开始自动分配", timeout=5000)

        # Wait for room number while API/other tabs keep monitoring remaining count non-stop!
        status, val = await read_booked_room(page, digits, before, tab_no=tab_no, diag=diag)
        t_got_room = time.monotonic()
        if status in ("has_booking", "limit_reached"):
            print(f">> precal 跳过: {val}")
            ps["done_key"] = key
            await dismiss_any_modal(page)
            return
        if status != "ok" or not val:
            print(f">> precal 未读到房号 ({status}/{val}) · 不修改目标")
            await dismiss_any_modal(page)
            return

        probe_room = val
        # Self-consumption verification: our own booking MUST reduce remaining by >= 1 (e.g. 33 -> <=32)!
        # If live monitoring hasn't observed a drop yet, wait briefly (up to 3.2s) for a guaranteed fresh reading
        # completed after `t_got_room` (firing 1 direct API check if idle/slow mode) BEFORE cancelling!
        def _post_vals_since(ts_cut):
            return [v for (t_h, v) in (control.get("history") or []) if t_h >= ts_cut]

        post_vals = _post_vals_since(t_click + 0.3)
        saw_self_drop = any(v <= rem_before - 1 for v in post_vals)
        if not saw_self_drop:
            ae_chk = control.get("api_engine") or {}
            # In slow/seq mode, fire one immediate direct API check so we don't wait 60s
            if (is_api_allowed(control) and ae_chk.get("status") == "active"
                    and control.get("http_pool") is not None and control.get("api_checking", 0) == 0):
                try:
                    st_v, _, txt_v = await asyncio.wait_for(
                        control["http_pool"].request(ae_chk["method"], ae_chk["url"], ae_chk["headers"], ae_chk["body"]),
                        timeout=4.0,
                    )
                    if st_v == 200:
                        pl_v = await _decrypt_api_response(control, txt_v) if ae_chk.get("enc_field") else txt_v
                        rem_v = _extract_remaining_from_payload(pl_v, ae_chk.get("json_path")) if pl_v else None
                        if rem_v is not None:
                            record_reading(control, rem_v)
                except Exception:
                    pass
            else:
                # Wait up to 3.2s for an already in-flight live reading to complete after `t_got_room`
                wait_end = time.monotonic() + 3.2
                while time.monotonic() < wait_end:
                    pv = _post_vals_since(t_click + 0.3)
                    if any(v <= rem_before - 1 for v in pv):
                        break
                    if any(t_h >= t_got_room for (t_h, _) in (control.get("history") or [])):
                        break
                    await asyncio.sleep(0.15)
            post_vals = _post_vals_since(t_click + 0.3)
            saw_self_drop = any(v <= rem_before - 1 for v in post_vals)

        # If we have post-booking readings and remaining NEVER dropped below `rem_before` (e.g. stayed 33),
        # a hidden simultaneous cancellation (+1/-1) or stale reading occurred -> DO NOT trust room mapping!
        no_self_drop = bool(post_vals) and (not saw_self_drop)
        ct = _cal_tracker(control)
        cur_rem_after = control.get("last_remaining")
        mid_spike = bool(
            ct.get("spike_dirty")
            or any(v > rem_before for v in post_vals)
            or (cur_rem_after is not None and cur_rem_after > rem_before)
        )
        ev = evaluate_precal_result(
            wanted, floor, old_target, rem_before, probe_room,
            mid_spike=mid_spike, no_self_drop=no_self_drop,
        )
        ps["last_result"] = ev

        if no_self_drop:
            # Flag hidden +1 cancellation dirty state with watermark `rem_before` (e.g. 33) -> must drop < 33!
            ct["spike_dirty"] = True
            ct["drops_since_spike"] = 0
            ct["last_spike_at"] = time.monotonic()
            prev_sf = ct.get("spike_floor")
            ct["spike_floor"] = rem_before if prev_sf is None else min(prev_sf, rem_before)

        if diag:
            diag.log_event("PRECAL_RESULT", {
                "rem_booked": rem_before, "post_vals": post_vals[-6:], "saw_self_drop": saw_self_drop,
                "no_self_drop": no_self_drop, "probe_room": probe_room, "old_target": old_target,
                "total_rooms": tot, **ev,
            })

        if ev["hit_target"]:
            kept_jackpot = True
            if ev.get("save_memory", True):
                update_precal_memory(control, wanted, control.get("total_rooms"), ev["new_target"], rem_before, probe_room)
                ps["done_key"] = (wanted, control.get("total_rooms"))
            print(f"\n>>> 🎯 precal 提前校验直接命中目标房 {probe_room} (剩{rem_before})! 立即保留！")
            booked_ok(tab_no, control, probe_room, wanted, rem_before)
            return

        if ev["valid"]:
            new_t = ev["new_target"]
            cur_tot = control.get("total_rooms")
            control["target"] = new_t
            remember(control, target=new_t)
            update_precal_memory(control, wanted, cur_tot, new_t, rem_before, probe_room)
            ps["done_key"] = (wanted, cur_tot)
            if new_t != old_target:
                print(f">> precal 校验有效: 剩{rem_before}->房{probe_room} (预期{ev['expected_room']}) · 目标 {old_target} -> {new_t} (总{cur_tot or '?'}) · 后台取消中(监测不停)")
            else:
                print(f">> precal 校验吻合: 剩{rem_before}->房{probe_room} (预期{ev['expected_room']}) · 确认 target={new_t} (总{cur_tot or '?'}) · 后台取消中(监测不停)")
        else:
            print(f">> precal 校验无效({ev['reason']}): 剩{rem_before}->房{probe_room} (预期{ev['expected_room']}) · 保持 target={old_target} 且不覆盖记忆 · 后台取消中")

        # Cancel probe room immediately while remaining-count monitoring continues uninterrupted!
        control["resolving_room"] = probe_room
        try:
            await cancel_with_retry(page, control, probe_room)
            print(f">> precal 探针房 {probe_room} 已取消 · 继续监控 (target={control['target']})")
        except Exception as ce:
            print(f"!! precal 探针房 {probe_room} 自动取消失败 ({str(ce)[:80]})，请到 Chrome 手动取消！")
            alert(f"⚠️ 校验房 {probe_room} 取消失败", "请到 Chrome 手动取消探针房", "critical")
        finally:
            control["resolving_room"] = None

        # Release booking lock FIRST so real target booking can fire immediately if needed!
        control["booking"] = False
        # Restore tab cleanly in background (or replace if broken)
        try:
            await reload_tab(tab_no, page, control)
            control["locked"].discard(tab_no)
        except Exception:
            control["needs_reset"].add(tab_no)
    except asyncio.CancelledError:
        raise
    except Exception as e:
        print(f">> precal 异常 ({str(e)[:80]}) · 不影响主监控")
        control["needs_reset"].add(tab_no)
    finally:
        ps["running"] = False
        if not kept_jackpot:
            control["booking"] = False
        if tab_no in busy:
            busy[tab_no] = False


def note_total_rooms(control, plain_text):
    tot = _extract_totalnum_from_payload(plain_text)
    if tot is None:
        return
    prev = control.get("total_rooms")
    control["total_rooms"] = tot
    if prev is not None and prev != tot:
        print(f">> totalnum: {prev} -> {tot}")
    on_total_rooms_updated(control, tot, prev)


def _extract_remaining_from_payload(text, json_path=None):
    """Extract integer remaining count from JSON/text response using captured json_path or text regex."""
    if not text:
        return None
    if json_path:
        try:
            obj = json.loads(text)
            val = _read_json_path(obj, json_path)
            if val is not None:
                return val
        except Exception:
            pass
    m = re.search(rf"(?<!\d)(\d+)\s*个\s*{REMAINING_LABEL}", text)
    if m:
        return int(m.group(1))
    return None


async def _detect_page_protocol(page, url_substring):
    try:
        proto = await page.evaluate("""(sub) => {
            const entries = performance.getEntriesByType('resource') || [];
            for (let i = entries.length - 1; i >= 0; i--) {
                if (entries[i].name && entries[i].name.includes(sub)) {
                    return entries[i].nextHopProtocol || 'unknown';
                }
            }
            return 'unknown';
        }""", url_substring)
        return proto or "unknown"
    except Exception:
        return "unknown"


# 100% side-effect-free CryptoJS live decryptor discovery.
# NEVER calls arbitrary/unknown Webpack functions (prevents accidental window.print / alert / navigation).
# ONLY replays the pure cryptographic `.decrypt()` call captured live from the page's own query.
DISCOVER_DECRYPTOR_JS = r"""
([sampleCipher, expectedRem]) => {
  const expectStr = String(expectedRem);

  function waToUtf8(wa) {
    if (!wa) return '';
    if (typeof wa === 'string') return wa;
    if (!Array.isArray(wa.words) || typeof wa.sigBytes !== 'number' || wa.sigBytes <= 0 || wa.sigBytes > 65536) {
      return '';
    }
    const n = wa.sigBytes;
    const bytes = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      bytes[i] = (wa.words[i >>> 2] >>> (24 - (i % 4) * 8)) & 0xff;
    }
    try {
      return new TextDecoder('utf-8', { fatal: false }).decode(bytes);
    } catch (e) {
      let s = '';
      for (let i = 0; i < n; i++) s += String.fromCharCode(bytes[i]);
      return s;
    }
  }

  function bytesToWA(bytes, waProto) {
    const words = [];
    for (let i = 0; i < bytes.length; i++) {
      words[i >>> 2] = (words[i >>> 2] || 0) | ((bytes[i] & 0xff) << (24 - (i % 4) * 8));
    }
    if (waProto && typeof waProto.create === 'function') {
      return waProto.create(words, bytes.length);
    }
    return { words: words, sigBytes: bytes.length };
  }

  function b64ToBytes(s) {
    const clean = String(s).replace(/\s+/g, '');
    const bin = atob(clean);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  function hexToBytes(s) {
    const clean = String(s).replace(/\s+/g, '');
    if (clean.length % 2 !== 0 || !/^[0-9a-fA-F]+$/.test(clean)) return null;
    const out = new Uint8Array(clean.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(clean.substr(i * 2, 2), 16);
    return out;
  }

  function isCryptoJunk(obj) {
    if (!obj || typeof obj !== 'object') return false;
    if ('$super' in obj || ('words' in obj && 'sigBytes' in obj)) return true;
    if (obj.ciphertext && typeof obj.ciphertext === 'object' && ('words' in obj.ciphertext || 'sigBytes' in obj.ciphertext)) return true;
    return false;
  }

  function hasNamedIntMatch(obj, targetInt, depth) {
    if (!obj || typeof obj !== 'object' || depth > 6 || isCryptoJunk(obj)) return false;
    if (Array.isArray(obj)) {
      for (let i = 0; i < Math.min(obj.length, 20); i++) {
        if (obj[i] && typeof obj[i] === 'object' && hasNamedIntMatch(obj[i], targetInt, depth + 1)) return true;
      }
      return false;
    }
    for (const k of Object.keys(obj)) {
      if (k === '$super' || k === 'words' || k === 'sigBytes' || k === 'ciphertext') continue;
      const v = obj[k];
      if (typeof v === 'number' && v === targetInt) return true;
      if (typeof v === 'string') {
        const vs = v.trim();
        if (/^\d+$/.test(vs) && Number(vs) === targetInt) return true;
        if (vs.startsWith('{') || vs.startsWith('[')) {
          try {
            const inner = JSON.parse(vs);
            if (inner && typeof inner === 'object' && hasNamedIntMatch(inner, targetInt, depth + 1)) return true;
          } catch (e) {}
        }
      }
      if (v && typeof v === 'object' && hasNamedIntMatch(v, targetInt, depth + 1)) return true;
    }
    return false;
  }

  function validateDecryptedOutput(rawOut, wrapFn, label) {
    if (!rawOut || typeof rawOut !== 'string') return null;
    const cleaned = rawOut.replace(/\u0000+$/g, '').trim();
    if (cleaned.length < 4 || cleaned === sampleCipher) return null;
    if (cleaned.includes('"sigBytes"') || cleaned.includes('"$super"') || cleaned.includes('"ciphertext"')) return null;
    if (!cleaned.includes(expectStr)) return null;

    let validBusiness = false;
    try {
      const parsed = JSON.parse(cleaned);
      if (parsed && typeof parsed === 'object' && !isCryptoJunk(parsed)) {
        if (hasNamedIntMatch(parsed, Number(expectedRem), 0)) validBusiness = true;
      }
    } catch (e) {}
    if (!validBusiness && cleaned.includes('剩余可用数')) validBusiness = true;
    if (!validBusiness) return null;

    window.__pm_decrypt = wrapFn;
    return { ok: true, label: label, decrypted: cleaned };
  }

  // 0) Already verified on this page?
  if (typeof window.__pm_decrypt === 'function') {
    try {
      const out = window.__pm_decrypt(sampleCipher);
      const hit = validateDecryptedOutput(out, window.__pm_decrypt, 'cached');
      if (hit) return hit;
    } catch (e) {}
  }

  // 1) Replay ONLY live-captured pure cryptographic `.decrypt()` calls (ZERO UI side effects!)
  const capturedCalls = Array.isArray(window.__pm_crypto_calls) ? window.__pm_crypto_calls : [];
  const callDiag = [];
  for (let i = capturedCalls.length - 1; i >= 0; i--) {
    const rec = capturedCalls[i];
    if (!rec || typeof rec.origDecrypt !== 'function') continue;

    // Build safe ciphertext preprocessors (no external CryptoJS encoder dependency needed!)
    const preps = [
      ['direct', (s) => s],
      ['b64-wa', (s) => ({ ciphertext: bytesToWA(b64ToBytes(s), rec.waProto) })],
      ['hex-wa', (s) => {
        const b = hexToBytes(s);
        return b ? { ciphertext: bytesToWA(b, rec.waProto) } : null;
      }],
    ];
    if (rec.b64Parse) preps.push(['b64-cjs', (s) => ({ ciphertext: rec.b64Parse(s) })]);
    if (rec.hexParse) preps.push(['hex-cjs', (s) => ({ ciphertext: rec.hexParse(s) })]);

    let samplePreview = '';
    for (const [encKind, prep] of preps) {
      try {
        const arg = prep(sampleCipher);
        if (!arg) continue;
        const wa = rec.origDecrypt.call(rec.cipherObj, arg, rec.key, rec.cfg);
        const plain = waToUtf8(wa);
        if (!samplePreview && plain) samplePreview = plain.slice(0, 80);
        const hit = validateDecryptedOutput(plain, (s) => {
          const a = prep(s);
          if (!a) return '';
          const w = rec.origDecrypt.call(rec.cipherObj, a, rec.key, rec.cfg);
          return waToUtf8(w).replace(/\u0000+$/g, '').trim();
        }, 'live-crypto:' + rec.label + ':' + encKind);
        if (hit) return hit;
      } catch (e) {}
    }
    callDiag.push({
      label: rec.label,
      inType: rec.inType,
      outSigBytes: rec.outSigBytes,
      origPlainLen: rec.origPlainLen,
      origHasRem: rec.origHasRem,
      previewHead: (rec.origPlainHead || samplePreview || '').replace(/[0-9A-Za-z]{8,}/g, '<MASK>').slice(0, 60),
    });
  }

  return {
    ok: false,
    crypto_calls_captured: capturedCalls.length,
    call_diag: callDiag.slice(0, 4),
  };
}
"""

JSON_PARSE_HOOK_JS = r"""
() => {
  function waToUtf8(wa) {
    if (!wa || !Array.isArray(wa.words) || typeof wa.sigBytes !== 'number' || wa.sigBytes <= 0 || wa.sigBytes > 65536) {
      return '';
    }
    const n = wa.sigBytes;
    const bytes = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      bytes[i] = (wa.words[i >>> 2] >>> (24 - (i % 4) * 8)) & 0xff;
    }
    try {
      return new TextDecoder('utf-8', { fatal: false }).decode(bytes);
    } catch (e) {
      return '';
    }
  }

  // 1) Lightweight JSON.parse observer (read-only)
  if (!window.__pm_jparse_hooked) {
    window.__pm_jparse_hooked = true;
    window.__pm_last_parsed = [];
    const orig = JSON.parse;
    JSON.parse = function(text, reviver) {
      const res = orig.call(this, text, reviver);
      try {
        if (typeof text === 'string' && text.length >= 10 && text.length <= 4000 && text.trim().startsWith('{')) {
          window.__pm_last_parsed.push(text);
          if (window.__pm_last_parsed.length > 10) window.__pm_last_parsed.shift();
        }
      } catch (e) {}
      return res;
    };
  }

  // 2) Hook ONLY pure CryptoJS Cipher.decrypt inside Webpack cache (ZERO side effects!)
  if (window.__pm_crypto_hooked) return;
  window.__pm_crypto_hooked = true;
  window.__pm_crypto_calls = [];
  try {
    let wreq = window.__pm_wreq || null;
    if (!wreq) {
      if (Array.isArray(window.webpackJsonp)) {
        window.webpackJsonp.push([['__pm_chook'], {
          '__pm_chook': function(m, e, r) { wreq = r; }
        }, [['__pm_chook']]]);
      } else if (typeof window.webpackJsonp === 'function') {
        window.webpackJsonp(['__pm_chook'], {
          '__pm_chook': function(m, e, r) { wreq = r; }
        }, ['__pm_chook']);
      } else {
        for (const k of Object.keys(window)) {
          if (k.startsWith('webpackChunk') && Array.isArray(window[k])) {
            window[k].push([['__pm_chook'], {}, (r) => { wreq = r; }]);
            if (wreq) break;
          }
        }
      }
      if (wreq) window.__pm_wreq = wreq;
    }
    if (!wreq || !wreq.c) return;

    let hexParse = null, b64Parse = null;
    const cipherTargets = [];
    const testWA = { words: [0x61626364], sigBytes: 4 };

    function inspectObj(label, obj) {
      if (!obj || typeof obj !== 'object') return;
      if (obj.enc && typeof obj.enc === 'object') {
        if (obj.enc.Hex && typeof obj.enc.Hex.parse === 'function') hexParse = obj.enc.Hex.parse;
        if (obj.enc.Base64 && typeof obj.enc.Base64.parse === 'function') b64Parse = obj.enc.Base64.parse;
      }
      if (typeof obj.stringify === 'function' && typeof obj.parse === 'function') {
        try {
          const s = obj.stringify(testWA);
          if (s === '61626364' && !hexParse) hexParse = obj.parse;
          else if (s === 'YWJjZA==' && !b64Parse) b64Parse = obj.parse;
        } catch (e) {}
      }
      for (const cname of ['AES', 'DES', 'TripleDES', 'RC4', 'Rabbit']) {
        const cobj = obj[cname];
        if (cobj && typeof cobj.decrypt === 'function' && typeof cobj.encrypt === 'function') {
          cipherTargets.push([label + '.' + cname, cobj]);
        }
      }
      if (typeof obj.decrypt === 'function' && typeof obj.encrypt === 'function') {
        cipherTargets.push([label, obj]);
      }
    }

    for (const mid of Object.keys(wreq.c)) {
      const exp = wreq.c[mid] && wreq.c[mid].exports;
      inspectObj(mid, exp);
      if (exp && exp.default && typeof exp.default === 'object') {
        inspectObj(mid + '.default', exp.default);
      }
    }

    const hookedObjs = new Set();
    for (const [label, cobj] of cipherTargets) {
      if (hookedObjs.has(cobj) || cobj.__pm_wrapped) continue;
      hookedObjs.add(cobj);
      const origDec = cobj.decrypt;
      cobj.__pm_wrapped = true;
      cobj.decrypt = function(ciphertext, key, cfg) {
        const res = origDec.call(this, ciphertext, key, cfg);
        try {
          const origPlain = waToUtf8(res);
          const waProto = res && (res.create ? res : (res.constructor && res.constructor.create ? res.constructor : null));
          window.__pm_crypto_calls.push({
            label: label,
            cipherObj: this,
            origDecrypt: origDec,
            key: key,
            cfg: cfg,
            waProto: waProto,
            hexParse: hexParse,
            b64Parse: b64Parse,
            inType: typeof ciphertext === 'string'
              ? ('str:' + ciphertext.length)
              : (ciphertext && ciphertext.ciphertext ? ('cp:' + ciphertext.ciphertext.sigBytes) : typeof ciphertext),
            outSigBytes: res && typeof res.sigBytes === 'number' ? res.sigBytes : -1,
            origPlainLen: origPlain.length,
            origPlainHead: origPlain.slice(0, 60),
            origHasRem: origPlain.includes('{'),
          });
          if (window.__pm_crypto_calls.length > 8) window.__pm_crypto_calls.shift();
        } catch (e) {}
        return res;
      };
    }
  } catch (e) {}
}
"""


def _find_encrypted_wrapper_field(resp_text):
    """Detect encrypted JSON wrapper like {"resultdata": "<long base64/hex string>"}.
    Returns (field_name, cipher_str) or (None, None)."""
    try:
        obj = json.loads(resp_text)
    except Exception:
        return None, None
    if not isinstance(obj, dict):
        return None, None
    # Prioritize common encrypted wrapper field names
    for k in ("resultdata", "resultData", "data", "body", "result", "content", "encryptData"):
        v = obj.get(k)
        if isinstance(v, str) and len(v) >= 32 and not v.lstrip().startswith("{"):
            return k, v
    if len(obj) == 1:
        k, v = next(iter(obj.items()))
        if isinstance(v, str) and len(v) >= 32 and not v.lstrip().startswith("{"):
            return k, v
    return None, None


async def _decrypt_api_response(control, raw_text):
    """If API uses encrypted wrapper (e.g. `resultdata`), decrypt it via cached ciphertext map
    or multi-host `window.__pm_decrypt` (~0.3ms) with automatic failover across backup tabs.
    If all decrypt hosts lost context (e.g. page reloaded), triggers 0s hot-reacquire immediately."""
    ae = control.get("api_engine") or {}
    enc_field = ae.get("enc_field")
    if not enc_field:
        return raw_text
    try:
        obj = json.loads(raw_text)
        cipher = obj.get(enc_field)
    except Exception:
        return None
    if not isinstance(cipher, str) or not cipher:
        return None
    cache = ae.setdefault("cipher_cache", {})
    if cipher in cache:
        return cache[cipher]

    # Build prioritized candidate list: primary decrypt_page -> backup decrypt_pages -> any other live tab
    cands = []
    seen_ids = set()
    def _add_pg(pg):
        if pg is not None and id(pg) not in seen_ids:
            seen_ids.add(id(pg))
            cands.append(pg)

    _add_pg(ae.get("decrypt_page"))
    for pg in list(ae.get("decrypt_pages") or []):
        _add_pg(pg)
    for _, pg in list(control.get("chosen") or []):
        _add_pg(pg)

    dead_hosts = []
    for pg in cands:
        try:
            plain = await pg.evaluate("(s) => window.__pm_decrypt ? window.__pm_decrypt(s) : null", cipher)
        except Exception:
            dead_hosts.append(pg)
            continue
        if isinstance(plain, str) and plain:
            ae["decrypt_page"] = pg
            dpages = ae.setdefault("decrypt_pages", [])
            if pg not in dpages:
                dpages.insert(0, pg)
            if len(cache) > 64:
                cache.clear()
            cache[cipher] = plain
            for dp in dead_hosts:
                if dp in dpages:
                    dpages.remove(dp)
            return plain
        dead_hosts.append(pg)

    # All candidate pages lost `window.__pm_decrypt` (e.g. page reloaded/navigated) -> 0s hot-reacquire!
    if ae.get("status") == "active":
        schedule_api_recovery(control, "解密宿主页面已刷新，热重建中", immediate=True)
    return None


async def try_register_backup_decryptor(control, page, tab_no, captures, expected_rem):
    """Passively install `window.__pm_decrypt` onto up to 3 backup tabs so API survives
    booking/cancel/reload on Tab 1 with ZERO downtime."""
    ae = control.get("api_engine")
    if not ae or ae.get("status") != "active" or not ae.get("enc_field"):
        return
    dpages = ae.setdefault("decrypt_pages", [])
    if page in dpages or len(dpages) >= 3:
        return
    for cap in reversed(captures or []):
        if cap.get("status") != 200 or not cap.get("text"):
            continue
        ef, cipher = _find_encrypted_wrapper_field(cap["text"])
        if not ef or not cipher:
            continue
        try:
            res = await page.evaluate(DISCOVER_DECRYPTOR_JS, [cipher, expected_rem])
            if isinstance(res, dict) and res.get("ok"):
                if page not in dpages:
                    dpages.append(page)
                return
        except Exception:
            return


def api_queue_target_size(control):
    val = control.get("api_queue_size", API_QUEUE_SIZE)
    try:
        return max(0, min(10, int(val)))
    except Exception:
        return API_QUEUE_SIZE


def desired_api_queue_slots(control, base_slot_sig=None):
    """Return ordered list of up to `api_queue_target_size` future `(booking_date, (s, e))` slot_sigs
    immediately following the active API slot (stopping cleanly at LAST_START_MIN = 21:30)."""
    q_size = api_queue_target_size(control)
    if q_size <= 0:
        return []
    ae = control.get("api_engine") or {}
    sig = base_slot_sig if base_slot_sig is not None else ae.get("slot_sig")
    if not sig or len(sig) < 2 or not sig[1]:
        return []
    bdate, cur_rng = sig[0], sig[1]
    if bdate is None:
        bdate = control.get("booking_date") or datetime.now().date()
    cur_min = to_min(cur_rng[0])
    out = []
    for k in range(1, q_size + 1):
        nm = cur_min + k * SHIFT_MINUTES
        if nm > LAST_START_MIN:
            break
        pl = plan_for_start(from_min(nm))
        if pl is None:
            break
        out.append((bdate, (pl[0], pl[1])))
    return out


def prune_expired_api_queue(control, now_dt=None):
    """Remove any expired or out-of-date entries from `ae['queue']`."""
    ae = control.get("api_engine")
    if not ae:
        return {}
    q = ae.setdefault("queue", {})
    if not q:
        return q
    if now_dt is None:
        now_dt = datetime.now()
    cur_bdate = control.get("booking_date") or now_dt.date()
    for key in list(q.keys()):
        kd, krng = key
        if kd != cur_bdate or now_dt >= slot_start_dt(krng[0], now_dt, kd) - timedelta(seconds=SHIFT_LEAD_SECONDS):
            q.pop(key, None)
    return q


def format_api_magazine_status(control):
    ae = control.get("api_engine") or {}
    q_size = api_queue_target_size(control)
    sig = ae.get("slot_sig")
    cur_s = sig[1][0] if (sig and len(sig) >= 2 and sig[1]) else "未激活"
    q_want = desired_api_queue_slots(control)
    q = prune_expired_api_queue(control)
    ready = [s[1][0] for s in q_want if s in q]
    missing = [s[1][0] for s in q_want if s not in q]
    arm_txt = f"tab {control['armed_tab']}" if control.get("armed_tab") else "无"
    narm_txt = f"tab {control['next_armed_tab']}" if control.get("next_armed_tab") else "待预热"
    lines = [
        f"API 弹夹配置: {q_size} 发 | 当前激活: [{cur_s}] (热备 {arm_txt} · 下段热备 {narm_txt})",
        f"  待命已装 ({len(ready)}/{len(q_want)}): " + (" · ".join(ready) if ready else "空"),
    ]
    if missing:
        lines.append(f"  待补装 ({len(missing)}): " + " · ".join(missing) + (" (正在后台装弹...)" if ae.get("queue_busy") else ""))
    lines.append("用法: mag <0..10>  (默认 5，设 0 关闭弹夹预抓)")
    return "\n".join(lines)


def promote_queued_api(control, reason="", target_slot_sig=None, force_next=False):
    """0ms zero-downtime hot handoff: pops the next valid pre-fetched API template from the
    5-shot magazine and atomically installs it as the active API WITHOUT dropping `status='active'`!
    Also promotes `next_armed_tab` -> `armed_tab` in 0ms when already pre-armed on that slot.
    Returns True if promoted cleanly (0ms downtime), False if magazine had no matching entry."""
    ae = control.get("api_engine")
    if not ae or not is_api_allowed(control):
        return False
    q = prune_expired_api_queue(control)
    if not q:
        return False

    now_dt = datetime.now()
    bdate = control.get("booking_date") or now_dt.date()
    chosen_key = None
    if target_slot_sig is not None and target_slot_sig in q:
        chosen_key = target_slot_sig
    else:
        # Pick the earliest valid queued slot strictly later than current (or earliest valid overall)
        cur_sig = ae.get("slot_sig")
        cur_min = to_min(cur_sig[1][0]) if (cur_sig and len(cur_sig) >= 2 and cur_sig[1]) else -1
        valid_keys = sorted(q.keys(), key=lambda k: (k[0], to_min(k[1][0])))
        later_keys = [k for k in valid_keys if k[0] == bdate and to_min(k[1][0]) > cur_min]
        cand_key = later_keys[0] if later_keys else (valid_keys[0] if valid_keys else None)
        if cand_key is not None:
            # Guard: never jump past an even earlier non-expired slot still running on live tabs
            # (unless `force_next=True` because server explicitly returned EXPIRED_TEXT or slot reached expiry)!
            live_early = earliest_active_slot(control)
            if force_next or live_early is None or to_min(cand_key[1][0]) <= to_min(live_early[0]):
                chosen_key = cand_key

    if chosen_key is None:
        return False

    tmpl = q.pop(chosen_key)
    new_bdate, new_rng = chosen_key

    # Find a live tab already sitting on `new_rng` (prefer `next_armed_tab`!)
    next_arm = control.get("next_armed_tab")
    promoted_arm = None
    new_src_tab = None
    for n, pg in list(control.get("chosen") or ()):
        if n in control.get("dead", ()) or n in control.get("locked", ()) or n in control.get("manual", ()):
            continue
        if n == ae.get("queue_loader_tab"):
            continue
        if (control.get("slots") or {}).get(n) == new_rng:
            if new_src_tab is None:
                new_src_tab = n
            if n == next_arm:
                promoted_arm = n
                new_src_tab = n
                break

    # Disarm OLD armed_tab (leaving promoted_arm open!)
    old_arm = control.get("armed_tab")
    if old_arm is not None and old_arm != promoted_arm:
        disarm_tab_by_key(control, "armed_tab")
    else:
        control["armed_tab"] = None
    if promoted_arm is not None:
        control["armed_tab"] = promoted_arm
        control["next_armed_tab"] = None
    else:
        disarm_tab_by_key(control, "next_armed_tab")

    # Atomic swap of active API template (status STAYS "active" -> 0ms gap!)
    ae.update({
        "status": "active",
        "url": tmpl["url"],
        "method": tmpl["method"],
        "headers": dict(tmpl["headers"]),
        "body": tmpl["body"],
        "json_path": tmpl["json_path"],
        "enc_field": tmpl["enc_field"],
        "slot_sig": chosen_key,
        "slot_gen": ae.get("slot_gen", 0) + 1,
        "source_tab": new_src_tab,
        "fail_streak": 0,
        "stale_strikes": 0,
        "last_ok_at": time.monotonic(),
        "stall_announced": False,
        "reason": "",
    })

    # Reset per-slot reading history so old slot's count never triggers false crossing on the new slot
    control["base_start"] = new_rng[0]
    control["last_remaining"] = None
    control["history"] = []

    q_want = desired_api_queue_slots(control, base_slot_sig=chosen_key)
    q_rem = sum(1 for k in q_want if k in q)
    arm_tag = f" · 热备 tab {promoted_arm}" if promoted_arm else ""
    print(f">> api 0ms换弹 -> {new_rng[0]} (余弹 {q_rem}/{len(q_want)}{arm_tag})")
    if control.get("diag"):
        control["diag"].log_state("api_magazine_swap", f"to={new_rng[0]} left={q_rem}/{len(q_want)} armed={promoted_arm} why={reason}")
    return True


async def _capture_template_on_page(page, tab_no, plan, control, keep_popup_open=False):
    """Configure `page` to `plan=(s, e, dur)` + 公用琴房, fire ONE quiet query, extract its
    verified API request template WITHOUT touching `control['last_remaining']` or booking state.
    Returns template dict or None."""
    ae = control.get("api_engine") or {}
    bdate = control.get("booking_date") or datetime.now().date()
    new_s, new_e, dur_text = plan
    captures = []

    async def _on_resp(resp):
        try:
            req = resp.request
            if req.resource_type not in ("xhr", "fetch") or _STATIC_EXT_RE.search(resp.url):
                return
            txt = await resp.text()
            captures.append({
                "url": resp.url,
                "method": req.method,
                "status": resp.status,
                "req_headers": dict(req.headers),
                "post_data": req.post_data,
                "text": txt,
            })
        except Exception:
            pass

    await ensure_popup_closed(page)
    ok = await setup_tab(tab_no, page, plan, parallel=True, target_date=bdate)
    rng = await read_main_range(page)
    type_ok = await check_type(page)
    if not ok or rng != (new_s, new_e) or not type_ok:
        ok = await setup_tab(tab_no, page, plan, parallel=False, target_date=bdate)
        rng = await read_main_range(page)
        type_ok = await check_type(page)
    if rng != (new_s, new_e) or not type_ok:
        return None

    try:
        await page.evaluate(JSON_PARSE_HOOK_JS)
    except Exception:
        pass
    page.on("response", _on_resp)
    try:
        await fast_click_text(page, "自动分配查询", timeout=10000)
        st_page = await wait_state(page, tab_no=tab_no, diag=control.get("diag"), timeout=25)
    finally:
        try:
            page.remove_listener("response", _on_resp)
        except Exception:
            pass

    if st_page != "ok":
        await dismiss_any_modal(page)
        return None

    rem, _ = await read_remaining_with_text(page)
    if not keep_popup_open:
        await fast_close_popup(page)
    if rem is None:
        return None

    best = None
    for cap in reversed(captures):
        if cap["status"] != 200 or not cap["text"]:
            continue
        ef, cipher = _find_encrypted_wrapper_field(cap["text"])
        if ef and cipher:
            plain = None
            try:
                res = await page.evaluate(DISCOVER_DECRYPTOR_JS, [cipher, rem])
                if isinstance(res, dict) and res.get("ok") and res.get("decrypted"):
                    plain = res["decrypted"]
                    dpages = ae.setdefault("decrypt_pages", [])
                    if page not in dpages and len(dpages) < 3:
                        dpages.append(page)
            except Exception:
                pass
            if plain is None:
                plain = await _decrypt_api_response(control, cap["text"])
            if plain:
                try:
                    dp = json.loads(plain)
                    mpaths = _extract_json_paths_matching_int(dp, rem)
                    if mpaths:
                        mpaths.sort(key=_score_json_path, reverse=True)
                        best = (cap, mpaths[0], ef)
                        break
                except Exception:
                    pass
                if ae.get("json_path") and _extract_remaining_from_payload(plain, ae["json_path"]) == rem:
                    best = (cap, ae["json_path"], ef)
                    break
        else:
            try:
                parsed = json.loads(cap["text"])
                mpaths = _extract_json_paths_matching_int(parsed, rem)
                if mpaths:
                    mpaths.sort(key=_score_json_path, reverse=True)
                    best = (cap, mpaths[0], None)
                    break
            except Exception:
                pass

    if best is None:
        return None

    cap, top_path, ef = best
    cookies = await page.context.cookies([cap["url"]])
    cookie_hdr = _cookie_header_for_url(cookies, cap["url"])
    replay_headers = {
        k: v for k, v in (cap["req_headers"] or {}).items()
        if k.lower() not in ("host", "content-length", "connection", "accept-encoding") and not k.startswith(":")
    }
    if cookie_hdr:
        replay_headers["Cookie"] = cookie_hdr
    replay_headers["Accept-Encoding"] = "identity"
    body_bytes = cap["post_data"].encode("utf-8") if isinstance(cap["post_data"], str) else cap["post_data"]

    return {
        "url": cap["url"],
        "method": cap["method"],
        "headers": replay_headers,
        "body": body_bytes,
        "json_path": top_path,
        "enc_field": ef,
        "slot_sig": (bdate, (new_s, new_e)),
        "captured_at": time.monotonic(),
    }


async def fill_api_magazine_task(loader_no, loader_pg, control, busy):
    """Background sliding-window loader: fills all missing slots among the next `API_QUEUE_SIZE` (5)
    5-min slots into `ae['queue']` without interrupting active API polling or booking!
    When finished, parks `loader_pg` cleanly back onto an active slot."""
    ae = control.get("api_engine") or {}
    my_gen = ae.get("queue_gen", 0)
    added_slots = []
    try:
        while True:
            if (control.get("paused") or control.get("hold") or control.get("booking")
                    or not is_api_allowed(control) or ae.get("status") != "active"
                    or ae.get("queue_gen", 0) != my_gen or loader_pg.is_closed()):
                break
            q = prune_expired_api_queue(control)
            want_sigs = desired_api_queue_slots(control)
            missing = [sig for sig in want_sigs if sig not in q]
            if not missing:
                break
            next_sig = missing[0]
            bdate, (ns, ne) = next_sig
            pl = plan_for_start(ns)
            if pl is None:
                break
            tmpl = await _capture_template_on_page(loader_pg, loader_no, pl, control, keep_popup_open=False)
            if ae.get("queue_gen", 0) != my_gen or ae.get("status") != "active":
                break
            if tmpl is None:
                # Avoid tight spin on transient error; try again on next scheduler cycle
                break
            ae.setdefault("queue", {})[next_sig] = tmpl
            added_slots.append(ns)
            await asyncio.sleep(0.12)

        # Park loader tab cleanly onto next slot (+5m) or current active slot so tabs stay neatly aligned
        if (not loader_pg.is_closed() and ae.get("queue_gen", 0) == my_gen
                and not control.get("booking") and not control.get("hold")):
            cur_sig = ae.get("slot_sig")
            cur_s = cur_sig[1][0] if (cur_sig and len(cur_sig) >= 2 and cur_sig[1]) else _current_base_start(control)
            park_s = add_minutes(cur_s, SHIFT_MINUTES) if (loader_no in control.get("group_b", ()) and plan_for_start(add_minutes(cur_s, SHIFT_MINUTES))) else cur_s
            park_pl = plan_for_start(park_s) or plan_for_start(cur_s)
            if park_pl is not None:
                try:
                    await ensure_popup_closed(loader_pg)
                    await setup_tab(loader_no, loader_pg, park_pl, parallel=True, target_date=control.get("booking_date"))
                    rng = await read_main_range(loader_pg)
                    if rng:
                        control["slots"][loader_no] = rng
                except Exception:
                    pass

        if added_slots and ae.get("queue_gen", 0) == my_gen:
            q_want = desired_api_queue_slots(control)
            q_cur = prune_expired_api_queue(control)
            ready = [s[1][0] for s in q_want if s in q_cur]
            if len(added_slots) == 1:
                print(f">> api 补弹 +{added_slots[0]} (弹夹 {len(ready)}/{len(q_want)}: {' · '.join(ready)})")
            else:
                print(f">> api 弹夹已装 ({len(ready)}/{len(q_want)}): {' · '.join(ready)}")
            if control.get("diag"):
                control["diag"].log_state("api_magazine_loaded", f"added={added_slots} ready={ready}")
    except asyncio.CancelledError:
        try:
            if not loader_pg.is_closed():
                await fast_close_popup(loader_pg)
                await close_picker(loader_pg)
        except Exception:
            pass
        raise
    except Exception:
        try:
            if not loader_pg.is_closed():
                await dismiss_any_modal(loader_pg)
        except Exception:
            pass
    finally:
        ae["queue_busy"] = False
        ae["queue_loader_tab"] = None
        ae["queue_task"] = None
        if loader_no in busy:
            busy[loader_no] = False


async def prearm_next_slot_tab(tab_no, page, control, busy):
    """Pre-warm an idle tab already sitting on the NEXT 5-min slot (~25s before current slot expires)
    by clicking 自动分配查询 once and leaving its 「开始自动分配」 popup OPEN (`next_armed_tab`).
    Also stores the captured template into `ae['queue']` if missing!
    NEVER pollutes `control['last_remaining']` or triggers premature booking."""
    ae = control.get("api_engine") or {}
    try:
        slot = (control.get("slots") or {}).get(tab_no)
        if not slot or page.is_closed():
            return
        pl = plan_for_start(slot[0])
        if pl is None:
            return
        tmpl = await _capture_template_on_page(page, tab_no, pl, control, keep_popup_open=True)
        if tmpl is not None:
            key = tmpl["slot_sig"]
            if key not in ae.setdefault("queue", {}):
                ae["queue"][key] = tmpl
        if not page.is_closed() and await is_visible(page, "开始自动分配"):
            control["next_armed_tab"] = tab_no
    except Exception:
        try:
            if not page.is_closed():
                await fast_close_popup(page)
        except Exception:
            pass
    finally:
        ae["prearm_busy"] = False
        if tab_no in busy:
            busy[tab_no] = False


async def _autoscale_tabs_task(target_n, reason, control):
    control["scaling_tabs"] = True
    try:
        print(f">> tabs: {len(control.get('chosen') or ())} -> {target_n}")
        await adjust_live_tabs(target_n, control)
    finally:
        control["scaling_tabs"] = False


def desired_peak_tabs(control):
    """Target tab count dedicated to Peak mode (independent of non-Peak tab count)."""
    if control.get("peak_tabs_mode", "auto") == "manual":
        val = int(control.get("peak_tabs") or AUTO_TABS_BROWSER)
        return max(1, min(30, val))
    return AUTO_TABS_BROWSER


def desired_normal_tabs(control):
    """Target tab count for non-Peak mode (independent of Peak tab count)."""
    if control.get("tabs_mode", "auto") == "manual":
        val = int(control.get("normal_tabs") or AUTO_TABS_API)
        return max(1, min(30, val))
    return AUTO_TABS_BROWSER if control.get("api_mode", "auto") == "off" else AUTO_TABS_API


def maybe_autoscale_tabs(control, now_m):
    """Manage live tab count seamlessly across independent Peak vs non-Peak tab settings:
    - Entering Peak mode: immediately adjusts live tabs to `desired_peak_tabs(control)` (even if normal mode is manual).
    - Exiting Peak mode: immediately restores live tabs to `desired_normal_tabs(control)`.
    - Within non-Peak auto mode: expands to 16 if API is off/down >=15s, shrinks to 3 once API is stably active >=45s.
    - Respects manual Chrome tab closes (`manual_close_hold`) until the next mode switch or tab command."""
    if control.get("scaling_tabs") or control.get("paused") or control.get("hold") or control.get("booking"):
        return
    chosen = control.get("chosen") or []
    cur_n = len(chosen)
    in_peak = bool(control.get("peak"))
    want_profile = "peak" if in_peak else "normal"
    synced_profile = control.get("tabs_synced_profile")

    # Mode transition (Normal <-> Peak): always sync stagger groups & dedicated tab count!
    if synced_profile != want_profile:
        control["tabs_synced_profile"] = want_profile
        control["manual_close_hold"] = False
        sync_stagger_groups(control)
        target_n = desired_peak_tabs(control) if in_peak else desired_normal_tabs(control)
        if cur_n != target_n and control.get("spawn"):
            why = "进入高峰模式切换峰页数" if in_peak else "退出高峰模式恢复普通页数"
            control["spawn"](_autoscale_tabs_task(target_n, why, control))
        return

    if control.get("manual_close_hold"):
        return

    # Already synced in Peak mode: keep exact peak tab count (never shrink for API!)
    if in_peak:
        target_p = desired_peak_tabs(control)
        if cur_n != target_p and control.get("spawn"):
            control["spawn"](_autoscale_tabs_task(target_p, "高峰模式对齐峰页数", control))
        return

    # Already synced in Normal mode: only auto-scale when normal mode is `auto`
    if control.get("tabs_mode", "auto") != "auto":
        return
    ae = control.get("api_engine") or {}
    api_mode = control.get("api_mode", "auto")
    st = ae.get("status", "idle")

    need_browser_scale = (
        api_mode == "off"
        or (st == "cooldown" and ae.get("down_since", 0.0) > 0 and (now_m - ae["down_since"]) >= API_AUTOSCALE_UP_DELAY)
    )
    if need_browser_scale and cur_n < AUTO_TABS_BROWSER:
        why = "已关闭API，切为纯浏览器高速模式" if api_mode == "off" else "API持续不可用，自动扩容纯浏览器兜底"
        if control.get("spawn"):
            control["spawn"](_autoscale_tabs_task(AUTO_TABS_BROWSER, why, control))
        return

    # Dynamic API tab sizing: scale UP to 4 when a tab is busy cancelling/pre-calibrating/recovering
    # so API armed_tab + next_armed_tab + loader NEVER starve; scale DOWN to 2-3 when steady!
    if api_mode != "off" and st == "active":
        ps = _precal_state(control)
        base_api_n = AUTO_TABS_API if (api_queue_target_size(control) > 0 or control.get("precal_mode", "auto") != "off") else 2
        healthy_n = sum(
            1 for n_i, _ in chosen
            if n_i not in control.get("dead", ()) and n_i not in control.get("locked", ())
            and n_i not in control.get("needs_reset", ())
        )
        need_spare_tab = (
            (ps.get("running") or control.get("resolving_room") or len(control.get("needs_reset") or ()) >= 1)
            and healthy_n < 2
            and cur_n < 4
        )
        if need_spare_tab:
            if control.get("spawn"):
                control["spawn"](_autoscale_tabs_task(min(4, cur_n + 1), "API并发任务繁忙，动态增补1个备用页", control))
            return
        if (ae.get("active_since", 0.0) > 0
                and (now_m - ae["active_since"]) >= API_AUTOSCALE_DOWN_DELAY
                and not ps.get("running") and not control.get("resolving_room")
                and not control.get("needs_reset")
                and cur_n > base_api_n):
            if control.get("spawn"):
                control["spawn"](_autoscale_tabs_task(base_api_n, "API持续稳定运行，动态缩减多余标签页", control))


async def try_capture_and_verify_api(control, page, tab_no, captures, expected_rem, slot_sig):
    """Inspect captured XHR/Fetch responses from a real browser check, identify the query API &
    remaining field, log sanitized diagnostics, and verify replayability via independent HTTP pool."""
    diag = control.get("diag")
    ae = control.get("api_engine")
    if not captures or ae is None:
        return

    best = None          # (cap, top_path, enc_field, dec_label, dec_plain)
    best_score = -999
    enc_candidates = []
    for cap in captures:
        if cap["status"] != 200 or not cap["text"]:
            continue
        matched_paths = []
        try:
            parsed = json.loads(cap["text"])
            matched_paths = _extract_json_paths_matching_int(parsed, expected_rem)
        except Exception:
            parsed = None

        if matched_paths:
            matched_paths.sort(key=_score_json_path, reverse=True)
            top_path = matched_paths[0]
            sc = _score_json_path(top_path) + (5 if cap["method"].upper() == "POST" else 0)
            if sc > best_score:
                best_score = sc
                best = (cap, top_path, None, None, None)
        elif re.search(rf"(?<!\d){expected_rem}\s*个\s*{REMAINING_LABEL}", cap["text"]):
            sc = 15
            if sc > best_score:
                best_score = sc
                best = (cap, None, None, None, None)
        else:
            ef, cipher = _find_encrypted_wrapper_field(cap["text"])
            if ef and cipher:
                enc_candidates.append((cap, ef, cipher))

    # If no plaintext match found, automatically discover the page's built-in decryptor for encrypted responses!
    decrypt_diag = None
    if best is None and enc_candidates:
        for cap, ef, cipher in enc_candidates[-2:]:
            try:
                res = await page.evaluate(DISCOVER_DECRYPTOR_JS, [cipher, expected_rem])
            except Exception as e:
                res = {"ok": False, "err": str(e)[:120]}
            decrypt_diag = res
            if isinstance(res, dict) and res.get("ok") and res.get("decrypted"):
                dec_text = res["decrypted"]
                top_path = None
                try:
                    dp = json.loads(dec_text)
                    if _is_cryptojs_junk_obj(dp):
                        continue
                    mpaths = _extract_json_paths_matching_int(dp, expected_rem)
                    if mpaths:
                        mpaths.sort(key=_score_json_path, reverse=True)
                        top_path = mpaths[0]
                except Exception:
                    pass
                if top_path is None and not re.search(rf"(?<!\d){expected_rem}\s*个\s*{REMAINING_LABEL}", dec_text):
                    continue
                best = (cap, top_path, ef, res.get("label"), dec_text)
                break

    # Grab any intercepted JSON.parse plaintext from the page for diagnostic visibility
    parsed_hints = []
    if diag and diag.probe_count < 4:
        try:
            raw_parsed = await page.evaluate("() => (window.__pm_last_parsed || []).slice(-4)")
            for s in raw_parsed or []:
                if str(expected_rem) in s:
                    parsed_hints.append(_sanitize_body_for_log(s)[:400])
        except Exception:
            pass

    if diag and diag.probe_count < 4:
        if best is not None:
            cap, top_path, ef, dec_lbl, dec_plain = best
            proto = await _detect_page_protocol(page, urllib.parse.urlsplit(cap["url"]).path)
            extra = {
                "click_to_req_ms": round(cap.get("click_to_req_ms", -1), 1),
                "req_to_resp_ms": round(cap.get("req_to_resp_ms", -1), 1),
                "resp_to_dom_ms": round(cap.get("resp_to_dom_ms", -1), 1),
                "enc_field": ef,
                "decryptor": dec_lbl,
                "decrypted_schema": _sanitize_body_for_log(dec_plain)[:450] if dec_plain else None,
            }
            diag.log_net_probe(
                "QUERY_MATCH", cap["url"], cap["method"], cap["status"], cap["rtt_ms"], proto,
                cap["req_headers"], cap["post_data"], cap["text"], matched_path=top_path, rem=expected_rem,
                extra=extra,
            )
        else:
            for cap in captures[-2:]:
                proto = await _detect_page_protocol(page, urllib.parse.urlsplit(cap["url"]).path)
                extra = {
                    "click_to_req_ms": round(cap.get("click_to_req_ms", -1), 1),
                    "req_to_resp_ms": round(cap.get("req_to_resp_ms", -1), 1),
                    "resp_to_dom_ms": round(cap.get("resp_to_dom_ms", -1), 1),
                    "decrypt_probe": decrypt_diag,
                    "parsed_hints": parsed_hints[:2] if parsed_hints else None,
                }
                diag.log_net_probe(
                    "QUERY_RAW", cap["url"], cap["method"], cap["status"], cap["rtt_ms"], proto,
                    cap["req_headers"], cap["post_data"], cap["text"], matched_path=None, rem=expected_rem,
                    extra=extra,
                )

    if best is None:
        # Even if decryptor wasn't found yet, still run ONE direct-HTTP RTT probe on the first encrypted
        # candidate so the diagnostic log reveals the pure server HTTP latency without frontend delay!
        if enc_candidates and diag and not ae.get("raw_rtt_probed"):
            ae["raw_rtt_probed"] = True
            cap, ef, orig_cipher = enc_candidates[-1]
            try:
                cookies = await page.context.cookies([cap["url"]])
                cookie_hdr = _cookie_header_for_url(cookies, cap["url"])
                rh = {k: v for k, v in (cap["req_headers"] or {}).items()
                      if k.lower() not in ("host", "content-length", "connection", "accept-encoding") and not k.startswith(":")}
                if cookie_hdr:
                    rh["Cookie"] = cookie_hdr
                rh["Accept-Encoding"] = "identity"
                bb = cap["post_data"].encode("utf-8") if isinstance(cap["post_data"], str) else cap["post_data"]
                t_p0 = time.monotonic()
                st, _, txt = await control["http_pool"].request(cap["method"], cap["url"], rh, bb)
                p_rtt = (time.monotonic() - t_p0) * 1000.0
                _, new_cipher = _find_encrypted_wrapper_field(txt)
                diag.log_net_probe(
                    "DIRECT_RAW_RTT", cap["url"], cap["method"], st, p_rtt, "direct-http",
                    rh, cap["post_data"], txt,
                    extra={"cipher_identical_to_browser": (new_cipher == orig_cipher and bool(new_cipher))},
                )
            except Exception as e:
                diag.log_event("RAW_RTT_ERR", str(e)[:140])
        if ae.get("capture_attempts", 0) >= 2:
            schedule_api_recovery(control, "暂未捕获到响应解密器", immediate=False)
        return

    cap, top_path, ef, dec_lbl, dec_plain = best
    ae["sniff_path_sub"] = urllib.parse.urlsplit(cap["url"]).path
    ae["sniff_json_path"] = top_path
    ae["sniff_enc_field"] = ef
    if ef:
        ae["enc_field"] = ef
        ae["decrypt_page"] = page
        dpages = ae.setdefault("decrypt_pages", [])
        if page not in dpages:
            dpages.insert(0, page)
        if dec_plain:
            _, orig_c = _find_encrypted_wrapper_field(cap["text"])
            if orig_c:
                ae.setdefault("cipher_cache", {})[orig_c] = dec_plain

    if not is_api_allowed(control):
        return
    if ae.get("status") in ("active", "cooldown") or ae.get("probing"):
        return

    ae["probing"] = True
    ae["status"] = "probing"
    try:
        cookies = await page.context.cookies([cap["url"]])
        cookie_hdr = _cookie_header_for_url(cookies, cap["url"])
        replay_headers = {}
        for k, v in (cap["req_headers"] or {}).items():
            kl = k.lower()
            if kl in ("host", "content-length", "connection", "accept-encoding") or kl.startswith(":"):
                continue
            replay_headers[k] = v
        if cookie_hdr:
            replay_headers["Cookie"] = cookie_hdr
        replay_headers["Accept-Encoding"] = "identity"
        body_bytes = cap["post_data"].encode("utf-8") if isinstance(cap["post_data"], str) else cap["post_data"]

        # Pre-seed decryptor info so _decrypt_api_response can verify immediately
        ae["enc_field"] = ef
        ae["decrypt_page"] = page
        ae["cipher_cache"] = {}
        if ef and dec_plain:
            _, orig_c = _find_encrypted_wrapper_field(cap["text"])
            if orig_c:
                ae["cipher_cache"][orig_c] = dec_plain

        http_pool = control["http_pool"]
        t_v0 = time.monotonic()
        st, ctype, text = await http_pool.request(cap["method"], cap["url"], replay_headers, body_bytes)
        v_rtt = time.monotonic() - t_v0
        plain_text = await _decrypt_api_response(control, text) if (st == 200 and ef) else text
        val = _extract_remaining_from_payload(plain_text, top_path) if (st == 200 and plain_text) else None

        if diag:
            _, new_c = _find_encrypted_wrapper_field(text) if ef else (None, None)
            _, orig_c = _find_encrypted_wrapper_field(cap["text"]) if ef else (None, None)
            diag.log_net_probe(
                "API_REPLAY_VERIFY", cap["url"], cap["method"], st, v_rtt * 1000,
                "direct-http", replay_headers, cap["post_data"], text,
                matched_path=top_path, rem=val,
                extra={
                    "enc_field": ef,
                    "decryptor": dec_lbl,
                    "cipher_deterministic": (bool(new_c) and new_c == orig_c) if ef else None,
                    "decrypted_schema": _sanitize_body_for_log(plain_text)[:450] if (ef and plain_text) else None,
                },
            )

        if st == 200 and val is not None and val >= 0:
            ae.update({
                "status": "active",
                "url": cap["url"],
                "method": cap["method"],
                "headers": replay_headers,
                "body": body_bytes,
                "json_path": top_path,
                "enc_field": ef,
                "decrypt_page": page,
                "decrypt_pages": [page] if ef else [],
                "slot_sig": slot_sig,
                "slot_gen": ae.get("slot_gen", 0) + 1,
                "source_tab": tab_no,
                "fail_streak": 0,
                "stale_strikes": 0,
                "retry_at": 0.0,
                "retry_backoff": API_RETRY_MIN_DELAY,
                "active_since": time.monotonic(),
                "last_ok_at": time.monotonic(),
                "down_since": 0.0,
                "relay_busy": False,
                "stall_announced": False,
                "reason": "",
            })
            s_lbl = slot_sig[1][0] if (slot_sig and slot_sig[1]) else "?"
            print(f">> api on · {s_lbl} (RTT {v_rtt:.2f}s) · tab standby")
        else:
            reason = f"探测返回 HTTP {st}, val={val}"
            schedule_api_recovery(control, reason, immediate=False)
    except Exception as e:
        if diag:
            diag.log_event("API_VERIFY_ERR", str(e)[:200])
        schedule_api_recovery(control, f"探测异常: {str(e)[:60]}", immediate=False)
    finally:
        ae["probing"] = False


async def fast_click_text(page, text_exact, timeout=5000):
    """Strategy 3: Direct JS click on visible element matching `text_exact` (skips Playwright
    actionability/mouse-move overhead), with automatic Playwright locator fallback."""
    try:
        clicked = await page.evaluate("""(targetText) => {
            const els = document.querySelectorAll('button, p, div, span, a');
            for (let i = els.length - 1; i >= 0; i--) {
                const e = els[i];
                if (e.children.length > 0) continue;
                if ((e.textContent || '').trim() !== targetText) continue;
                const r = e.getBoundingClientRect();
                if (r.width > 0 && r.height > 0) {
                    e.click();
                    return true;
                }
            }
            return false;
        }""", text_exact)
        if clicked:
            return True
    except Exception:
        pass
    await page.locator(f"text={text_exact}").last.click(timeout=timeout)
    return True


async def fast_close_popup(page):
    """Dismiss remaining-rooms popup without blocking on CSS fade-out animation."""
    try:
        await fast_click_text(page, "关闭", timeout=2000)
    except Exception:
        try:
            await page.locator(CLOSE_BUTTON).last.click(timeout=1500)
        except Exception:
            pass


async def ensure_popup_closed(page):
    """Quick 1ms JS check before starting a new query on a tab; dismisses any lingering popup."""
    try:
        still_open = await page.evaluate("""(lbl) => {
            const els = document.querySelectorAll('body *');
            for (let i = els.length - 1; i >= 0; i--) {
                const e = els[i];
                if (e.children.length === 0 && (e.textContent || '').includes(lbl)) {
                    const r = e.getBoundingClientRect();
                    if (r.width > 0 && r.height > 0) return true;
                }
            }
            return false;
        }""", REMAINING_LABEL)
        if still_open:
            await fast_close_popup(page)
            await asyncio.sleep(0.06)
    except Exception:
        pass


async def dismiss_any_modal(page):
    """Safely dismiss any stray site popup / Mint-UI message box (关闭 / 确定 / 取消) on a tab."""
    await fast_close_popup(page)
    for sel in (".mint-msgbox-confirm", ".mint-msgbox-cancel", 'button:text-is("确定")', 'button:text-is("取消")'):
        try:
            loc = page.locator(f"{sel} >> visible=true")
            if await loc.count() > 0:
                await loc.first.click(timeout=1000)
                await asyncio.sleep(0.05)
        except Exception:
            pass


async def check_once_direct_api(control, chosen, busy, stop):
    """Strategy 1: Fire one independent keep-alive HTTP query directly against the captured API.
    If remaining == target, immediately hands off to an idle standby browser tab to execute booking."""
    ae = control["api_engine"]
    if not is_api_allowed(control) or ae.get("status") != "active":
        return
    req_slot_sig = ae.get("slot_sig")
    req_slot_gen = ae.get("slot_gen", 0)
    req_method, req_url, req_headers, req_body = ae["method"], ae["url"], ae["headers"], ae["body"]
    req_enc_field, req_json_path = ae.get("enc_field"), ae.get("json_path")
    t0 = time.monotonic()
    try:
        st, ctype, text = await control["http_pool"].request(
            req_method, req_url, req_headers, req_body
        )
        t_ret = time.monotonic()
        rtt = t_ret - t0
        # Silently drop stale in-flight responses belonging to a PREVIOUS slot after 0ms magazine swap!
        if ae.get("status") != "active" or ae.get("slot_gen", 0) != req_slot_gen or ae.get("slot_sig") != req_slot_sig:
            return
        if st != 200:
            raise RuntimeError(f"HTTP {st}")
        plain_text = await _decrypt_api_response(control, text) if req_enc_field else text
        if not plain_text:
            if ae.get("status") != "active":
                return  # Already switched to 0s hot-reacquire; don't spam error
            raise RuntimeError("响应体解密失败")
        if EXPIRED_TEXT in plain_text:
            if not promote_queued_api(control, reason="接口返回时段已过期", force_next=True):
                invalidate_api_template(control, "接口返回时段已过期")
            return
        ok_be, be_err, _ = inspect_backend_json(plain_text, control.get("diag"), src="API")
        note_total_rooms(control, plain_text)
        remaining = _extract_remaining_from_payload(plain_text, req_json_path)
        if remaining is None:
            raise RuntimeError(f"无剩余数({be_err or 'parse'})")

        ae["fail_streak"] = 0
        ae["stale_strikes"] = 0
        ae["retry_backoff"] = API_RETRY_MIN_DELAY
        ae["last_ok_at"] = t_ret
        ae["down_since"] = 0.0
        if ae.get("stall_announced"):
            ae["stall_announced"] = False
            print(">> api on · tab off")
        note_query_return(control, rtt, t_ret)
        note_check_time(control, rtt)
        api_slot_cur = (req_slot_sig or (None, None))[1]
        api_slot_lbl = api_slot_cur[0] if api_slot_cur else "??:??"
        prev_rem = control.get("last_remaining")
        record_reading(control, remaining)
        auto_peak_check(control, remaining)
        want_slot_now = earliest_active_slot(control)
        if api_slot_cur and want_slot_now and to_min(want_slot_now[0]) < to_min(api_slot_cur[0]):
            invalidate_api_template(control, f"API时段({api_slot_cur[0]})超前于({want_slot_now[0]})")
            return
        diag = control.get("diag")
        if diag:
            diag.log_check("API", t0, t_ret, rtt, rtt, remaining, control["checking"], "ok", slot=api_slot_lbl)

        acc1_should_fire = dispatch_extra_salvo_triggers(control, remaining, prev_rem)
        if (acc1_should_fire and not control["booking"]
                and not control["paused"] and not control["hold"]):
            sr = _salvo_round(control)
            sr["fired_ids"].add(1)
            sr["pending_ids"].add(1)
            pick = None
            api_slot = (ae.get("slot_sig") or (None, None))[1]
            def _slot_ok(tab_i):
                return api_slot is None or control["slots"].get(tab_i) == api_slot

            prefer_nos = [control.get("armed_tab"), ae.get("source_tab")]
            for pno in prefer_nos:
                if pno is None:
                    continue
                for n, pg in list(chosen):
                    if (n == pno and _slot_ok(n) and not busy.get(n) and n not in control["dead"]
                            and n not in control["locked"] and n not in control["manual"]):
                        pick = (n, pg)
                        break
                if pick is not None:
                    break
            if pick is None:
                for n, pg in list(chosen):
                    if (_slot_ok(n) and not busy.get(n) and n not in control["dead"]
                            and n not in control["locked"] and n not in control["manual"]):
                        pick = (n, pg)
                        break
            # Single-tab / all-shifting fallback: if a tab is mid-shift but old slot hasn't expired yet, interrupt shift to book!
            if pick is None:
                for n, pg in list(chosen):
                    st_task = control.get("shift_tasks", {}).get(n)
                    if st_task and not st_task.done() and not is_due(control, n, 1):
                        st_task.cancel()
                        try:
                            await st_task
                        except BaseException:
                            pass
                        await close_picker(pg)
                        pick = (n, pg)
                        break
            if pick is not None:
                tab_no, pg = pick
                busy[tab_no] = True
                control["booking"] = True
                control["booking_active"] = True
                print(f"{time.strftime('%H:%M:%S')}  [{api_slot_lbl}] [API] hit {remaining} -> tab {tab_no} book")
                try:
                    await execute_fast_booking_on_tab(tab_no, pg, control, remaining)
                finally:
                    control["booking_active"] = False
                    if tab_no in busy:
                        busy[tab_no] = False
                    sr_f = _salvo_round(control)
                    if 1 in sr_f["pending_ids"]:
                        sr_f["pending_ids"].discard(1)
                        if len(sr_f["fired_ids"]) > 1 and not sr_f["pending_ids"] and not sr_f.get("resolved"):
                            await _finalize_salvo(control)
                return

        print(f"{time.strftime('%H:%M:%S')}  [{api_slot_lbl}] {'[API]':<7s}  remaining = {str(remaining):>3s}  (RTT {rtt:.2f}s)")
    except asyncio.CancelledError:
        raise
    except Exception as e:
        if stop.is_set() or control.get("browser_closed") or ae.get("status") != "active":
            return  # Already shutting down or recovering; ignore trailing in-flight errors
        ae["fail_streak"] = ae.get("fail_streak", 0) + 1
        diag = control.get("diag")
        if diag:
            diag.log_event("API_ERR", f"streak={ae['fail_streak']} err={str(e)[:120]}")
        if ae["fail_streak"] == 1 and chosen and ae.get("url"):
            try:
                cookies = await chosen[0][1].context.cookies([ae["url"]])
                ch = _cookie_header_for_url(cookies, ae["url"])
                if ch and ae.get("headers"):
                    ae["headers"]["Cookie"] = ch
            except Exception:
                pass
        if ae["fail_streak"] >= 3:
            schedule_api_recovery(control, f"连续3次失败: {str(e)[:60]}", immediate=False)


async def execute_fast_booking_on_tab(tab_no, page, control, api_remaining):
    """Triggered by Direct API hit: if the tab is pre-armed (popup already open), clicks
    「开始自动分配」 IMMEDIATELY in <5ms with ZERO extra 2-3s query delay!"""
    try:
        if is_due(control, tab_no, 1):
            control["booking"] = False
            if control.get("armed_tab") == tab_no:
                control["armed_tab"] = None
            await fast_close_popup(page)
            await do_shift(tab_no, page, control, "system time reached the start time")
            return

        t_bk0 = time.monotonic()
        diag = control.get("diag")
        ae = control.get("api_engine") or {}
        query_body_ref = ae.get("body")
        query_body_str = query_body_ref.decode("utf-8", errors="ignore") if isinstance(query_body_ref, (bytes, bytearray)) else (query_body_ref or "")
        book_caps = []
        book_resp_fut = asyncio.get_running_loop().create_future()
        clicking_book = False
        t_click_book = 0.0

        async def _on_book_resp(resp):
            try:
                req = resp.request
                if req.resource_type not in ("xhr", "fetch") or _STATIC_EXT_RE.search(resp.url):
                    return
                txt = await resp.text()
                pd = req.post_data or ""
                is_real_book = clicking_book and (not query_body_str or pd != query_body_str)
                rec = (resp.url, req.method, resp.status, dict(req.headers), pd, txt, is_real_book, time.monotonic())
                book_caps.append(rec)
                if is_real_book and not book_resp_fut.done():
                    book_resp_fut.set_result(rec)
            except Exception:
                pass

        page.on("response", _on_book_resp)
        rem = api_remaining
        pre_armed = False
        book_plain = ""
        book_http_st = None
        book_rtt_ms = -1.0
        try:
            pre_armed = await is_visible(page, "开始自动分配")
            if pre_armed:
                control["armed_tab"] = None
                wanted_room, floor = control["room"], control["floor"]
                digits = len(wanted_room) if wanted_room else ROOM_DIGITS
                before = set(room_candidates(await page_text(page), digits)) if (wanted_room or floor) else set()
                clicking_book = True
                t_click_book = time.monotonic()
                await fast_click_text(page, "开始自动分配", timeout=5000)
                control["booked"] = True
                print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: booked (0ms)")
            else:
                await ensure_popup_closed(page)
                await fast_click_text(page, "自动分配查询", timeout=8000)
                state = await wait_state(page, tab_no=tab_no, diag=diag)
                if state == "expired":
                    control["booking"] = False
                    await do_shift(tab_no, page, control, "website says the start time expired")
                    return
                if state != "ok":
                    control["booking"] = False
                    await dismiss_any_modal(page)
                    return
                rem, body_text = await read_remaining_with_text(page)
                plan_a1 = next((p["trigger"] for p in compute_salvo_plan(control) if p["acc_id"] == 1), active_target(control))
                target = plan_a1
                if rem is not None:
                    record_reading(control, rem)
                if rem is not None and not should_book(control, rem, target, prev_rem=api_remaining + 1):
                    print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: rem={rem} != {target}, skip")
                    if diag:
                        diag.log_book_flow({
                            "trigger": "API", "tab": tab_no, "api_rem": api_remaining, "page_rem": rem,
                            "target": target, "pre_armed": False, "outcome": "skipped_rem_changed",
                            "elapsed_ms": round((time.monotonic() - t_bk0) * 1000, 1),
                        })
                    if ae and ae.get("status") == "active" and rem != api_remaining:
                        ae["stale_strikes"] = ae.get("stale_strikes", 0) + 1
                        if ae["stale_strikes"] >= 2:
                            if diag:
                                diag.log_event("API_STALE_REACQUIRE", {"api_rem": api_remaining, "page_rem": rem})
                            schedule_api_recovery(control, f"API读数({api_remaining})与页面({rem})不一致，重抓模板", immediate=True)
                    await fast_close_popup(page)
                    control["booking"] = False
                    _salvo_round(control)["pending_ids"].discard(1)
                    _salvo_round(control)["fired_ids"].discard(1)
                    return
                wanted_room, floor = control["room"], control["floor"]
                digits = len(wanted_room) if wanted_room else ROOM_DIGITS
                before = set(room_candidates(body_text, digits)) if (wanted_room or floor) else set()
                clicking_book = True
                t_click_book = time.monotonic()
                await fast_click_text(page, "开始自动分配", timeout=5000)
                control["booked"] = True

            # Wait briefly for the real booking XHR response & decrypt it so we immediately know success/failure!
            try:
                rec = await asyncio.wait_for(book_resp_fut, timeout=4.5)
                u, m, st, hdrs, pd, txt, _, t_br = rec
                book_http_st = st
                book_rtt_ms = (t_br - t_click_book) * 1000.0
                book_plain = await _decrypt_api_response(control, txt) if ae.get("enc_field") else txt
                if diag:
                    diag.log_net_probe(
                        "BOOK_XHR", u, m, st, book_rtt_ms, diag.protocol, hdrs, pd, txt,
                        rem=rem,
                        extra={"pre_armed": pre_armed, "decrypted_resp": _sanitize_body_for_log(book_plain)[:450] if book_plain else None},
                    )
                if book_plain:
                    ok_be, be_err, _ = inspect_backend_json(book_plain, diag, src=f"BOOK_T{tab_no}")
                    if not ok_be and be_err and "处理中" not in be_err:
                        # Backend explicitly rejected booking (e.g. "已约满"/"已有预约"/"失败") -> don't wait 45s!
                        print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: book fail ({be_err[:50]})")
                        if diag:
                            diag.log_book_flow({
                                "trigger": "API", "tab": tab_no, "rem": rem, "target": active_target(control),
                                "pre_armed": pre_armed, "book_rtt_ms": round(book_rtt_ms, 1),
                                "outcome": "backend_rejected", "err": be_err[:120],
                            })
                        control["booked"] = False
                        control["booking"] = False
                        await dismiss_any_modal(page)
                        return
            except asyncio.TimeoutError:
                pass
        finally:
            try:
                page.remove_listener("response", _on_book_resp)
            except Exception:
                pass

        if diag:
            diag.log_book_flow({
                "trigger": "API", "tab": tab_no, "rem": rem, "target": active_target(control),
                "pre_armed": pre_armed, "http": book_http_st,
                "book_rtt_ms": round(book_rtt_ms, 1),
                "total_handoff_ms": round((time.monotonic() - t_bk0) * 1000, 1),
                "outcome": "clicked_waiting_room",
            })
        # Click already submitted -> resume live remaining-count monitoring IMMEDIATELY while waiting for room!
        control["booking_active"] = False
        try:
            await after_booking(tab_no, page, control, rem if rem is not None else api_remaining, before)
        except Exception as e:
            control["needs_reset"].add(tab_no)
            control["locked"].add(tab_no)
            control["paused"] = True
            print(f"\n!!! Tab {tab_no}: booked, but something went wrong afterwards ({str(e)[:100]}).")
            print("    PAUSED - please check the page in Chrome by hand, then type r.\n")
            alert("⚠️ 预约后出错 Problem after booking", f"Tab {tab_no}: please check Chrome.", "critical")
    except Exception as e:
        control["booking"] = False
        print(f"tab {tab_no}: API触发下单异常 ({str(e)[:110]})")
        await fast_close_popup(page)


async def rebuild_multi_context_pools(target_pools, control):
    """Strategy 2: Split tabs across `target_pools` independent BrowserContexts (each with its own
    6-connection HTTP pool & renderer process) by cloning storage_state — ZERO re-login needed!"""
    target_pools = max(1, min(8, int(target_pools)))
    pw = control.get("pw")
    primary_ctx = control.get("ctx")
    chosen = control.get("chosen")
    busy = control.get("busy")
    if pw is None or primary_ctx is None or chosen is None:
        print("Browser is not ready yet.")
        return

    async with control["tab_lock"]:
        cur_pools = control.get("pools", 1)
        if target_pools == cur_pools and (target_pools == 1 or control.get("extra_contexts")):
            print(f"Already running {cur_pools} connection pool(s).")
            return

        total_tabs = max(1, len(chosen))
        url = control["url"]
        stagger = control.get("stagger", True)
        need_config = control.get("auto_setup", True)
        base = _current_base_start(control) if need_config else None

        print(f">> 正在重组为 {target_pools} 个独立连接池（共 {total_tabs} 个标签页，自动克隆登录态无需重登）...")
        control["paused"] = True
        cancel_active_time_tasks(control)
        await asyncio.sleep(0.25)

        storage = await primary_ctx.storage_state()

        for ec in list(control.get("extra_contexts") or []):
            try:
                await ec.close()
            except Exception:
                pass
        control["extra_contexts"] = []
        if control.get("pool_browser"):
            try:
                await control["pool_browser"].close()
            except Exception:
                pass
            control["pool_browser"] = None

        keep_first = chosen[0][1] if chosen else await primary_ctx.new_page()
        old_pages = [pg for _, pg in chosen[1:]]
        closing_set = control.setdefault("closing_pages", set())
        for pg in old_pages:
            closing_set.add(id(pg))
        await asyncio.gather(*(pg.close() for pg in old_pages), return_exceptions=True)

        contexts = [primary_ctx]
        if target_pools > 1:
            b_opts = dict(headless=False, args=CHROME_ARGS, ignore_default_args=["--enable-automation"])
            pool_browser = None
            for channel in ("chrome", None):
                try:
                    opts = dict(b_opts)
                    if channel:
                        opts["channel"] = channel
                    pool_browser = await pw.chromium.launch(**opts)
                    break
                except Exception:
                    pass
            if pool_browser is None:
                print("!! 无法启动分池浏览器窗口，保持单连接池运行。")
                control["pools"] = 1
                control["paused"] = False
                return
            control["pool_browser"] = pool_browser
            for _ in range(target_pools - 1):
                c_new = await pool_browser.new_context(storage_state=storage, no_viewport=True)
                control["extra_contexts"].append(c_new)
                contexts.append(c_new)

        chosen.clear()
        busy.clear()
        control["slots"].clear()
        control["dead"].clear()
        control["locked"].clear()
        control["needs_reset"].clear()
        control["group_b"].clear()
        control["shift_by"].clear()

        eff_conc = apply_concurrency(control)
        sem = asyncio.Semaphore(eff_conc) if eff_conc > 0 else None

        async def open_in_pool(tab_no, target_ctx, reuse_pg=None):
            async def _go():
                pg = reuse_pg or await target_ctx.new_page()
                if reuse_pg is None:
                    await pg.goto(url, wait_until="domcontentloaded", timeout=25000)
                return (tab_no, pg)
            if sem is not None:
                async with sem:
                    return await _go()
            return await _go()

        jobs = []
        for idx in range(total_tabs):
            tab_no = idx + 1
            c_idx = idx % len(contexts)
            jobs.append(open_in_pool(tab_no, contexts[c_idx], reuse_pg=(keep_first if idx == 0 else None)))

        results = await asyncio.gather(*jobs, return_exceptions=True)
        for item in results:
            if isinstance(item, tuple):
                tab_no, pg = item
                chosen.append((tab_no, pg))
                busy[tab_no] = False
        chosen.sort(key=lambda x: x[0])

        control["stagger"] = bool(stagger)
        sync_stagger_groups(control)
        control["pools"] = len(contexts)
        remember(control, pools=len(contexts))

        if need_config and base:
            plans = {
                n: plan_for_start(add_minutes(base, SHIFT_MINUTES if n in control["group_b"] else 0))
                for n, _ in chosen
            }
            await setup_tabs_batch(chosen, plans, control, parallel=True)
            await refresh_slots(chosen, control)

        invalidate_api_template(control, "连接池重组")
        control["paused"] = False
        print(f">> 分池完成: {len(contexts)} 个独立连接池 × ~{max(1, len(chosen)//len(contexts))} 标签页 "
              f"(共 {len(chosen)} 页，理论并发连接上限 {len(contexts)*6} 条)，已恢复监控！\n")




# ---------------------------------------------------------------- unlimited multi-link & salvo engine

def extract_urls_from_text(text):
    """Extract all http(s):// URLs from free-form text (space/comma/newline separated), preserving order & deduplicating."""
    if not text:
        return []
    found = re.findall(r"https?://[^\s,，;；\"'<>]+", str(text))
    out = []
    seen = set()
    for u in found:
        u = u.strip()
        if u and u not in seen:
            seen.add(u)
            out.append(u)
    return out


def load_extra_urls_from_answers(answers):
    if not isinstance(answers, dict):
        return []
    raw = answers.get("extra_urls", "")
    if not raw:
        return []
    if isinstance(raw, list):
        return [u for u in raw if isinstance(u, str) and u.startswith("http")]
    try:
        arr = json.loads(raw)
        if isinstance(arr, list):
            return [u for u in arr if isinstance(u, str) and u.startswith("http")]
    except Exception:
        pass
    return extract_urls_from_text(raw)


def save_extra_urls(control):
    urls = [a["url"] for a in (control.get("extra_accounts") or []) if a.get("url")]
    remember(control, extra_urls=json.dumps(urls, ensure_ascii=False))


def _acc_state_file(acc_id):
    return os.path.expanduser(f"~/.piano-monitor/acc_{acc_id}_state.json")


def total_link_count(control):
    return 1 + len(control.get("extra_accounts") or [])


def active_extra_accounts(control):
    """Extra accounts that are open, not disabled, and have a live page."""
    out = []
    for a in list(control.get("extra_accounts") or []):
        pg = a.get("page")
        if a.get("disabled") or pg is None:
            continue
        try:
            if pg.is_closed():
                continue
        except Exception:
            continue
        out.append(a)
    return out


def salvo_sync_trigger(control, target=None):
    """Trigger remaining count used when all accounts fire simultaneously (`salvo sync`)."""
    want = active_target(control) if target is None else int(target)
    if control.get("peak"):
        return want
    lead = max(0, int(control.get("salvo_lead", 1) if control.get("salvo_lead") is not None else 1))
    return want + lead


def compute_salvo_plan(control, target=None):
    """Build deterministic multi-account trigger plan for ALL active accounts (1..N, unlimited!).
    Returns list of dicts: [{"acc_id": 1|2|..., "acc": None|dict, "trigger": int, "delay_ms": int, "role": str}]
    - `salvo == "sync"` (DEFAULT for N >= 2):
        * Normal mode: ALL N accounts click book SIMULTANEOUSLY (0ms) when remaining hits `target + lead`
          (e.g. t=26, lead=1 -> BOTH Acc1 & Acc2 click simultaneously at 27, landing consecutive slots
          [slot(27), slot(26)] BEFORE 8 manual phones can react!).
        * Peak mode: ALL N accounts click simultaneously (0ms) at `peak_target` (no lead).
    - `salvo == "spread"` (optional echelon mode):
        * Lead extra account(s) fire on `target + lead`; Account 1 keeps polling and fires on `target`."""
    want = active_target(control) if target is None else int(target)
    extras = active_extra_accounts(control)
    n_total = 1 + len(extras)
    is_peak = bool(control.get("peak"))
    salvo_mode = control.get("salvo_mode", "sync")
    lead = max(0, int(control.get("salvo_lead", 1) if control.get("salvo_lead") is not None else 1))

    if n_total == 1:
        return [{"acc_id": 1, "acc": None, "trigger": want, "delay_ms": 0, "role": "main"}]

    if is_peak or salvo_mode == "sync" or lead <= 0:
        trig = want if is_peak else (want + lead)
        plan = [{"acc_id": 1, "acc": None, "trigger": trig, "delay_ms": 0, "role": "sync"}]
        for a in extras:
            plan.append({"acc_id": a["id"], "acc": a, "trigger": trig, "delay_ms": 0, "role": "sync"})
        return plan

    # Optional Echelon Spread Mode (Normal mode, N >= 2, lead > 0)
    plan = []
    rem_extras = list(extras)
    if n_total >= 5:
        first_ex = rem_extras.pop(0)
        plan.append({"acc_id": first_ex["id"], "acc": first_ex, "trigger": want + lead + 1, "delay_ms": 0, "role": "scout"})

    n_lead = max(1, (len(rem_extras) + 1) // 2) if n_total != 3 else 1
    lead_extras = rem_extras[:n_lead]
    main_extras = rem_extras[n_lead:]

    for idx, a in enumerate(lead_extras):
        plan.append({"acc_id": a["id"], "acc": a, "trigger": want + lead, "delay_ms": idx * 80, "role": "lead"})
    plan.append({"acc_id": 1, "acc": None, "trigger": want, "delay_ms": 0, "role": "main"})
    for idx, a in enumerate(main_extras, 1):
        plan.append({"acc_id": a["id"], "acc": a, "trigger": want, "delay_ms": idx * 80, "role": "main"})
    return plan


def describe_salvo_plan(control):
    plan = compute_salvo_plan(control)
    if len(plan) <= 1:
        return "单链接"
    is_sync = bool(control.get("peak") or control.get("salvo_mode", "sync") == "sync" or (control.get("salvo_lead", 1) or 0) <= 0)
    if is_sync:
        trig = plan[0]["trigger"]
        ids = "·".join(f"账{p['acc_id']}" for p in plan)
        lbl = "提前齐射" if (not control.get("peak") and (control.get("salvo_lead", 1) or 0) > 0) else "同点齐射"
        return f"{lbl} ({ids} @{trig})"
    parts = [f"账{p['acc_id']}@{p['trigger']}" for p in plan]
    return f"梯队包抄 ({' · '.join(parts)})"


def other_policy_label(control):
    pol = control.get("other_policy", "ask")
    return {"ask": "询问(超时退)", "keep": "全留(帮友)", "cancel": "自动退多余"}.get(pol, "询问(超时退)")


async def ensure_acc_browser(control):
    """Lazily launch one shared Chrome browser for all extra accounts (each account gets its own
    100% isolated BrowserContext so cookies/storage/sessions never collide)."""
    br = control.get("acc_browser")
    if br is not None:
        try:
            if br.is_connected():
                return br
        except Exception:
            pass
    pw = control.get("pw")
    if pw is None:
        return None
    opts_base = dict(headless=False, args=CHROME_ARGS, ignore_default_args=["--enable-automation"])
    for channel in ("chrome", None):
        try:
            opts = dict(opts_base)
            if channel:
                opts["channel"] = channel
            br = await pw.chromium.launch(**opts)
            control["acc_browser"] = br
            return br
        except Exception:
            pass
    return None


async def _safe_goto_extra(pg, target_url):
    for attempt in range(4):
        if pg.is_closed():
            return False
        try:
            await pg.goto(target_url, wait_until="domcontentloaded", timeout=30000)
            return True
        except Exception as e:
            es = str(e)
            if pg.is_closed() or "has been closed" in es or "TargetClosed" in es:
                return False
            if "interrupted by another navigation" in es or "ERR_ABORTED" in es or attempt < 2:
                await asyncio.sleep(0.35 + 0.15 * attempt)
                continue
            raise
    return False


async def open_extra_account(control, acc_url, acc_id=None):
    """Open one isolated BrowserContext + 1 lightweight tab for an extra link (Account 2..N)."""
    br = await ensure_acc_browser(control)
    if br is None:
        print("!! 无法启动额外账号隔离浏览器窗口。")
        return None
    extras = control.setdefault("extra_accounts", [])
    if acc_id is None:
        acc_id = max([a["id"] for a in extras] + [1]) + 1
    st_file = _acc_state_file(acc_id)
    ctx_kwargs = {"no_viewport": True}
    if os.path.exists(st_file):
        ctx_kwargs["storage_state"] = st_file
    try:
        ectx = await br.new_context(**ctx_kwargs)
    except Exception:
        ectx = await br.new_context(no_viewport=True)
    pg = await ectx.new_page()
    pg.on("dialog", lambda d: asyncio.create_task(_handle_page_dialog(d, None)))
    ok = await _safe_goto_extra(pg, acc_url)
    if not ok:
        try:
            await ectx.close()
        except Exception:
            pass
        return None
    acc = {
        "id": acc_id,
        "url": acc_url,
        "ctx": ectx,
        "page": pg,
        "slot": None,
        "armed": False,
        "busy": False,
        "disabled": False,
        "state": "ready",
        "room": None,
        "rem_booked": None,
    }
    extras.append(acc)
    extras.sort(key=lambda x: x["id"])
    return acc


async def save_extra_account_state(acc):
    try:
        ectx = acc.get("ctx")
        if ectx is not None:
            os.makedirs(os.path.dirname(_acc_state_file(acc["id"])), exist_ok=True)
            await ectx.storage_state(path=_acc_state_file(acc["id"]))
    except Exception:
        pass


async def arm_extra_account(acc, control):
    """Query ONCE on an extra account and leave its 「开始自动分配」 popup OPEN (0ms hot-armed!)."""
    if acc.get("disabled") or acc.get("busy"):
        return False
    pg = acc.get("page")
    if pg is None or pg.is_closed():
        return False
    if control.get("peak") or control.get("last_remaining") == 0:
        acc["armed"] = False
        return False
    acc["busy"] = True
    try:
        if await is_visible(pg, "开始自动分配"):
            acc["armed"] = True
            return True
        await ensure_popup_closed(pg)
        if not await check_type(pg):
            await _run_with_bg_fallback(pg, lambda: ensure_room_type(pg), lambda: check_type(pg), parallel=True)
        await fast_click_text(pg, "自动分配查询", timeout=10000)
        st = await wait_state(pg, tab_no=acc["id"] * 100, diag=control.get("diag"), timeout=25)
        if st == "ok" and await is_visible(pg, "开始自动分配"):
            acc["armed"] = True
            await save_extra_account_state(acc)
            return True
        if st == "expired":
            acc["armed"] = False
            await fast_close_popup(pg)
            return False
        await fast_close_popup(pg)
        acc["armed"] = False
        return False
    except Exception:
        acc["armed"] = False
        return False
    finally:
        acc["busy"] = False


async def configure_extra_account(acc, control, plan, arm=True):
    """Sync date, start/end time, duration, and 预约琴型=公用琴房 on an extra account, then hot-arm it."""
    if acc.get("disabled"):
        return False
    pg = acc.get("page")
    if pg is None or pg.is_closed():
        return False
    acc["busy"] = True
    acc["armed"] = False
    try:
        await fast_close_popup(pg)
        await ensure_booking_page_ready(pg, acc.get("url"), f"A{acc['id']}", control=control, max_reloads=4, wait_timeout=7.5)
        bdate = control.get("booking_date")
        ok = await setup_tab(f"A{acc['id']}", pg, plan, parallel=True, target_date=bdate, url=acc.get("url"), control=control)
        rng = await read_main_range(pg)
        type_ok = await check_type(pg)
        if not ok or rng != (plan[0], plan[1]) or not type_ok:
            ok = await setup_tab(f"A{acc['id']}", pg, plan, parallel=False, target_date=bdate, url=acc.get("url"), control=control)
            rng = await read_main_range(pg)
            type_ok = await check_type(pg)
        if rng == (plan[0], plan[1]) and type_ok:
            acc["slot"] = rng
            acc["state"] = "ready"
            await save_extra_account_state(acc)
        else:
            acc["slot"] = rng
            print(f">> 账{acc['id']}: 配置未完全对齐 ({rng}, 琴型={'OK' if type_ok else 'CHECK'})")
            return False
    except Exception as e:
        print(f">> 账{acc['id']}: 配置失败 ({str(e)[:80]})")
        return False
    finally:
        acc["busy"] = False

    if arm and not control.get("peak") and control.get("last_remaining") != 0:
        await arm_extra_account(acc, control)
    return True


async def sync_extra_accounts(control, base_start=None, arm=True):
    """Concurrently sync ALL active extra accounts to Account 1's active primary slot."""
    extras = active_extra_accounts(control)
    if not extras:
        return
    if base_start is None:
        p_tabs = primary_slot_tabs(control)
        slots = [control["slots"][n][0] for n in p_tabs if n in control.get("slots", {})]
        base_start = min(slots, key=to_min) if slots else _current_base_start(control)
    plan = plan_for_start(base_start)
    if plan is None:
        return
    need = [a for a in extras if not a.get("busy") and (a.get("slot") != (plan[0], plan[1]) or (arm and not a.get("armed") and not control.get("peak")))]
    if not need:
        return
    await asyncio.gather(*(configure_extra_account(a, control, plan, arm=arm) for a in need), return_exceptions=True)
    armed_n = sum(1 for a in extras if a.get("armed"))
    print(f">> 额外账号已对齐 {plan[0]}-{plan[1]} (共{len(extras)}个 · 已热备{armed_n}个)")


async def add_extra_links_live(urls, control):
    """Dynamically add unlimited extra links while running, configure them, and hot-arm them."""
    clean = [u for u in urls if u.startswith("http")]
    if not clean:
        return
    added = []
    for u in clean:
        acc = await open_extra_account(control, u)
        if acc is not None:
            added.append(acc)
    if not added:
        return
    save_extra_urls(control)
    p_tabs = primary_slot_tabs(control)
    slots = [control["slots"][n][0] for n in p_tabs if n in control.get("slots", {})]
    base_s = min(slots, key=to_min) if slots else _current_base_start(control)
    plan = plan_for_start(base_s)
    if plan is not None and control.get("auto_setup", True):
        await asyncio.gather(*(configure_extra_account(a, control, plan, arm=True) for a in added), return_exceptions=True)
    print(f">> 已新增 {len(added)} 个链接 · 当前共 {total_link_count(control)} 链接 · {describe_salvo_plan(control)}")


async def remove_extra_link_live(acc_id, control):
    extras = control.get("extra_accounts") or []
    target_acc = next((a for a in extras if a["id"] == acc_id), None)
    if target_acc is None:
        print(f"未找到编号为 {acc_id} 的额外链接 (主链接为 1 不可删除，输入 links 查看)。")
        return
    extras.remove(target_acc)
    try:
        if target_acc.get("ctx"):
            await target_acc["ctx"].close()
    except Exception:
        pass
    save_extra_urls(control)
    print(f">> 已移除 账{acc_id} · 当前共 {total_link_count(control)} 链接 · {describe_salvo_plan(control)}")


async def clear_extra_links_live(control):
    extras = list(control.get("extra_accounts") or [])
    control["extra_accounts"] = []
    for a in extras:
        try:
            if a.get("ctx"):
                await a["ctx"].close()
        except Exception:
            pass
    save_extra_urls(control)
    print(f">> 已清空所有额外链接 ({len(extras)}个) · 当前仅保留主链接")


def format_links_status(control):
    lines = [
        f"当前链接总数: {total_link_count(control)} | 协同策略: {describe_salvo_plan(control)} | 副房策略: {other_policy_label(control)}"
    ]
    p_tabs = primary_slot_tabs(control)
    p_slots = sorted({control["slots"][n][0] for n in p_tabs if n in control.get("slots", {})}, key=to_min)
    p_slot_txt = p_slots[0] if p_slots else (control.get("base_start") or "?")
    p_arm = f"热备(tab {control['armed_tab']})" if control.get("armed_tab") else "待热备"
    lines.append(f"  [账1 主] {p_slot_txt} | {p_arm} | {_short_url(control.get('url', ''), 40)}")
    for a in (control.get("extra_accounts") or []):
        sl = a["slot"][0] if a.get("slot") else "?"
        st = "已禁用" if a.get("disabled") else ("已热备(0ms)" if a.get("armed") else ("操作中" if a.get("busy") else "待热备"))
        lines.append(f"  [账{a['id']} 备] {sl} | {st} | {_short_url(a.get('url', ''), 40)}")
    lines.append("命令: link add <链接> | link del <编号> | salvo sync/spread | lead <0-3> | other ask/keep/cancel | friend on/off")
    return "\n".join(lines)


def reset_salvo_round(control):
    control["salvo_round"] = {
        "fired_ids": set(),
        "pending_ids": set(),
        "results": {},
        "finalizing": False,
        "resolved": False,
    }


def _salvo_round(control):
    sr = control.get("salvo_round")
    if sr is None:
        reset_salvo_round(control)
        sr = control["salvo_round"]
    return sr


def _rank_salvo_result(res, wanted, floor, peak):
    """Lower tuple = BETTER room to keep."""
    if res["status"] != "ok" or not res.get("val"):
        return (9, 99999)
    room = res["val"]
    dec = judge_room(room, wanted, floor, peak)
    if wanted and room == wanted:
        return (0, 0)                      # Exact target room!
    if dec == "keep":
        dist = abs(int(room) - int(wanted)) if wanted else 0
        return (1, dist)                   # Acceptable room on target floor
    if dec == "ask":
        dist = abs(int(room) - int(wanted)) if wanted else 0
        return (2, dist)                   # Target floor, higher than wanted
    if dec == "recalc":
        dist = abs(int(room) - int(wanted)) if wanted else 0
        return (3, dist)                   # Target floor, lower than wanted
    return (4, 0)                          # Wrong floor


async def ask_keep_multi(control, items, title_msg, timeout_keep=True):
    """Prompt user to decide which booked rooms in `items` to keep.
    - `timeout_keep=True`:  [Y/n] -> no reply within CONFIRM_SECONDS keeps ALL `items`.
    - `timeout_keep=False`: [y/N] -> no reply within CONFIRM_SECONDS cancels ALL `items`.
    - Supports `y`/`all` (keep all), `n`/`none` (cancel all), or specific account IDs / room numbers
      (e.g. `2` or `1842` or `1 2`) to keep ONLY those and cancel the rest.
    Returns set of `acc_id`s to KEEP."""
    loop = asyncio.get_running_loop()
    fut = loop.create_future()
    deadline = time.monotonic() + CONFIRM_SECONDS
    items_sorted = sorted(items, key=lambda r: r["acc_id"])
    all_ids = {r["acc_id"] for r in items_sorted}
    rooms_str = " / ".join(f"账{r['acc_id']}=房{r['val']}" for r in items_sorted)
    control["confirm"] = {
        "future": fut,
        "room": "+".join(str(r["val"]) for r in items_sorted),
        "deadline": deadline,
        "multi": True,
        "items": items_sorted,
    }
    yn_tag = "[Y/n]" if timeout_keep else "[y/N]"
    timeout_note = (
        f"超时 {CONFIRM_SECONDS}s 未回复 -> 自动全部保留"
        if timeout_keep else
        f"超时 {CONFIRM_SECONDS}s 未回复 -> 自动全部取消"
    )
    print(f"\n>>> {title_msg}")
    print(f"    待确认房间: {rooms_str}")
    print(f"    是否保留？ {yn_tag}   y=全留  n=全取消  或输入账号/房号只留指定(如 2 或 {items_sorted[0]['val']})")
    print(f"    ({timeout_note})\n")
    alert(
        f"❓ {title_msg} {yn_tag}",
        f"{rooms_str} · {timeout_note}",
        "critical",
    )
    try:
        while True:
            left = deadline - time.monotonic()
            if left <= 0:
                if timeout_keep:
                    print(f"    超时 {CONFIRM_SECONDS}s 未回复 -> 自动保留全部 ({rooms_str}).")
                    return set(all_ids)
                print(f"    超时 {CONFIRM_SECONDS}s 未回复 -> 自动取消全部 ({rooms_str}).")
                return set()
            try:
                res = await asyncio.wait_for(asyncio.shield(fut), min(15.0, left))
                if isinstance(res, set):
                    return res
                return set(all_ids) if res else set()
            except asyncio.TimeoutError:
                left = deadline - time.monotonic()
                if left > 0:
                    print(f"    ... 等待确认 {rooms_str} (剩 {int(left)}s · {'超时全留' if timeout_keep else '超时全取消'})")
                    alert()
    finally:
        control["confirm"] = None


async def _cancel_and_reload_account(res, control):
    """Cancel a booked room on either Account 1 (primary tab) or an extra account, then reload & re-arm."""
    acc_id = res["acc_id"]
    pg = res["page"]
    room = res["val"]
    acc = res.get("acc")
    try:
        await cancel_with_retry(pg, {"url": acc["url"] if acc else control["url"]}, room)
        print(f">> 账{acc_id}: 房 {room} 已自动取消")
        if acc is not None:
            p_tabs = primary_slot_tabs(control)
            slots = [control["slots"][n][0] for n in p_tabs if n in control.get("slots", {})]
            base_s = min(slots, key=to_min) if slots else _current_base_start(control)
            pl = plan_for_start(base_s)
            await _safe_goto_extra(pg, acc["url"])
            if pl is not None:
                await configure_extra_account(acc, control, pl, arm=True)
        else:
            tab_no = res["tab_no"]
            await reload_tab(tab_no, pg, control)
            control["locked"].discard(tab_no)
    except Exception as e:
        print(f"!! 账{acc_id}: 自动取消房 {room} 失败 ({str(e)[:90]})，请到 Chrome 手动取消。")
        if acc is None and res.get("tab_no") is not None:
            control["needs_reset"].add(res["tab_no"])


async def _finalize_salvo(control):
    """Unified multi-account salvo resolution with configurable extra-room retention (`other_policy`):
    - `other_policy == "ask"` (DEFAULT):
        1) Exact target room hit (e.g. 1841): locks target room, ASKS [y/N] about remaining booked room(s),
           auto-cancels remaining room(s) on 60s timeout!
        2) No exact target, but >=1 room(s) on target floor: KEEPS all target-floor rooms and ASKS [Y/n],
           auto-KEEPS all target-floor rooms on 60s timeout!
        3) All wrong floor: auto-cancels all.
    - `other_policy == "keep"` (帮朋友约 / 对房号无所谓):
        * Keeps ALL booked rooms directly without cancelling any account!
    - `other_policy == "cancel"`:
        * Exact target hit: keeps target room, immediately auto-cancels others without asking.
        * Target floor non-target: keeps best & asks [Y/n] (timeout=keep), immediately auto-cancels others."""
    sr = _salvo_round(control)
    if sr["finalizing"] or sr["resolved"]:
        return
    sr["finalizing"] = True
    try:
        wanted, floor, peak = control["room"], control["floor"], control["peak"]
        other_pol = control.get("other_policy", "ask")
        results = list(sr["results"].values())
        ok_res = [r for r in results if r["status"] == "ok" and r.get("val")]
        ok_res.sort(key=lambda r: _rank_salvo_result(r, wanted, floor, peak))

        summary = ", ".join(
            f"账{r['acc_id']}={r['val']}" if r["status"] == "ok" else f"账{r['acc_id']}({r['status']})"
            for r in sorted(results, key=lambda x: x["acc_id"])
        )
        print(f"\n>> 多号齐射结果: {summary}")

        if not ok_res:
            limits = [r for r in results if r["status"] == "limit_reached"]
            has_bks = [r for r in results if r["status"] == "has_booking"]
            for r in limits + has_bks:
                if r.get("acc") is not None:
                    r["acc"]["disabled"] = True
                    print(f">> 账{r['acc_id']} 已自动禁用 ({r.get('val')})")
            all_disabled = all(r["status"] in ("limit_reached", "has_booking") for r in results) and (
                not active_extra_accounts(control) or any(r["acc_id"] == 1 and r["status"] in ("limit_reached", "has_booking") for r in results)
            )
            control["booked"] = False
            control["booking"] = False
            sr["resolved"] = True
            reset_salvo_round(control)
            if all_disabled:
                control["paused"] = True
                print(">> 所有参与账号均不可继续预约 · 已暂停 (q退出 / r继续)\n")
                alert("预约受限已暂停", summary, "timeSensitive")
            else:
                print(">> 本轮未分到房间，继续监控！\n")
            return

        def _mark_kept(kept_list, outcome_tag="kept"):
            control["booked"] = True
            control["paused"] = True
            control["wrong_rooms"] = 0
            for r in kept_list:
                if r["acc_id"] == 1 and r.get("tab_no") is not None:
                    control["needs_reset"].add(r["tab_no"])
                    control["locked"].add(r["tab_no"])
            kept_txt = " + ".join(f"账{r['acc_id']}房{r['val']}" for r in sorted(kept_list, key=lambda x: x["acc_id"]))
            if control.get("diag"):
                control["diag"].log_book_flow({
                    "kept": kept_txt, "outcome": outcome_tag, "salvo": summary, "other_policy": other_pol,
                })
            print(f"\n>>> 已保留: {kept_txt} · paused (r继续 / q退出)\n")
            return kept_txt

        exact_res = [r for r in ok_res if wanted and r["val"] == wanted]
        floor_res = [r for r in ok_res if (not floor or room_floor(r["val"]) == floor)]
        wrong_floor_res = [r for r in ok_res if r not in floor_res]

        # ---- POLICY OVERRIDE: `other_policy == "keep"` (帮朋友约 / 全部直接保留，绝不私自取消) ----
        if other_pol == "keep":
            sr["resolved"] = True
            kept_txt = _mark_kept(ok_res, outcome_tag="kept_all_friend")
            alert(f"✅ 已全部保留 ({len(ok_res)}间)", f"{kept_txt}", "critical")
            reset_salvo_round(control)
            return

        # ---- CASE 1: Exact target hit (e.g. 1841), OR no specific room wanted and target floor hit ----
        if exact_res or (not wanted and floor_res):
            sr["resolved"] = True
            winners = exact_res if exact_res else [floor_res[0]]
            others = [r for r in ok_res if r not in winners]
            win_txt = " + ".join(f"账{r['acc_id']}房{r['val']}" for r in winners)
            print(f"\n>>> 🎯 命中目标: {win_txt} (已锁定保留！)")
            if not others:
                _mark_kept(winners, outcome_tag="kept")
                alert(f"✅ 命中 {win_txt}", f"多号战果: {summary}", "critical")
                reset_salvo_round(control)
                return

            if other_pol == "cancel":
                _mark_kept(winners, outcome_tag="kept")
                alert(f"✅ 命中 {win_txt}", f"其余自动取消 · {summary}", "critical")
                print(f">> 副房策略=自动退，正在取消其余 {len(others)} 个房间...")
                await asyncio.gather(*(_cancel_and_reload_account(r, control) for r in others), return_exceptions=True)
                reset_salvo_round(control)
                return

            # `other_pol == "ask"`: lock winner, ASK about `others` with [y/N], TIMEOUT AUTO-CANCEL!
            for r in winners:
                if r["acc_id"] == 1 and r.get("tab_no") is not None:
                    control["needs_reset"].add(r["tab_no"])
                    control["locked"].add(r["tab_no"])
            keep_other_ids = await ask_keep_multi(
                control,
                others,
                title_msg=f"已约到目标 {win_txt}！另一个(些)房间是否保留？",
                timeout_keep=False,
            )
            kept_others = [r for r in others if r["acc_id"] in keep_other_ids]
            cancel_others = [r for r in others if r["acc_id"] not in keep_other_ids]
            _mark_kept(winners + kept_others, outcome_tag="kept")
            if cancel_others:
                print(f">> 正在自动取消未保留的 {len(cancel_others)} 个房间...")
                await asyncio.gather(*(_cancel_and_reload_account(r, control) for r in cancel_others), return_exceptions=True)
            reset_salvo_round(control)
            return

        # ---- CASE 2: No exact target, but >= 1 room(s) on TARGET FLOOR ----
        if floor_res:
            sr["resolved"] = True
            if other_pol == "cancel" and len(floor_res) > 1:
                ask_pool = [floor_res[0]]
                auto_drop = floor_res[1:] + wrong_floor_res
            else:
                # `other_pol == "ask"` (DEFAULT): KEEP ALL target-floor rooms & ASK [Y/n], TIMEOUT AUTO-KEEP ALL!
                ask_pool = list(floor_res)
                auto_drop = list(wrong_floor_res)

            if auto_drop:
                print(f">> 自动取消非目标楼层/多余房 ({len(auto_drop)}间)...")
                await asyncio.gather(*(_cancel_and_reload_account(r, control) for r in auto_drop), return_exceptions=True)

            keep_ids = await ask_keep_multi(
                control,
                ask_pool,
                title_msg=f"未中精确房 {wanted}，但约到目标 {floor} 层 ({len(ask_pool)}间) — 是否保留？",
                timeout_keep=True,
            )
            kept_list = [r for r in ask_pool if r["acc_id"] in keep_ids]
            cancel_list = [r for r in ask_pool if r["acc_id"] not in keep_ids]

            if kept_list:
                _mark_kept(kept_list, outcome_tag="asked_kept")
                if cancel_list:
                    print(f">> 正在取消未选择的 {len(cancel_list)} 个房间...")
                    await asyncio.gather(*(_cancel_and_reload_account(r, control) for r in cancel_list), return_exceptions=True)
                reset_salvo_round(control)
                return

            # User explicitly declined ALL target-floor rooms -> cancel all & recalc / next window / pause
            if peak:
                nxt_rel = next_release_time(datetime.now())
                control["next_window"] = nxt_rel - timedelta(seconds=RELEASE_EARLY_SECONDS)
            elif wanted and all(int(r["val"]) < int(wanted) for r in ask_pool):
                highest = max(ask_pool, key=lambda r: int(r["val"]))
                control["wrong_rooms"] += 1
                new_t = highest["rem"] - (int(wanted) - int(highest["val"]))
                if control["wrong_rooms"] <= MAX_ROOM_RETRIES and new_t >= 1:
                    control["target"] = new_t
                    print(f">> 已全部拒绝，新目标自动推算 -> {new_t}")
            await asyncio.gather(*(_cancel_and_reload_account(r, control) for r in cancel_list), return_exceptions=True)
            control["booking"] = False
            control["booked"] = False
            control["history"] = []
            reset_salvo_round(control)
            if not peak and not (wanted and all(int(r["val"]) < int(wanted) for r in ask_pool)):
                control["paused"] = True
                print(">> 已全部取消并暂停 (输 r 继续)\n")
            return

        # ---- CASE 3: ALL booked rooms are WRONG FLOOR ----
        sr["resolved"] = True
        if peak:
            nxt_rel = next_release_time(datetime.now())
            control["next_window"] = nxt_rel - timedelta(seconds=RELEASE_EARLY_SECONDS)
        print(f">> 全部非目标楼层 ({floor}层)，自动取消中...")
        await asyncio.gather(*(_cancel_and_reload_account(r, control) for r in ok_res), return_exceptions=True)
        control["booking"] = False
        control["booked"] = False
        control["history"] = []
        if not peak:
            control["paused"] = True
            print(">> 已全部取消并暂停 (输 r 继续)\n")
        reset_salvo_round(control)
    finally:
        sr["finalizing"] = False


async def fire_extra_account(acc, control, rem_seen, delay_ms=0):
    """Fire booking on an extra account (Account 2..N) in ~15ms if pre-armed, else fast query+book.
    Reports outcome to SalvoCoordinator without blocking Account 1's polling!"""
    acc_id = acc["id"]
    sr = _salvo_round(control)
    pg = acc.get("page")
    if pg is None or pg.is_closed() or acc.get("disabled"):
        sr["pending_ids"].discard(acc_id)
        return
    if delay_ms > 0:
        await asyncio.sleep(delay_ms / 1000.0)
    if sr.get("resolved") or control.get("paused") or control.get("hold"):
        sr["pending_ids"].discard(acc_id)
        return

    acc["busy"] = True
    diag = control.get("diag")
    t0 = time.monotonic()
    try:
        pre_armed = await is_visible(pg, "开始自动分配")
        acc["armed"] = False
        if not pre_armed:
            await ensure_popup_closed(pg)
            await fast_click_text(pg, "自动分配查询", timeout=8000)
            st = await wait_state(pg, tab_no=acc_id * 100, diag=diag, timeout=25)
            if st != "ok":
                sr["results"][acc_id] = {"acc_id": acc_id, "acc": acc, "page": pg, "tab_no": None, "status": "failed", "val": st, "rem": rem_seen}
                await dismiss_any_modal(pg)
                return
        wanted, floor = control["room"], control["floor"]
        digits = len(wanted) if wanted else ROOM_DIGITS
        before = set(room_candidates(await page_text(pg), digits)) if (wanted or floor) else set()
        await fast_click_text(pg, "开始自动分配", timeout=5000)
        elapsed_ms = (time.monotonic() - t0) * 1000.0
        print(f"{time.strftime('%H:%M:%S')}  账{acc_id}: 下单已触发 (rem={rem_seen}, {'0ms热备' if pre_armed else f'{elapsed_ms:.0f}ms'})")
        if diag:
            diag.log_book_flow({"acc": acc_id, "rem": rem_seen, "pre_armed": pre_armed, "click_ms": round(elapsed_ms, 1), "outcome": "extra_clicked"})

        status, val = await read_booked_room(pg, digits, before, tab_no=acc_id * 100, diag=diag)
        res = {"acc_id": acc_id, "acc": acc, "page": pg, "tab_no": None, "status": status, "val": val, "rem": rem_seen}
        sr["results"][acc_id] = res

        # Early-win ONLY if Account 1 has NOT fired yet (e.g. optional `salvo spread` mode);
        # if Account 1 ALREADY fired (default `salvo sync`), wait for ALL pending accounts to finish
        # so `_finalize_salvo` sees every booked room together!
        if 1 not in sr["fired_ids"]:
            cur_rem = control.get("last_remaining")
            want = active_target(control)
            if status == "ok" and val and wanted and val == wanted and not sr.get("resolved"):
                sr["pending_ids"].discard(acc_id)
                control["booking"] = True
                if not sr["pending_ids"]:
                    await _finalize_salvo(control)
                return
            if status in ("limit_reached", "has_booking"):
                acc["disabled"] = True
                print(f">> 账{acc_id}: {val} (已禁用，账1继续监控)")
                sr["fired_ids"].discard(acc_id)
                sr["results"].pop(acc_id, None)
            elif status == "ok" and val:
                dec = judge_room(val, wanted, floor, control["peak"])
                if dec == "keep":
                    control["booking"] = True
                    sr["pending_ids"].discard(acc_id)
                    if not sr["pending_ids"]:
                        await _finalize_salvo(control)
                    return
                elif cur_rem is not None and cur_rem >= want + 2 and dec in ("wrong_floor", "recalc"):
                    print(f">> 账{acc_id}: 前哨分到 {val} (当前剩{cur_rem}远高于{want}) -> 取消重装弹")
                    sr["fired_ids"].discard(acc_id)
                    sr["results"].pop(acc_id, None)
                    await _cancel_and_reload_account(res, control)
                else:
                    print(f">> 账{acc_id}: 前哨已锁房 {val} (暂留待命，账1继续盯 {want})")
            else:
                print(f">> 账{acc_id}: 未分到房 ({val or status})，账1继续监控")
                await dismiss_any_modal(pg)
                sr["fired_ids"].discard(acc_id)
                sr["results"].pop(acc_id, None)
    except Exception as e:
        sr["results"][acc_id] = {"acc_id": acc_id, "acc": acc, "page": pg, "tab_no": None, "status": "failed", "val": str(e)[:80], "rem": rem_seen}
    finally:
        acc["busy"] = False
        sr["pending_ids"].discard(acc_id)
        if 1 in sr["fired_ids"] and not sr["pending_ids"] and not sr.get("resolved"):
            await _finalize_salvo(control)


def dispatch_extra_salvo_triggers(control, remaining, prev_rem):
    """Fire any extra accounts whose trigger level in the salvo plan is reached by `(remaining, prev_rem)`.
    Returns True if Account 1 should ALSO fire right now."""
    if remaining is None or remaining <= 0 or control.get("paused") or control.get("hold"):
        return False
    extras = active_extra_accounts(control)
    if not extras:
        return should_book(control, remaining, active_target(control), prev_rem=prev_rem)

    sr = _salvo_round(control)
    if sr.get("resolved") or sr.get("finalizing"):
        return False
    plan = compute_salvo_plan(control)
    acc1_fire = False
    for item in plan:
        aid = item["acc_id"]
        if aid in sr["fired_ids"]:
            continue
        trig = item["trigger"]
        hit = should_book(control, remaining, trig, prev_rem=prev_rem) or (remaining <= trig and 1 in sr["fired_ids"])
        if not hit:
            continue
        if aid == 1:
            acc1_fire = True
        else:
            acc = item["acc"]
            if acc is not None and not acc.get("busy") and not acc.get("disabled"):
                sr["fired_ids"].add(aid)
                sr["pending_ids"].add(aid)
                if control.get("spawn"):
                    control["spawn"](fire_extra_account(acc, control, remaining, delay_ms=item["delay_ms"]))

    # If Account 1 is firing now, also sweep any remaining extra accounts at trigger >= remaining!
    if acc1_fire:
        for item in plan:
            aid = item["acc_id"]
            if aid != 1 and aid not in sr["fired_ids"] and item["trigger"] >= remaining:
                acc = item["acc"]
                if acc is not None and not acc.get("busy") and not acc.get("disabled"):
                    sr["fired_ids"].add(aid)
                    sr["pending_ids"].add(aid)
                    if control.get("spawn"):
                        control["spawn"](fire_extra_account(acc, control, remaining, delay_ms=item["delay_ms"]))
    return acc1_fire


# ---------------------------------------------------------------- monitoring

async def wait_state(page, tab_no=0, diag=None, timeout=CHECK_TIMEOUT_SECONDS):
    """Smart, fast state detector: instead of hanging 60s when the site shows an unexpected toast,
    modal, error, or login redirect, detects it in ~100ms, logs it immediately to `latest_diag.log`,
    and returns ('ok' | 'expired' | 'anomaly' | 'redirect')."""
    deadline = time.monotonic() + timeout
    unknown_hits = 0
    while True:
        if page.is_closed():
            raise RuntimeError("page has been closed")
        try:
            res = await page.evaluate(SCAN_PAGE_ANOMALIES_JS, [REMAINING_LABEL, EXPIRED_TEXT])
        except Exception as e:
            if page.is_closed() or "closed" in str(e) or "TargetClosed" in str(e):
                raise
            res = None

        if isinstance(res, dict):
            st = res.get("state")
            if st == "ok":
                return "ok"
            if st == "expired":
                return "expired"
            if st == "redirect":
                ov_txt = " | ".join(str(x) for x in (res.get("overlays") or []))
                if diag:
                    diag.log_anomaly(tab_no, "LOGIN_OR_REDIRECT", ov_txt or res.get("url", ""),
                                     page_excerpt=res.get("excerpt", ""), url=res.get("url", ""))
                    diag.log_site_text(tab_no, "redirect", ov_txt or res.get("excerpt", ""), url=res.get("url", ""))
                return "redirect"
            if st in ("unknown_overlay", "unexpected_page"):
                unknown_hits += 1
                # Confirm across 2 polls (~180ms) so transient loading spinners don't false-trigger
                if unknown_hits >= 2:
                    texts = []
                    for ov in (res.get("overlays") or []):
                        t = ov.get("text", "") if isinstance(ov, dict) else str(ov)
                        if t:
                            texts.append(t)
                    joined = " | ".join(texts)
                    if diag:
                        diag.log_site_text(tab_no, st, joined or res.get("excerpt", ""), url=res.get("url", ""),
                                           extra={"overlays": res.get("overlays")})
                    if st == "unexpected_page":
                        if diag:
                            diag.log_anomaly(tab_no, "UNEXPECTED_PAGE", joined[:160],
                                             page_excerpt=res.get("excerpt", ""), url=res.get("url", ""))
                        return "anomaly"
                    # Transient single-query server hiccup toast -> fast retry WITHOUT slow full-page reload!
                    if ("请求错误" in joined or "稍后重试" in joined) and "暂无数据" not in joined:
                        return "toast_retry"
                    # For an unknown toast/modal blocking query (e.g. stuck `请稍等...`), break early and reload!
                    if unknown_hits >= 10:
                        return "anomaly"
            else:
                unknown_hits = 0

        if time.monotonic() >= deadline:
            # Capture page snapshot immediately on timeout!
            try:
                snap = await page.evaluate("() => ({url: location.href, txt: (document.body.innerText||'').replace(/\s+/g,' ').slice(0,300)})")
                if diag:
                    diag.log_anomaly(tab_no, "QUERY_TIMEOUT", f"timed out after {timeout}s",
                                     page_excerpt=snap.get("txt", ""), url=snap.get("url", ""))
                    diag.log_site_text(tab_no, "timeout_page", snap.get("txt", ""), url=snap.get("url", ""), announce=False)
            except Exception:
                pass
            raise TimeoutError(f"check timed out after {timeout}s")
        await asyncio.sleep(0.08)


async def read_remaining_with_text(page, timeout=0.6):
    """Read remaining count + normalized body text as soon as the number appears in the popup
    (typically 10-30ms instead of a blind 200ms sleep)."""
    pattern = re.compile(rf"(?<!\d)(\d+)\s*个\s*{REMAINING_LABEL}")
    deadline = time.monotonic() + timeout
    body = ""
    while True:
        body = re.sub(r"\s+", " ", await page.inner_text("body"))
        found = pattern.findall(body)
        if found:
            return int(found[-1]), body
        if time.monotonic() >= deadline:
            return None, body
        await asyncio.sleep(0.02)


async def read_remaining(page):
    val, _ = await read_remaining_with_text(page)
    return val


HELP = ("输入 ? / m / i 查看完整功能状态与快捷键面板 | "
        "p-暂停 h-挂起 r-继续 q-退出 | a/w/n/f-速度 | "
        "t/pt/room/floor/date/s/peak/rate/api/pools/tabs/ptabs/inflight/log")


def _disp_width(text):
    """Exact terminal column width (CJK Wide/Fullwidth = 2, combining = 0, ASCII = 1)."""
    w = 0
    for ch in text:
        if unicodedata.combining(ch):
            continue
        w += 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
    return w


def _pad_col(text, width):
    pad = width - _disp_width(text)
    return text + (" " * max(0, pad))


def _render_aligned_block(rows, indent="  ", sep=" | "):
    """Render a list of row tuples so every column in the block aligns strictly horizontally & vertically."""
    if not rows:
        return []
    ncols = max(len(r) for r in rows)
    widths = [0] * ncols
    for r in rows:
        for i, cell in enumerate(r):
            w = _disp_width(cell)
            if w > widths[i]:
                widths[i] = w
    out = []
    for r in rows:
        parts = []
        last_idx = len(r) - 1
        for i, cell in enumerate(r):
            parts.append(cell if i == last_idx else _pad_col(cell, widths[i]))
        out.append(indent + sep.join(parts))
    return out


def _short_url(url, max_len=24):
    if not url:
        return "未设置"
    u = re.sub(r"^https?://", "", url)
    return u if len(u) <= max_len else (u[:max_len - 3] + "...")


def effective_stagger(control):
    """Stagger is ONLY used outside Peak mode.
    In Peak mode, preshift already advances all tabs 2.5 min before each release window,
    so splitting tabs 50/50 would waste half the tabs for zero benefit."""
    return bool(control.get("stagger", True)) and not bool(control.get("peak"))


def sync_stagger_groups(control):
    """Sync group_b & shift_by across live tabs according to effective_stagger(control)."""
    chosen = control.get("chosen") or []
    use_stag = effective_stagger(control)
    control["group_b"].clear()
    for idx, (n, _) in enumerate(chosen):
        if use_stag and len(chosen) >= 2:
            control["shift_by"][n] = 2 * SHIFT_MINUTES
            if idx % 2 == 1:
                control["group_b"].add(n)
        else:
            control["shift_by"][n] = SHIFT_MINUTES


def apply_stagger_setting(control, enabled):
    """Update 2-group 5-minute stagger across all live tabs and save to settings.json."""
    control["stagger"] = bool(enabled)
    sync_stagger_groups(control)
    remember(control, stagger="y" if enabled else "n")


def _box_line(widths):
    return "+" + "+".join("-" * (w + 2) for w in widths) + "+"


def _box_row(cells, widths):
    parts = [f" {_pad_col(c, w)} " for c, w in zip(cells, widths)]
    return "|" + "|".join(parts) + "|"


def _box_full_row(text, inner_w):
    return "| " + _pad_col(text, inner_w) + " |"


def _fmt_countdown(seconds):
    sec = max(0, int(round(seconds)))
    m, s = divmod(sec, 60)
    return f"{m}m{s:02d}s" if m > 0 else f"{s}s"


def is_peak_extended(control, now_dt=None):
    """True when Peak mode's 2-min release window ended, there is no post-cancel cooldown,
    and remaining rooms are still >= peak_target (e.g. pt=1, rem=4 -> keep watching until 0 or booked!)."""
    if not control.get("peak"):
        return False
    if now_dt is None:
        now_dt = datetime.now()
    nw = control.get("next_window")
    if nw and now_dt < nw:
        return False
    if in_release_window(now_dt):
        return False
    rem = control.get("last_remaining")
    return rem is not None and rem >= active_target(control)


def peak_wait_target(control, now_dt=None):
    """If currently waiting in Peak mode (either post-cancel cooldown `next_window`, or outside
    release window with rem == 0 / rem < pt), return (wake_dt, release_label_hhmm).
    Returns (None, None) during active release window OR smart window extension (rem >= pt)."""
    if not control.get("peak"):
        return None, None
    if now_dt is None:
        now_dt = datetime.now()
    nw = control.get("next_window")
    if nw and now_dt < nw:
        rel_dt = nw + timedelta(seconds=RELEASE_EARLY_SECONDS)
        return nw, f"{rel_dt:%H:%M}"
    if not in_release_window(now_dt):
        if is_peak_extended(control, now_dt):
            return None, None
        rel_dt = next_release_time(now_dt)
        wake_dt = rel_dt - timedelta(seconds=RELEASE_EARLY_SECONDS)
        return wake_dt, f"{rel_dt:%H:%M}"
    return None, None


def format_dashboard(control):
    """Render a unified boxed CLI dashboard where ALL 3 sections share IDENTICAL left/right borders
    and identical inner column dividers."""
    if control.get("hold"):
        run_state = "挂起 HOLD"
    elif control.get("paused"):
        run_state = "暂停(顺延)"
    elif control.get("booking_active"):
        run_state = "下单中..."
    elif control.get("resolving_room"):
        run_state = f"取消房{control['resolving_room']}中"
    else:
        wake_dt, rel_lbl = peak_wait_target(control)
        if wake_dt is not None:
            left_s = (wake_dt - datetime.now()).total_seconds()
            run_state = f"等放号 {rel_lbl} ({_fmt_countdown(left_s)})"
        elif is_peak_extended(control):
            rem_e = control.get("last_remaining")
            run_state = f"延窗盯房 (剩{rem_e})"
        elif control.get("peak"):
            run_state = "放号抢房中"
        else:
            run_state = "运行中"

    spd_setting = control.get("speed", "auto")
    spd_mode_map = {"slow": "slow", "seq": "normal", "boost": "boost"}
    running_mode = spd_mode_map.get(control.get("mode"), "-")
    if spd_setting == "auto":
        spd_val = f"auto ({running_mode})"
    else:
        spd_val = f"{spd_mode_map.get(spd_setting, spd_setting)} (手动)"

    rem = control.get("last_remaining")
    rem_txt = f" 剩{rem}" if rem is not None else ""
    is_peak = bool(control.get("peak"))
    norm_t = control.get("target", "?")
    peak_t = control.get("peak_target", 1)
    if is_peak:
        norm_target_val = f"t {norm_t} (待机)"
        peak_target_val = f"pt {peak_t} [生效{rem_txt}]"
    else:
        norm_target_val = f"t {norm_t} [生效{rem_txt}]"
        peak_target_val = f"pt {peak_t} (待机)"

    room_val = f"{control['room']}" if control.get("room") else "任意"
    floor_val = f"{control['floor']}层" if control.get("floor") else "任意"

    bdate = control.get("booking_date") or datetime.now().date()
    today_d = datetime.now().date()
    if bdate == today_d:
        d_tag = "今日"
    elif bdate == today_d + timedelta(days=1):
        d_tag = "明日"
    else:
        d_tag = f"+{(bdate - today_d).days}天"
    date_val = f"{fmt_date_short(bdate)} ({d_tag})"

    pending_retime = control.get("retime")
    active_slots = sorted(
        {rng[0] for n, rng in (control.get("slots") or {}).items()
         if rng and n not in (control.get("locked") or ()) and n not in (control.get("dead") or ())},
        key=to_min,
    )
    base_s = pending_retime or (active_slots[0] if active_slots else control.get("base_start"))
    if pending_retime:
        slot_val = f"{pending_retime} (切换中)"
    elif base_s:
        stagger_active = bool(control.get("group_b")) and len(active_slots) >= 2 and (
            (to_min(active_slots[-1]) - to_min(active_slots[0])) % (24 * 60) == SHIFT_MINUTES
        )
        slot_val = f"{base_s}" + (" (+5m)" if stagger_active else "")
    else:
        slot_val = "未读取"

    if control.get("peak"):
        peak_val = "auto (开)" if control.get("peak_by_auto") else "on (手动)"
    elif control.get("peak_auto"):
        peak_val = "auto (关)"
    else:
        peak_val = "off"

    pending = control.get("confirm")
    if pending and not pending["future"].done():
        left = max(0, int(pending["deadline"] - time.monotonic()))
        confirm_val = f"房{pending['room']} 剩{left}s"
    else:
        confirm_val = "无"

    chosen = control.get("chosen") or []
    n_tabs = len(chosen)
    n_dead = len(control.get("dead") or ())
    n_locked = len(control.get("locked") or ())
    norm_t_mode = "自动" if control.get("tabs_mode", "auto") == "auto" else "手动"
    norm_t_cfg = desired_normal_tabs(control)
    peak_t_mode = "自动" if control.get("peak_tabs_mode", "auto") == "auto" else "手动"
    peak_t_cfg = desired_peak_tabs(control)
    live_extra = []
    if n_locked:
        live_extra.append(f"锁{n_locked}")
    if n_dead:
        live_extra.append(f"完{n_dead}")
    extra_s = ("/" + "/".join(live_extra)) if live_extra else ""
    if is_peak:
        tabs_val = f"{norm_t_cfg} ({norm_t_mode}) (待机)"
        peak_tabs_val = f"{n_tabs} ({peak_t_mode}{extra_s}) [生效]"
    else:
        tabs_val = f"{n_tabs} ({norm_t_mode}{extra_s}) [生效]"
        peak_tabs_val = f"{peak_t_cfg} ({peak_t_mode}) (待机)"

    eff_c = effective_concurrency(control)
    if control.get("concurrency_mode", "auto") == "auto":
        conc_val = f"{eff_c} (自动)"
    elif eff_c == 0:
        conc_val = "0 (不限)"
    else:
        conc_val = f"{eff_c} (手动)"

    usable_n = max(1, sum(
        1 for n, _ in chosen
        if n not in (control.get("dead") or ()) and n not in (control.get("locked") or ())
    ))
    eff_inf = effective_inflight(control, usable_n)
    cur_chk = control.get("checking", 0)
    if control.get("inflight_mode", "auto") == "auto":
        inf_val = f"auto ({cur_chk}/{eff_inf})"
    elif control.get("inflight", 0) == 0:
        inf_val = f"0 ({cur_chk}/不限)"
    else:
        inf_val = f"{eff_inf} ({cur_chk}/{eff_inf})"

    live_gap = boost_gap(control, usable_n, eff_inf)
    live_rate = (1.0 / live_gap) if live_gap > 0 else 25.0
    if control.get("rate_mode") == "max":
        rate_val = "max"
    elif control.get("rate_mode") == "manual" and (control.get("target_rate") or 0) > 0:
        rate_val = f"{control['target_rate']:g}/s ({live_gap:.2f}s)"
    elif control.get("gap_mode") == "manual" and (control.get("manual_gap") or 0) > 0:
        rate_val = f"gap {control['manual_gap']:.2f}s"
    else:
        rate_val = f"auto ({live_rate:.1f}/s)"

    api_val = api_status_text(control)
    pools_val = f"{control.get('pools', 1)} ({control.get('pools', 1)*6}连)"
    stagger_val = ("off (高峰合组)" if (control.get("peak") and control.get("stagger"))
                   else (f"on (+{SHIFT_MINUTES}m)" if control.get("stagger") else "off"))
    setup_val = "on" if control.get("auto_setup", True) else "off"
    n_links = total_link_count(control)
    n_armed_ex = sum(1 for a in active_extra_accounts(control) if a.get("armed"))
    url_val = (f"{n_links}个 (主+{n_links-1}备 · 备热{n_armed_ex})" if n_links > 1
               else _short_url(control.get("url", ""), 22))
    salvo_m = control.get("salvo_mode", "sync")
    salvo_l = control.get("salvo_lead", 1)
    if n_links <= 1:
        salvo_val = "单链接"
    elif control.get("peak") or salvo_l <= 0:
        salvo_val = f"同点齐射 (@{active_target(control)})"
    elif salvo_m == "sync":
        salvo_val = f"提前齐射 (+{salvo_l} @{active_target(control)+salvo_l})"
    else:
        salvo_val = f"梯队包抄 (+{salvo_l}提前)"
    other_val = other_policy_label(control) if n_links > 1 else "单链接"
    daily_val = control["daily_time"] if control.get("daily_time") else "off"

    n_parts = []
    if NOTIFY.get("bark"):
        n_parts.append("Bark")
    if NOTIFY.get("ntfy"):
        n_parts.append("ntfy")
    notify_val = "+".join(n_parts) if n_parts else "off"

    diag = control.get("diag")
    anom_cnt = (diag.anomaly_count + diag.unknown_text_count) if diag else 0
    log_val = f"记录中 (异常{anom_cnt})" if anom_cnt else "记录中"

    sections = [
        ("运行与抢房", [
            ("状态", run_state,       "p暂停  h挂起  r继续  q退出"),
            ("速度", spd_val,         "a自动  w慢速  n正常  f极速"),
            ("目标", norm_target_val, "t <数> / 直接输数字"),
            ("峰标", peak_target_val, "pt <数>"),
            ("房号", room_val,        "room <4位> / room off"),
            ("楼层", floor_val,       "floor <层> / floor any"),
            ("日期", date_val,        "date today / tomorrow / MM-DD"),
            ("时段", slot_val,        "s HH:MM"),
            ("高峰", peak_val,        "peak on / off / auto"),
            ("校验", precal_status_text(control), "precal on / auto / off"),
            ("确认", confirm_val,     "y保留  n取消"),
        ]),
        ("引擎与并发", [
            ("接口", api_val,     "api auto / off  |  mag <0-10>"),
            ("分池", pools_val,   "pools 1-8"),
            ("速率", rate_val,    "rate auto / <数> / max / gap <秒>"),
            ("页数", tabs_val,      "tabs auto / <数> / +N / -N"),
            ("峰页", peak_tabs_val, "ptabs auto / <数> / +N / -N"),
            ("在途", inf_val,     "inflight auto / 0 / <数>"),
            ("并发", conc_val,    "conc auto / 0 / <数>"),
            ("错峰", stagger_val, "stagger on / off"),
            ("配置", setup_val,   "setup on / off"),
        ]),
        ("长期与诊断", [
            ("链接", url_val,    "links / link add <链> / del <号>"),
            ("协同", salvo_val,  "salvo sync/spread  lead <0-3>"),
            ("副房", other_val,  "other ask/keep/cancel  friend on/off"),
            ("每日", daily_val,  "daily HH:MM / off"),
            ("通知", notify_val, "notify <Key> / off / test"),
            ("日志", log_val,    "log / log open"),
        ]),
    ]

    now_m = time.monotonic()
    p75_s = query_rtt_p75(control)
    rate_5s, max_gap_10s = return_metrics(control, now_m)
    bk_txt = f"{diag.book_ok}/{diag.book_attempts}" if diag else "0/0"
    tot_r = control.get("total_rooms")
    tot_part = f" | 总{tot_r}" if tot_r else ""
    overview = f"概览 | P75 {p75_s:.1f}s | 5s {rate_5s:.1f}/s | 空窗 {max_gap_10s:.1f}s | {n_links}链/{n_tabs}页{tot_part} | 下单 {bk_txt}"

    # Compute ONE global set of column widths across ALL 3 sections so left/right borders & columns align identically!
    all_rows = [r for _, rows in sections for r in rows]
    w0 = max(_disp_width(r[0]) for r in all_rows)
    w1 = max(20, max(_disp_width(r[1]) for r in all_rows))
    w2 = max(34, max(_disp_width(r[2]) for r in all_rows))
    # Total inner width inside "| ... |": (w0+2) + 1 + (w1+2) + 1 + (w2+2) - 2 = w0 + w1 + w2 + 6
    inner_w = w0 + w1 + w2 + 6
    ov_w = _disp_width(overview)
    if ov_w > inner_w:
        w2 += ov_w - inner_w
        inner_w = w0 + w1 + w2 + 6

    widths = [w0, w1, w2]
    full_bar = "+" + "-" * (inner_w + 2) + "+"
    col_bar = _box_line(widths)

    title_left = f"琴房监控 v{VERSION}"
    title_right = "输入 ? 刷新"
    title_gap = max(2, inner_w - _disp_width(title_left) - _disp_width(title_right))
    title_text = title_left + (" " * title_gap) + title_right

    lines = [
        "",
        full_bar,
        _box_full_row(title_text, inner_w),
    ]
    for sec_title, rows in sections:
        lines.append(full_bar)
        lines.append(_box_full_row(f"[{sec_title}]", inner_w))
        lines.append(col_bar)
        for r in rows:
            lines.append(_box_row(r, widths))
    lines.append(col_bar)
    lines.append(_box_full_row(overview, inner_w))
    lines.append(full_bar)
    return "\n".join(lines)

def _flush_stdin_buffer():
    """Discard accidental buffered typeahead Enters from a TTY before prompting after an error."""
    try:
        if sys.stdin.isatty():
            import termios
            termios.tcflush(sys.stdin.fileno(), termios.TCIFLUSH)
    except Exception:
        pass


async def async_input(prompt, stop=None):
    """Non-blocking, cancellable input() that NEVER freezes Playwright's asyncio event loop and
    NEVER leaks zombie stdin-stealing threads when cancelled."""
    if stop is not None and stop.is_set():
        raise _ShutdownRequested("stop_set")
    loop = asyncio.get_running_loop()
    fut = loop.create_future()
    cancel_ev = threading.Event()

    try:
        sys.stdout.write(prompt)
        sys.stdout.flush()
    except Exception:
        pass

    def reader():
        line = None
        try:
            can_select = hasattr(select, "select") and sys.platform != "win32"
            if can_select:
                try:
                    fd = sys.stdin.fileno()
                except Exception:
                    can_select = False
            if can_select:
                while not cancel_ev.is_set():
                    try:
                        ready, _, _ = select.select([fd], [], [], 0.12)
                    except (OSError, ValueError):
                        break
                    if ready:
                        raw = sys.stdin.readline()
                        line = None if raw == "" else raw.rstrip("\r\n")
                        break
            else:
                raw = sys.stdin.readline()
                line = None if raw == "" else raw.rstrip("\r\n")
        except (EOFError, OSError):
            line = None
        if not cancel_ev.is_set() and not loop.is_closed():
            loop.call_soon_threadsafe(lambda: fut.done() or fut.set_result(line))

    t = threading.Thread(target=reader, daemon=True)
    t.start()
    try:
        if stop is None:
            res = await fut
            if res is None:
                raise _ShutdownRequested("eof")
            return res

        stop_task = asyncio.create_task(stop.wait())
        done_set, pending = await asyncio.wait({fut, stop_task}, return_when=asyncio.FIRST_COMPLETED)
        for pt in pending:
            pt.cancel()
        if stop_task in done_set or stop.is_set():
            cancel_ev.set()
            raise _ShutdownRequested("stop_set")
        res = fut.result()
        if res is None:
            stop.set()
            raise _ShutdownRequested("eof")
        return res
    finally:
        cancel_ev.set()


def start_input_thread(loop, queue, stop=None):
    """Reads what you type in Terminal without blocking the checks; EOF triggers clean shutdown."""
    def reader():
        while True:
            try:
                line = sys.stdin.readline()
            except Exception:
                line = ""
            if line == "":
                if not loop.is_closed():
                    loop.call_soon_threadsafe(queue.put_nowait, None)
                    if stop is not None:
                        loop.call_soon_threadsafe(stop.set)
                break
            if not loop.is_closed():
                loop.call_soon_threadsafe(queue.put_nowait, line.strip())
    threading.Thread(target=reader, daemon=True).start()


async def command_listener(queue, control, stop, done):
    while True:
        line = await queue.get()
        if line is None:
            control["force_quit"] = True
            stop.set()
            cancel_active_time_tasks(control)
            return
        raw_words = line.split()
        words = [w.lower() for w in raw_words]
        if not words:
            continue
        cmd = {"pause": "p", "resume": "r", "hold": "h", "quit": "q", "exit": "q", "？": "?"}.get(words[0], words[0])
        if cmd.isdigit() and len(cmd) >= 4:          # a 4-digit number is a ROOM number (targets are small)
            words, cmd = ["room", cmd], "room"

        pending = control.get("confirm")               # a question about a booked room is open
        if pending and not pending["future"].done():
            if pending.get("multi"):
                items_p = pending.get("items") or []
                all_ids_p = {r["acc_id"] for r in items_p}
                if cmd in ("y", "yes", "keep", "all"):
                    pending["future"].set_result(set(all_ids_p))
                    print("OK - 保留全部待确认房间。")
                    continue
                if cmd in ("n", "no", "cancel", "none"):
                    pending["future"].set_result(set())
                    print("OK - 取消全部待确认房间。")
                    continue
                # Match specific account IDs (e.g. `1`, `2`, `1 2`, `账2`) or room numbers (e.g. `1842`)
                raw_toks = [re.sub(r"^(账|号|房)", "", w) for w in raw_words]
                picked_ids = set()
                for tk in raw_toks:
                    if not tk.isdigit():
                        continue
                    for r in items_p:
                        if str(r["acc_id"]) == tk or str(r["val"]) == tk:
                            picked_ids.add(r["acc_id"])
                if picked_ids:
                    pending["future"].set_result(picked_ids)
                    kept_s = ", ".join(f"账{r['acc_id']}=房{r['val']}" for r in items_p if r["acc_id"] in picked_ids)
                    print(f"OK - 仅保留: {kept_s}，取消其余。")
                    continue
            else:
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
            if control.get("diag"): control["diag"].log_state("paused", "cmd")
            print(">> paused")
        elif cmd in ("h", "hold"):
            control["paused"] = True
            control["hold"] = True
            cancel_active_time_tasks(control)
            print(">> hold")
        elif cmd == "r":
            control["paused"] = False
            control["hold"] = False
            control["next_window"] = None
            control["reread"] = True        # you may have changed times by hand: read them again
            ae_r = control.get("api_engine")
            if ae_r and ae_r.get("status") == "cooldown":
                ae_r["retry_at"] = 0.0
                check_api_auto_recover(control)
            reset_salvo_round(control)
            control["booking"] = False
            if control.get("diag"): control["diag"].log_state("resumed", "cmd")
            print(">> resumed")
        elif cmd in ("pt", "peaktarget", "peak_target"):
            if len(words) > 1 and words[1].isdigit() and int(words[1]) >= 1:
                new_pt = int(words[1])
                control["peak_target"] = new_pt
                control["wrong_rooms"] = 0
                remember(control, peak_target=new_pt)
                print(f">> peak target: {new_pt}")
            else:
                print(f"当前高峰目标: {control.get('peak_target', 1)} | 用法:  pt <正整数>  (如 pt 3)")
        elif (cmd in ("t", "target") and len(words) > 1 and words[1].isdigit()) or cmd.isdigit():
            new_t = int(words[1]) if not cmd.isdigit() else int(cmd)
            if new_t < 1:
                print("Target must be >= 1.")
                continue
            control["wrong_rooms"] = 0
            if control.get("peak"):
                control["peak_target"] = new_t
                remember(control, peak_target=new_t)
                print(f">> peak target: {new_t}")
            else:
                control["target"] = new_t
                control["manual_target_override"] = True
                remember(control, target=new_t)
                print(f">> target: {new_t}")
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
        elif cmd in ("ptabs", "ptab", "peaktabs", "peak_tabs"):
            cur_n = len(control.get("chosen") or [])
            cur_pt = desired_peak_tabs(control)
            if len(words) < 2:
                pm = "自动" if control.get("peak_tabs_mode", "auto") == "auto" else "手动"
                nm = "自动" if control.get("tabs_mode", "auto") == "auto" else "手动"
                print(f"高峰页数: {cur_pt} ({pm}) | 普通页数: {desired_normal_tabs(control)} ({nm}) | 当前存活: {cur_n}")
                print("用法:  ptabs auto  |  ptabs 20  |  ptabs +4  |  ptabs -2")
                continue
            arg = words[1]
            control["manual_close_hold"] = False
            if arg == "auto":
                control["peak_tabs_mode"] = "auto"
                control["peak_tabs"] = AUTO_TABS_BROWSER
                remember(control, peak_tabs_mode="auto", peak_tabs=AUTO_TABS_BROWSER)
                if control.get("peak"):
                    print(f">> peak tabs: auto ({AUTO_TABS_BROWSER})")
                    if control.get("ctx") is not None and control.get("chosen") is not None and AUTO_TABS_BROWSER != cur_n:
                        asyncio.create_task(adjust_live_tabs(AUTO_TABS_BROWSER, control))
                else:
                    print(f">> peak tabs: auto ({AUTO_TABS_BROWSER}) · 进入高峰生效")
                continue
            if arg.startswith(("+", "-")) and arg[1:].isdigit():
                base_n = cur_n if control.get("peak") else cur_pt
                new_n = base_n + int(arg)
            elif arg.isdigit():
                new_n = int(arg)
            else:
                print("用法:  ptabs auto  |  ptabs 20  |  ptabs +4  |  ptabs -2")
                continue
            new_n = max(1, min(30, new_n))
            control["peak_tabs_mode"] = "manual"
            control["peak_tabs"] = new_n
            remember(control, peak_tabs_mode="manual", peak_tabs=new_n)
            if control.get("peak"):
                if new_n == cur_n:
                    print(f">> peak tabs: {cur_n} (manual)")
                elif control.get("ctx") is None or control.get("chosen") is None:
                    print("Browser is not ready yet.")
                else:
                    print(f">> peak tabs: {new_n} (manual)")
                    asyncio.create_task(adjust_live_tabs(new_n, control))
            else:
                print(f">> peak tabs: {new_n} (manual) · 进入高峰生效")
        elif cmd in ("tabs", "tab"):
            cur_n = len(control.get("chosen") or [])
            in_peak_now = bool(control.get("peak"))
            if len(words) < 2:
                nm = "自动" if control.get("tabs_mode", "auto") == "auto" else "手动"
                pm = "自动" if control.get("peak_tabs_mode", "auto") == "auto" else "手动"
                print(f"当前存活: {cur_n}页 | 普通页数: {desired_normal_tabs(control)} ({nm}) | 高峰页数: {desired_peak_tabs(control)} ({pm})")
                print("用法:  tabs auto / <数> / +N / -N  |  ptabs auto / <数> (单独设高峰页数)")
                continue
            arg = words[1]
            control["manual_close_hold"] = False
            if arg == "auto":
                if in_peak_now:
                    control["peak_tabs_mode"] = "auto"
                    control["peak_tabs"] = AUTO_TABS_BROWSER
                    remember(control, peak_tabs_mode="auto", peak_tabs=AUTO_TABS_BROWSER)
                    target_auto = AUTO_TABS_BROWSER
                    print(f">> peak tabs: auto ({target_auto})")
                else:
                    control["tabs_mode"] = "auto"
                    target_auto = desired_normal_tabs(control)
                    control["normal_tabs"] = target_auto
                    remember(control, tabs_mode="auto", tabs=target_auto)
                    print(f">> tabs: auto ({target_auto})")
                if control.get("ctx") is not None and control.get("chosen") is not None and target_auto != cur_n:
                    asyncio.create_task(adjust_live_tabs(target_auto, control))
                continue
            if arg.startswith(("+", "-")) and arg[1:].isdigit():
                new_n = cur_n + int(arg)
            elif arg.isdigit():
                new_n = int(arg)
            else:
                print("用法:  tabs auto  |  tabs 10  |  tabs +3  |  tabs -2")
                continue
            new_n = max(1, min(30, new_n))
            if in_peak_now:
                control["peak_tabs_mode"] = "manual"
                control["peak_tabs"] = new_n
                remember(control, peak_tabs_mode="manual", peak_tabs=new_n)
                lbl = "peak tabs"
            else:
                control["tabs_mode"] = "manual"
                control["normal_tabs"] = new_n
                remember(control, tabs_mode="manual", tabs=new_n)
                lbl = "tabs"
            if new_n == cur_n:
                print(f">> {lbl}: {cur_n} (manual)")
            elif control.get("ctx") is None or control.get("chosen") is None:
                print("Browser is not ready yet.")
            else:
                print(f">> {lbl}: {new_n} (manual)")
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
                print(f">> conc: auto ({eff})")
            elif arg.isdigit():
                val = max(0, min(30, int(arg)))
                control["concurrency_mode"] = "manual"
                control["concurrency"] = val
                apply_concurrency(control)
                remember(control, concurrency_mode="manual", concurrency=val)
                print(f">> conc: {val}")
            else:
                print("Type:  conc auto  |  conc 0 (unlimited)  |  conc 8")
        elif cmd in ("api", "direct"):
            if len(words) < 2:
                print(f"Direct API status: {api_status_text(control)} | Type:  api auto  |  api on  |  api off")
                continue
            arg = words[1]
            if arg in ("off", "no", "0"):
                control["api_mode"] = "off"
                invalidate_api_template(control, "manual_off", keep_sniffer=True)
                remember(control, api_mode="off")
                print(">> api off · tab on")
                if control.get("tabs_mode", "auto") == "auto" and len(control.get("chosen") or []) < AUTO_TABS_BROWSER:
                    maybe_autoscale_tabs(control, time.monotonic())
            elif arg in ("auto", "on", "y", "yes", "1"):
                control["api_mode"] = "auto"
                invalidate_api_template(control)
                remember(control, api_mode="auto")
                print(">> api: auto")
            else:
                print("Type:  api auto  |  api on  |  api off")
        elif cmd in ("mag", "magazine", "queue"):
            if len(words) < 2:
                print("\n" + format_api_magazine_status(control) + "\n")
                continue
            if words[1].isdigit() and 0 <= int(words[1]) <= 10:
                new_q = int(words[1])
                control["api_queue_size"] = new_q
                remember(control, api_queue_size=new_q)
                if new_q == 0:
                    cancel_api_magazine_loader(control)
                    (control.get("api_engine") or {}).setdefault("queue", {}).clear()
                    print(">> mag: 0 (已关闭API弹夹预抓)")
                else:
                    print(f">> mag: {new_q} (后续 {new_q} 个时段将自动预抓待命)")
            else:
                print("用法:  mag <0..10>  (默认 5，输入 mag 查看当前弹夹状态)")
        elif cmd in ("pools", "pool"):
            if len(words) < 2:
                print(f"Current pools: {control.get('pools', 1)} ({control.get('pools', 1)*6} HTTP/1.1 sockets) | "
                      f"Type:  pools 5  (split tabs into 5 independent BrowserContexts, no re-login)")
                continue
            if words[1].isdigit() and 1 <= int(words[1]) <= 8:
                asyncio.create_task(rebuild_multi_context_pools(int(words[1]), control))
            else:
                print("Type:  pools <1..8>  (for example: pools 5)")
        elif cmd in ("log", "diag"):
            diag = control.get("diag")
            if not diag:
                print("Diagnostic logger is not initialized yet.")
                continue
            if len(words) > 1 and words[1] == "open":
                try:
                    if sys.platform == "darwin":
                        subprocess.Popen(["open", "-R", diag.latest_path])
                    elif sys.platform == "win32":
                        subprocess.Popen(["explorer", "/select,", diag.latest_path])
                    print(f"Opened diagnostic log location: {diag.latest_path}")
                except Exception as e:
                    print(f"Log file: {diag.latest_path} ({e})")
            else:
                print("\n" + diag.summary_text(control, window_sec=15.0) + "\n")
        elif cmd == "rate":
            usable_n = max(1, sum(
                1 for n, _ in (control.get("chosen") or [])
                if n not in control["dead"] and n not in control["locked"]
            ))
            if len(words) < 2:
                g = boost_gap(control, usable_n)
                print(f"Target rate: mode={control.get('rate_mode', 'auto')} | effective={1.0/g:.1f}/s (gap {g:.2f}s) | "
                      f"Type:  rate auto  |  rate 8  |  rate max")
                continue
            arg = words[1]
            if arg == "auto":
                control["rate_mode"] = "auto"
                control["target_rate"] = None
                control["gap_mode"] = "auto"
                control["manual_gap"] = None
                remember(control, rate_mode="auto", target_rate="", gap_mode="auto", manual_gap="")
                g = boost_gap(control, usable_n)
                print(f">> rate: auto ({1.0/g:.1f}/s)")
            elif arg == "max":
                control["rate_mode"] = "max"
                control["target_rate"] = None
                control["gap_mode"] = "auto"
                control["manual_gap"] = None
                remember(control, rate_mode="max", target_rate="", gap_mode="auto", manual_gap="")
                print(">> rate: max")
            else:
                try:
                    rval = float(arg)
                except ValueError:
                    rval = -1.0
                if 0.5 <= rval <= 25.0:
                    control["rate_mode"] = "manual"
                    control["target_rate"] = rval
                    control["gap_mode"] = "auto"
                    control["manual_gap"] = None
                    remember(control, rate_mode="manual", target_rate=f"{rval:g}", gap_mode="auto", manual_gap="")
                    print(f">> rate: {rval:g}/s")
                else:
                    print("Type:  rate auto  |  rate max  |  rate <0.5..25>  (for example: rate 8)")
        elif cmd in ("inflight", "inf"):
            usable_n = max(1, sum(
                1 for n, _ in (control.get("chosen") or [])
                if n not in control["dead"] and n not in control["locked"]
            ))
            if len(words) < 2:
                eff_inf = effective_inflight(control, usable_n)
                rate_5s, max_gap_10s = return_metrics(control, time.monotonic())
                mode_lbl = ("auto (留2热备)" if control.get("inflight_mode", "auto") == "auto"
                            else ("manual 0 (unlimited)" if control.get("inflight", 0) == 0 else "manual"))
                print(f"In-flight: {mode_lbl} (active {control.get('checking', 0)}/{eff_inf}) | "
                      f"query P75={query_rtt_p75(control):.1f}s | 5s rate={rate_5s:.1f}/s | max gap={max_gap_10s:.1f}s")
                print("Type:  inflight auto  |  inflight 0 (unlimited)  |  inflight 20")
                continue
            arg = words[1]
            if arg == "auto":
                control["inflight_mode"] = "auto"
                remember(control, inflight_mode="auto")
                print(f">> inflight: auto ({effective_inflight(control, usable_n)})")
            elif arg.isdigit():
                val = max(0, min(60, int(arg)))
                control["inflight_mode"] = "manual"
                control["inflight"] = val
                remember(control, inflight_mode="manual", inflight=val)
                print(f">> inflight: {val}")
            else:
                print("Type:  inflight auto  |  inflight 0 (unlimited)  |  inflight 20")
        elif cmd == "gap":
            usable_n = max(1, sum(
                1 for n, _ in (control.get("chosen") or [])
                if n not in control["dead"] and n not in control["locked"]
            ))
            if len(words) < 2:
                live_g = boost_gap(control, usable_n)
                mode_lbl = "manual" if control.get("gap_mode") == "manual" else "auto"
                print(f"Boost launch gap: {mode_lbl} ({live_g:.2f}s) | Type:  gap auto  |  gap 0.15")
                continue
            arg = words[1]
            if arg == "auto":
                control["gap_mode"] = "auto"
                control["manual_gap"] = None
                control["rate_mode"] = "auto"
                control["target_rate"] = None
                remember(control, gap_mode="auto", manual_gap="", rate_mode="auto", target_rate="")
                print(f">> gap: auto ({boost_gap(control, usable_n):.2f}s)")
            else:
                try:
                    gval = float(arg)
                except ValueError:
                    gval = -1.0
                if 0.04 <= gval <= 5.0:
                    control["gap_mode"] = "manual"
                    control["manual_gap"] = gval
                    control["rate_mode"] = "auto"
                    control["target_rate"] = None
                    remember(control, gap_mode="manual", manual_gap=f"{gval:.2f}", rate_mode="auto", target_rate="")
                    print(f">> gap: {gval:.2f}s")
                else:
                    print("Type:  gap auto  |  gap <seconds between 0.04 and 5.0>  (for example: gap 0.15)")
        elif cmd == "floor":
            if len(words) > 1 and words[1] in ("any", "off", "none"):
                control["floor"] = None
                remember(control, floor="any")
                print(">> floor: any")
            elif len(words) > 1 and words[1].isdigit():
                control["floor"] = words[1]
                remember(control, floor=words[1])
                print(f">> floor: {words[1]}")
            else:
                print("Type:  floor 18   (or  floor any)")
        elif cmd == "peak":
            arg = words[1] if len(words) > 1 else "on"
            if arg in ("t", "target") and len(words) > 2 and words[2].isdigit() and int(words[2]) >= 1:
                new_pt = int(words[2])
                control["peak_target"] = new_pt
                control["wrong_rooms"] = 0
                remember(control, peak_target=new_pt)
                print(f">> peak target: {new_pt}")
                continue
            if arg in ("tabs", "tab") and len(words) > 2:
                sub = words[2]
                control["manual_close_hold"] = False
                cur_n = len(control.get("chosen") or ())
                if sub == "auto":
                    control["peak_tabs_mode"] = "auto"
                    control["peak_tabs"] = AUTO_TABS_BROWSER
                    remember(control, peak_tabs_mode="auto", peak_tabs=AUTO_TABS_BROWSER)
                    new_ptabs = AUTO_TABS_BROWSER
                elif sub.isdigit() and 1 <= int(sub) <= 30:
                    new_ptabs = int(sub)
                    control["peak_tabs_mode"] = "manual"
                    control["peak_tabs"] = new_ptabs
                    remember(control, peak_tabs_mode="manual", peak_tabs=new_ptabs)
                else:
                    print("用法:  peak tabs auto  |  peak tabs 20  (或简写 ptabs 20)")
                    continue
                if control.get("peak") and control.get("ctx") is not None and new_ptabs != cur_n:
                    print(f">> peak tabs: {new_ptabs}")
                    asyncio.create_task(adjust_live_tabs(new_ptabs, control))
                else:
                    print(f">> peak tabs: {new_ptabs}" + ("" if control.get("peak") else " · 进入高峰生效"))
                continue
            was_peak = bool(control.get("peak"))
            control["next_window"] = None
            control["peak_by_auto"] = False
            if arg in ("off", "no", "0"):
                control["peak"] = False
                control["peak_auto"] = False
                remember(control, peak="n", peak_auto="n")
                if was_peak:
                    maybe_autoscale_tabs(control, time.monotonic())
                print(f">> peak: off (target {control['target']} · 普通页数 {desired_normal_tabs(control)})")
            elif arg == "auto":
                control["peak"] = False
                control["peak_auto"] = True
                control["zero_count"] = 0
                remember(control, peak="n", peak_auto="y")
                if was_peak:
                    maybe_autoscale_tabs(control, time.monotonic())
                print(f">> peak: auto (t={control['target']}/{desired_normal_tabs(control)}页, pt={control.get('peak_target', 1)}/{desired_peak_tabs(control)}页)")
            else:
                if arg.isdigit() and int(arg) >= 1:
                    control["peak_target"] = int(arg)
                    remember(control, peak_target=control["peak_target"])
                control["peak"] = True
                invalidate_api_template(control, "peak_mode_tab_only", keep_sniffer=True)
                remember(control, peak="n")
                pt_n = desired_peak_tabs(control)
                maybe_autoscale_tabs(control, time.monotonic())
                print(f">> peak: on (纯Tab · target {control.get('peak_target', 1)} · 峰页 {pt_n})")
        elif cmd == "daily":
            arg = words[1] if len(words) > 1 else ""
            if arg in ("off", "no", "none"):
                control["daily_time"] = None
                remember(control, daily="")
                print(">> daily: off")
            elif parse_clock(arg):
                control["daily_time"] = parse_clock(arg)
                remember(control, daily=control["daily_time"])
                try:
                    _start_caffeinate()
                except Exception:
                    pass
                print(f">> daily: {control['daily_time']}")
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
                print(">> notify: off")
            else:
                raw_key = " ".join(raw_words[1:]).strip()
                NOTIFY["bark"], NOTIFY["ntfy"] = parse_notify(raw_key)
                remember(control, notify=raw_key)
                notify("琴房监控", "Notifications updated 通知已更新 ✅", "timeSensitive")
                print(">> notify: on")
        elif cmd in ("stagger", "group"):
            if len(words) < 2:
                st = "ON (2 groups, 5 min apart)" if control.get("stagger") else "OFF (all tabs same slot)"
                print(f"Stagger: {st} | Type:  stagger on  |  stagger off")
                continue
            arg = words[1]
            if arg in ("on", "y", "yes", "1"):
                apply_stagger_setting(control, True)
                print(">> stagger: on")
                if control.get("auto_setup", True) and not control.get("hold"):
                    base_now = _current_base_start(control)
                    request_retime(control, base_now)
                    pass
            elif arg in ("off", "n", "no", "0"):
                apply_stagger_setting(control, False)
                print(">> stagger: off")
                if control.get("auto_setup", True) and not control.get("hold"):
                    base_now = _current_base_start(control)
                    request_retime(control, base_now)
                    pass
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
                print(">> setup: on")
            elif arg in ("off", "n", "no", "0"):
                control["auto_setup"] = False
                remember(control, auto="n")
                print(">> setup: off")
            else:
                print("Type:  setup on   or   setup off")
        elif cmd in ("links", "accounts", "acc"):
            print("\n" + format_links_status(control) + "\n")
        elif cmd in ("addlink", "addlinks", "addurl"):
            new_urls = extract_urls_from_text(" ".join(raw_words[1:]))
            if not new_urls:
                print("用法:  link add <链接1> [链接2 ...]  (不限个数)")
                continue
            asyncio.create_task(add_extra_links_live(new_urls, control))
        elif cmd in ("dellink", "rmlink"):
            if len(words) > 1 and words[1].isdigit():
                asyncio.create_task(remove_extra_link_live(int(words[1]), control))
            else:
                print("用法:  link del <编号>  (例如 link del 2)")
        elif cmd == "salvo":
            if len(words) < 2:
                print(f"当前多号策略: {describe_salvo_plan(control)} | 用法:  salvo sync (提前/同点齐射，推荐)  |  salvo spread (梯队包抄)")
                continue
            if words[1] in ("sync", "all", "same"):
                control["salvo_mode"] = "sync"
                remember(control, salvo_mode="sync")
                print(f">> salvo: {describe_salvo_plan(control)}")
            elif words[1] in ("spread", "echelon", "stagger"):
                control["salvo_mode"] = "spread"
                remember(control, salvo_mode="spread")
                print(f">> salvo: {describe_salvo_plan(control)}")
            else:
                print("用法:  salvo sync  |  salvo spread")
        elif cmd in ("other", "keepother", "extra"):
            if len(words) < 2:
                print(f"当前副房保留策略: {other_policy_label(control)} | 用法:  other ask (询问·超时退)  |  other keep (全留·帮朋友)  |  other cancel (自动退)")
                continue
            arg = words[1]
            if arg in ("ask", "confirm", "default"):
                control["other_policy"] = "ask"
                remember(control, other_policy="ask")
                print(f">> other: {other_policy_label(control)}")
            elif arg in ("keep", "all", "yes", "on", "friend"):
                control["other_policy"] = "keep"
                remember(control, other_policy="keep")
                print(f">> other: {other_policy_label(control)}")
            elif arg in ("cancel", "auto", "off", "no", "drop"):
                control["other_policy"] = "cancel"
                remember(control, other_policy="cancel")
                print(f">> other: {other_policy_label(control)}")
            else:
                print("用法:  other ask  |  other keep  |  other cancel")
        elif cmd == "friend":
            arg = words[1] if len(words) > 1 else ("off" if control.get("other_policy") == "keep" else "on")
            if arg in ("on", "y", "yes", "1", "keep"):
                control["other_policy"] = "keep"
                remember(control, other_policy="keep")
                print(">> friend: on (帮朋友约模式 · 所有约到的房间全部保留，不自动取消)")
            elif arg in ("off", "n", "no", "0", "ask"):
                control["other_policy"] = "ask"
                remember(control, other_policy="ask")
                print(">> friend: off (恢复默认 · 命中目标后副房询问且超时自动取消)")
            else:
                print("用法:  friend on (全部保留)  |  friend off (恢复询问)")
        elif cmd == "lead":
            if len(words) < 2 or not words[1].isdigit() or not (0 <= int(words[1]) <= 3):
                print(f"当前前哨提前量: +{control.get('salvo_lead', 1)} | 用法:  lead <0..3>  (推荐 lead 1)")
                continue
            lv = int(words[1])
            control["salvo_lead"] = lv
            remember(control, salvo_lead=lv)
            print(f">> lead: +{lv} · {describe_salvo_plan(control)}")
        elif cmd in ("url", "link", "website", "site", "web"):
            if len(raw_words) >= 2 and words[1] == "add":
                new_urls = extract_urls_from_text(" ".join(raw_words[2:]))
                if not new_urls:
                    print("用法:  link add <链接1> [链接2 ...]  (不限个数)")
                else:
                    asyncio.create_task(add_extra_links_live(new_urls, control))
                continue
            if len(raw_words) >= 2 and words[1] in ("del", "rm", "remove"):
                if len(words) >= 3 and words[2].isdigit():
                    asyncio.create_task(remove_extra_link_live(int(words[2]), control))
                else:
                    print("用法:  link del <编号>  (例如 link del 2)")
                continue
            if len(raw_words) >= 2 and words[1] == "clear":
                asyncio.create_task(clear_extra_links_live(control))
                continue
            if len(raw_words) < 2:
                print("\n" + format_links_status(control) + "\n")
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
                print(">> room: any")
            elif len(words) > 1 and words[1].isdigit() and 3 <= len(words[1]) <= 5:
                control["room"] = words[1]
                control["wrong_rooms"] = 0
                _precal_state(control)["done_key"] = None
                _precal_state(control)["announced_skip_key"] = None
                _precal_state(control)["announced_need_key"] = None
                remember(control, room=words[1])
                print(f">> room: {words[1]}")
                if control.get("total_rooms") is not None:
                    on_total_rooms_updated(control, control["total_rooms"], None)
            else:
                print("Type:  room 1841   (or  room off  for any room)")
        elif cmd in ("precal", "cal", "calibrate", "verify"):
            if len(words) < 2 or words[1] in ("status", "info"):
                print("\n" + precal_status_text(control, verbose=True) + "\n")
                continue
            arg = words[1]
            if arg in ("on", "y", "yes", "1"):
                control["precal_mode"] = "on"
                _precal_state(control)["done_key"] = None
                remember(control, precal_mode="on")
                print(">> precal: on (每次满足稳定下降条件自动提前预约校验琴房号)")
            elif arg == "auto":
                control["precal_mode"] = "auto"
                _precal_state(control)["announced_skip_key"] = None
                _precal_state(control)["announced_need_key"] = None
                remember(control, precal_mode="auto")
                print(">> precal: auto (总数变化时自动提前校验，未变化则跳过)")
                if control.get("total_rooms") is not None:
                    on_total_rooms_updated(control, control["total_rooms"], None)
            elif arg in ("off", "n", "no", "0"):
                control["precal_mode"] = "off"
                remember(control, precal_mode="off")
                print(">> precal: off (已关闭提前预约校验)")
            elif arg in ("clear", "reset"):
                control["precal_memory"] = {}
                _precal_state(control)["done_key"] = None
                save_precal_memory(control)
                print(">> precal: 已清空历史校验记忆")
            else:
                print("用法:  precal on  |  precal auto  |  precal off  |  precal clear")
        elif cmd in ("date", "d"):
            cur_d = control.get("booking_date") or datetime.now().date()
            if len(words) < 2:
                print(f"当前预约日期: {fmt_date_short(cur_d)} ({fmt_date_cn(cur_d)}) | "
                      f"用法:  date tomorrow  |  date today  |  date 11-28")
                continue
            new_d = parse_booking_date(words[1], datetime.now())
            if new_d is None:
                print("请输入日期，如:  date tomorrow  /  date today  /  date 11-28")
                continue
            now_dt = datetime.now()
            earliest = earliest_slot_for_date(now_dt, new_d)
            if earliest is None:
                print(f"{fmt_date_short(new_d)} 在 {LATEST_END} 前已无可用时段。")
                continue
            control["booking_date"] = new_d
            control["dead"].clear()
            control["date_exhausted"] = False
            # If user passed a time too (e.g. `date tomorrow 07:00`), honor it; else default to 07:00 for future date
            chosen_start = None
            if len(words) > 2:
                chosen_start, err = check_start_choice(words[2], now_dt, booking_date=new_d)
                if not chosen_start:
                    print(err)
                    continue
            if chosen_start is None:
                chosen_start = EARLIEST_START if new_d > now_dt.date() else earliest
            interrupted = request_retime(control, chosen_start)
            print(f">> date: {fmt_date_short(new_d)} {chosen_start}")
        elif cmd in ("s", "start") and len(words) > 1:
            start, err = check_start_choice(words[1], datetime.now(), booking_date=control.get("booking_date"))
            if start:
                interrupted = request_retime(control, start)
                print(f">> start: {start}")
            else:
                print(err)
        elif cmd == "q":
            print(">> quit")
            stop.set()
            cancel_active_time_tasks(control)
            return
        else:
            print(format_dashboard(control))


SPEED_RANK = {"slow": 0, "seq": 1, "boost": 2}
SPEED_TEXT = {"slow": "slow", "seq": "normal", "boost": "boost"}


def _percentile(values, q):
    if not values:
        return FIRST_GUESS_CYCLE
    s = sorted(values)
    idx = min(len(s) - 1, max(0, int(round((len(s) - 1) * q))))
    return s[idx]


def note_check_time(control, seconds):
    """Remember total check cycle duration (rolling window)."""
    times = control.setdefault("check_times", [])
    times.append(seconds)
    del times[:-ROLLING_CHECKS]


def average_check_time(control):
    """Average of recent total check cycle durations."""
    times = control.get("check_times") or []
    return sum(times) / len(times) if times else FIRST_GUESS_CYCLE


def query_rtt_p75(control):
    """75th-percentile of pure query RTT (click -> popup number), resisting single-wave spikes."""
    rtts = control.get("query_rtts") or []
    if rtts:
        return _percentile(rtts, 0.75)
    return average_check_time(control)


def _max_1s_burst(timestamps, window_start):
    """Maximum number of returns falling inside any 1.0-second sliding window since `window_start`."""
    pts = [t for t in timestamps if t >= window_start]
    if not pts:
        return 0
    best = 1
    left = 0
    for right, ts in enumerate(pts):
        while ts - pts[left] > 1.0:
            left += 1
        if right - left + 1 > best:
            best = right - left + 1
    return best


def return_metrics(control, now=None):
    """Return (returns_per_sec_over_5s, max_silence_gap_over_10s)."""
    if now is None:
        now = time.monotonic()
    rts = control.get("return_times") or []
    recent_5 = [t for t in rts if now - t <= 5.0]
    rate_5s = len(recent_5) / 5.0
    recent_10 = [t for t in rts if now - t <= 10.0]
    gaps = [b - a for a, b in zip(recent_10, recent_10[1:])]
    if recent_10 and control.get("mode") == "boost" and not control.get("paused") and not control.get("hold"):
        gaps.append(max(0.0, now - recent_10[-1]))
    max_gap = max(gaps) if gaps else 0.0
    return rate_5s, max_gap


def effective_inflight(control, usable_n):
    """Effective maximum concurrent in-flight queries for Boost mode.
    In API mode: up to 32 concurrent HTTP sockets (auto=16 to avoid server queueing).
    In Browser auto mode: targets Little's Law sweet spot (10 * pools, backing off to 8 * pools
    if RTT P75 >= 3.6s) so throughput stays at the server ceiling (~3.6-3.8/s/pool) while
    keeping RTT crisp (~2.6-3.0s) instead of spiraling into 4.5-8.9s queueing spikes."""
    usable_n = max(1, int(usable_n))
    api_active = is_api_allowed(control) and (control.get("api_engine") or {}).get("status") == "active"
    mode = control.get("inflight_mode", "auto")
    if mode == "manual":
        val = int(control.get("inflight", 0) or 0)
        cap = 32 if api_active else usable_n
        return cap if val <= 0 else min(cap, val)
    if api_active:
        rtts = control.get("query_rtts") or []
        if len(rtts) >= 8 and query_rtt_p75(control) >= 3.2:
            return 10
        return 14
    pools = max(1, int(control.get("pools", 1) or 1))
    rtts = control.get("query_rtts") or []
    per_pool = 8 if (len(rtts) >= 8 and query_rtt_p75(control) >= 3.6) else 10
    pool_sweet_spot = per_pool * pools
    if usable_n >= 6:
        return max(4, min(usable_n - STANDBY_TABS_RESERVE, pool_sweet_spot))
    return usable_n


def note_query_return(control, rtt, now=None):
    """Record pure query RTT and return timestamp for metrics & diagnostics."""
    if now is None:
        now = time.monotonic()
    rtts = control.setdefault("query_rtts", [])
    rtts.append(rtt)
    del rtts[:-ROLLING_CHECKS]

    rts = control.setdefault("return_times", [])
    rts.append(now)
    cutoff = now - 20.0
    if rts and rts[0] < cutoff:
        del rts[:next((i for i, t in enumerate(rts) if t >= cutoff), len(rts))]
    control["last_return_at"] = now


def boost_gap(control, n_tabs, inflight_limit=None):
    """Strategy 4: Target-rate deadline pacing. Never artificially throttles 30 tabs down to slow speed."""
    if control.get("rate_mode") == "max":
        return BOOST_MIN_GAP
    if control.get("rate_mode") == "manual" and (control.get("target_rate") or 0) > 0:
        return max(BOOST_MIN_GAP, 1.0 / float(control["target_rate"]))
    if control.get("gap_mode") == "manual" and (control.get("manual_gap") or 0) > 0:
        return float(control["manual_gap"])

    api_active = is_api_allowed(control) and (control.get("api_engine") or {}).get("status") == "active"
    if api_active:
        return max(BOOST_MIN_GAP, 1.0 / DEFAULT_API_RATE)

    eff_n = inflight_limit if inflight_limit is not None else effective_inflight(control, n_tabs)
    rtts = control.get("query_rtts") or []
    # Pace evenly across observed median RTT (no forced 5/s over-drive floor that jams the queue!)
    rtt_ref = _percentile(rtts, 0.50) if len(rtts) >= 4 else (rtts[-1] if rtts else 2.6)
    est_rate = eff_n / max(1.0, rtt_ref)
    est_rate = max(1.0 / BOOST_MAX_GAP, min(DEFAULT_BROWSER_RATE_MAX, est_rate))
    return min(BOOST_MAX_GAP, max(BOOST_MIN_GAP, 1.0 / est_rate))


def record_reading(control, value):
    """Remember every number that was read (about the last 5 minutes) & update pre-cal trend tracker."""
    now = time.monotonic()
    control["last_remaining"] = value
    control["history"] = [(t, v) for t, v in control["history"] if now - t <= 300] + [(now, value)]
    update_cal_tracker(control, value, now_m=now)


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
    if last == 0 and target > 3:
        return "slow", note
    abs_dist = abs(distance)
    if abs_dist < BOOST_MARGIN or (eta is not None and eta < AUTO_BOOST_ETA):
        return "boost", note
    if abs_dist < SLOW_MARGIN or (eta is not None and eta < AUTO_SEQ_ETA):
        return "seq", note
    return "slow", note


def decide_speed(control):
    """The speed wanted right now: your manual choice, or the automatic decision."""
    if control["peak"]:
        if control["speed"] != "auto":
            return control["speed"], "your choice"
        if is_peak_extended(control):
            rem = control.get("last_remaining")
            pt = active_target(control)
            if rem is not None and (rem - pt) >= 3:
                return "seq", f"peak extend: rem={rem}, pt={pt} (light watch)"
            return "boost", f"peak extend: rem={rem}, pt={pt} (near target)"
        return "boost", "peak mode: release window"
    if control["speed"] != "auto":
        return control["speed"], "your choice"
    return auto_speed(control["history"], active_target(control), time.monotonic())


def set_speed(control, speed):
    control["speed"] = speed
    print(f">> speed: {'auto' if speed == 'auto' else SPEED_TEXT[speed]}")


def slot_start_dt(hhmm, now, booking_date=None):
    """`booking_date` (defaults to today) + a 'HH:MM' start time."""
    h, m = map(int, hhmm.split(":"))
    d = booking_date if booking_date is not None else now.date()
    return datetime(d.year, d.month, d.day, h, m, 0)


def is_due(control, tab_no, seconds_early=0):
    """True when the system clock has reached (or is about to reach) this tab's start time on booking_date."""
    slot = control["slots"].get(tab_no)
    if not slot:
        return False
    now = datetime.now()
    return now >= slot_start_dt(slot[0], now, control.get("booking_date")) - timedelta(seconds=seconds_early)


def earliest_active_slot(control, snapshot_chosen=None):
    """Return the earliest non-expired `(start_hhmm, end_hhmm)` slot among all live unlocked tabs (or None)."""
    chosen = snapshot_chosen if snapshot_chosen is not None else list(control.get("chosen") or ())
    slots = control.get("slots") or {}
    dead = control.get("dead") or ()
    locked = control.get("locked") or ()
    manual = control.get("manual") or ()
    cands = []
    loader_no = (control.get("api_engine") or {}).get("queue_loader_tab")
    for n, _ in chosen:
        if n in dead or n in locked or n in manual or n == loader_no:
            continue
        rng = slots.get(n)
        if rng and not is_due(control, n, SHIFT_LEAD_SECONDS):
            cands.append((to_min(rng[0]), rng))
    if not cands:
        return None
    cands.sort(key=lambda x: x[0])
    return cands[0][1]


def primary_slot_tabs(control, snapshot_chosen=None):
    """Return the set of usable tab numbers sitting on the EARLIEST non-expired active slot
    (i.e. the user's exact target start time, NEVER a +5m stagger/relay tab while the target slot is active)."""
    chosen = snapshot_chosen if snapshot_chosen is not None else list(control.get("chosen") or ())
    slots = control.get("slots") or {}
    dead = control.get("dead") or ()
    locked = control.get("locked") or ()
    manual = control.get("manual") or ()
    cands = []
    loader_no = (control.get("api_engine") or {}).get("queue_loader_tab")
    for n, _ in chosen:
        if n in dead or n in locked or n in manual or n == loader_no:
            continue
        rng = slots.get(n)
        if rng and not is_due(control, n, SHIFT_LEAD_SECONDS):
            cands.append((n, to_min(rng[0])))
    if not cands:
        group_b = control.get("group_b") or ()
        non_b = {n for n, _ in chosen if n not in dead and n not in locked and n not in manual and n not in group_b}
        return non_b or {n for n, _ in chosen if n not in dead and n not in locked and n not in manual}
    earliest_min = min(m for _, m in cands)
    return {n for n, m in cands if m == earliest_min}


def ensure_api_slot_matches_earliest(control, snapshot_chosen=None):
    """Strict guard: NEVER let Direct API keep polling a future or expired slot (e.g. 13:35)
    when live tabs have an earlier non-expired slot (e.g. 13:30)! Immediately invalidates API to re-capture."""
    ae = control.get("api_engine")
    if not ae or ae.get("status") != "active":
        return True
    sig = ae.get("slot_sig")
    api_slot = sig[1] if (sig and len(sig) >= 2) else None
    if not api_slot:
        return True
    now_dt = datetime.now()
    bdate = control.get("booking_date") or now_dt.date()
    # 1) API's own slot is expired/due -> try 0ms magazine hot-swap FIRST!
    if now_dt >= slot_start_dt(api_slot[0], now_dt, bdate) - timedelta(seconds=SHIFT_LEAD_SECONDS):
        if promote_queued_api(control, reason=f"时段 {api_slot[0]} 到期自动换弹"):
            return True
        invalidate_api_template(control, f"API时段 {api_slot[0]} 已临近到期，切换新时段")
        return False
    # 2) An earlier non-expired slot exists on live tabs!
    want_slot = earliest_active_slot(control, snapshot_chosen)
    if want_slot and to_min(want_slot[0]) < to_min(api_slot[0]):
        if promote_queued_api(control, reason=f"回退对齐最早时段 {want_slot[0]}", target_slot_sig=(bdate, want_slot)):
            return True
        print(f">> api slot mismatch ({api_slot[0]} != {want_slot[0]}) · re-capture")
        invalidate_api_template(control, f"API时段({api_slot[0]})超前于最早时段({want_slot[0]})")
        return False
    return True


def purge_dead_tab(control, tab_no=None, page=None, reason="manual_closed", announce=True):
    """Instantly & cleanly remove a manually closed or crashed tab from ALL runtime structures
    so the scheduler NEVER throws repeated TargetClosed errors on it."""
    if control is None:
        return False
    chosen = control.get("chosen")
    if chosen is None:
        return False
    removed_items = []
    for idx in range(len(chosen) - 1, -1, -1):
        n, pg = chosen[idx]
        if (tab_no is not None and n == tab_no) or (page is not None and pg is page):
            chosen.pop(idx)
            removed_items.append((n, pg))
    if not removed_items:
        return False

    busy = control.get("busy") or {}
    ae = control.get("api_engine") or {}
    diag = control.get("diag")
    for n, pg in removed_items:
        busy.pop(n, None)
        st = (control.get("shift_tasks") or {}).pop(n, None)
        if st and not st.done():
            st.cancel()
        for k in ("dead", "locked", "manual", "needs_reset", "group_b"):
            if k in control:
                control[k].discard(n)
        (control.get("slots") or {}).pop(n, None)
        (control.get("shift_by") or {}).pop(n, None)
        (control.get("tab_err_streak") or {}).pop(n, None)
        if control.get("armed_tab") == n:
            control["armed_tab"] = None
        if control.get("next_armed_tab") == n:
            control["next_armed_tab"] = None
        if ae.get("queue_loader_tab") == n:
            cancel_api_magazine_loader(control)
        detach_decrypt_host(control, pg, f"tab {n} {reason}")
        if ae.get("source_tab") == n:
            # Reassign source_tab to another live tab on the exact same slot if one exists!
            api_slot = (ae.get("slot_sig") or (None, None))[1]
            replacement = None
            for n2, _ in chosen:
                if api_slot is None or (control.get("slots") or {}).get(n2) == api_slot:
                    replacement = n2
                    break
            ae["source_tab"] = replacement
        if diag:
            diag.log_tab(n, reason, f"left={len(chosen)}")
        if reason == "manual_closed":
            control["manual_close_hold"] = True
        if announce and not control.get("force_quit") and not control.get("browser_closed"):
            print(f">> tab {n} {reason} (left: {len(chosen)})")
    control["reset_sched_idx"] = True
    return True


def sync_tabs_state(control, chosen, busy):
    """Fast synchronous sweep inside scheduler loop: purges any closed/crashed tabs and clears stale refs."""
    if not control or chosen is None:
        return
    for n, pg in list(chosen):
        try:
            closed = pg.is_closed()
        except Exception:
            closed = True
        if closed:
            purge_dead_tab(control, tab_no=n, page=pg, reason="closed_detected", announce=True)
    live_nos = {n for n, _ in chosen}
    if control.get("armed_tab") is not None and control["armed_tab"] not in live_nos:
        control["armed_tab"] = None
    if control.get("next_armed_tab") is not None and control["next_armed_tab"] not in live_nos:
        control["next_armed_tab"] = None
    ae = control.get("api_engine") or {}
    if ae.get("source_tab") is not None and ae["source_tab"] not in live_nos:
        ae["source_tab"] = None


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
    print(f"tab {tab_no}: slot end")


async def move_to(tab_no, page, control, new_start, why, parallel=True):
    """Set this tab to start at new_start, with the longest 预约时长 that still ends by 22:00.
    Interruptible: CancelledError propagates cleanly without pausing or alerting."""
    plan = plan_for_start(new_start)
    if plan is None:
        mark_finished(control, tab_no)
        return False
    new_s, new_e, dur_text = plan
    t0 = time.monotonic()

    bdate = control.get("booking_date")

    async def do_move():
        st_h = await check_page_health(page)
        if st_h.get("status") != "ready":
            ok_r = await ensure_booking_page_ready(page, control.get("url"), tab_no, control=control, max_reloads=1, wait_timeout=5.5)
            if not ok_r:
                raise PageNotReadyError(f"页面未就绪({st_h.get('reason')})")
        if bdate is not None:
            await set_booking_date(page, bdate)
        await apply_plan(tab_no, page, new_s, new_e, dur_text)
        await ensure_room_type(page)

    async def verify_move():
        date_ok = True if bdate is None else await check_date(page, bdate)
        return date_ok and await plan_applied(page, new_s, new_e, dur_text) and await check_type(page)

    last_err = None
    for mv_try in range(2):
        try:
            ok = await _run_with_bg_fallback(page, do_move, verify_move, parallel=(parallel if mv_try == 0 else False))
            if not ok:
                cur_tp = await read_room_type(page)
                raise RuntimeError(f"页面未对齐 {fmt_date_short(bdate) if bdate else ''} {new_s}-{new_e} / {dur_text}小时 / {WANT_TYPE} (当前琴型={cur_tp})")
            control["slots"][tab_no] = (new_s, new_e)
            d_prefix = f"{fmt_date_short(bdate)} " if bdate is not None else ""
            print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: -> {d_prefix}{new_s}-{new_e}")
            return True
        except (asyncio.CancelledError, DateNotAvailableError):
            raise
        except Exception as e:
            last_err = e
            await close_picker(page)
            if mv_try == 0 and isinstance(tab_no, int) and not (control.get("browser_closed") or control.get("force_quit")):
                new_pg = await replace_broken_tab(tab_no, page, control, why=f"改时段异常:{str(e)[:30]}")
                page = _live_page_for_tab(control, tab_no, new_pg or page)
                if new_pg is not None:
                    continue
            break
    if True:
        e = last_err
        try:
            if not page.is_closed():
                await dump_html(page, tab_no)
                await close_picker(page)
        except Exception:
            pass
        control["slots"].pop(tab_no, None)
        control["locked"].add(tab_no)
        control["needs_reset"].add(tab_no)
        # Fault isolation: NEVER pause the entire monitor if API or other live tabs are healthy!
        other_ok = any(
            cn != tab_no and cn not in control.get("dead", ()) and cn not in control.get("locked", ())
            for cn, _ in list(control.get("chosen") or ())
        )
        api_ok = (control.get("api_engine") or {}).get("status") == "active"
        if other_ok or api_ok:
            print(f">> tab {tab_no}: 改时段至 {new_s} 失败({str(e)[:60]}) -> 已隔离并交后台关闭重开 (主监控不停)")
        else:
            control["paused"] = True
            print(f"\n!!! Tab {tab_no} could not move to {new_s}-{new_e} ({str(e)[:100]}).")
            print("    PAUSED (无其他可用页). Fix it or type r to retry.\n")
            alert("⚠️ 修改时间失败 Time change failed", f"Tab {tab_no} could not move to {new_s}. Paused.", "timeSensitive")
        return False


async def do_shift(tab_no, page, control, why, min_start=None):
    """Move this tab to its next time slot on booking_date (one step later, keeping the group's rhythm)."""
    now = datetime.now()
    bdate = control.get("booking_date") or now.date()
    step = SHIFT_MINUTES if control.get("peak") else control["shift_by"].get(tab_no, SHIFT_MINUTES)
    lead = timedelta(seconds=SHIFT_LEAD_SECONDS + 30)
    earliest_dt = datetime(bdate.year, bdate.month, bdate.day, EARLIEST_START_MIN // 60, EARLIEST_START_MIN % 60, 0)
    last_dt = datetime(bdate.year, bdate.month, bdate.day, LAST_START_MIN // 60, LAST_START_MIN % 60, 0)

    slot = control["slots"].get(tab_no)
    if slot:
        start_dt = slot_start_dt(slot[0], now, bdate)
        cand = start_dt + timedelta(minutes=step)
        while cand <= now + lead or cand < earliest_dt:
            cand += timedelta(minutes=step)
    else:
        start_dt = None
        es = earliest_slot_for_date(now, bdate)
        cand = slot_start_dt(es, now, bdate) if es else None

    if cand is not None and min_start is not None:
        while cand < min_start:
            cand += timedelta(minutes=step)

    if cand is not None and cand > last_dt:
        cand = last_dt if (last_dt > now + lead and (start_dt is None or start_dt < last_dt)) else None
    if cand is None or cand.date() != bdate or plan_for_start(cand.strftime("%H:%M")) is None:
        mark_finished(control, tab_no)
        return
    moved = await move_to(tab_no, page, control, cand.strftime("%H:%M"), why, parallel=True)
    if moved:
        ae = control.get("api_engine")
        if ae and ae.get("status") == "active" and ae.get("source_tab") == tab_no:
            if not promote_queued_api(control, reason=f"tab {tab_no} 时段自动顺延"):
                invalidate_api_template(control, f"tab {tab_no} 时段自动顺延")
    if moved:
        es_slot = earliest_active_slot(control)
        if es_slot:
            control["base_start"] = es_slot[0]
        else:
            control["base_start"] = cand.strftime("%H:%M")


def tab_start(control, tab_no, base):
    """Start time for a tab that is set up again: ALWAYS follows the single canonical base_start
    on booking_date (with +5m offset for group B when staggered)."""
    offset = SHIFT_MINUTES if (not control.get("peak") and tab_no in control["group_b"]) else 0
    now = datetime.now()
    bdate = control.get("booking_date") or now.date()
    if base:
        return add_minutes(base, offset)
    saved_base = control.get("base_start")
    if saved_base and slot_start_dt(saved_base, now, bdate) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 30):
        return add_minutes(saved_base, offset)
    slot = control["slots"].get(tab_no)
    if slot and slot_start_dt(slot[0], now, bdate) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 60):
        return slot[0]
    es = earliest_slot_for_date(now, bdate) or EARLIEST_START
    return add_minutes(es, offset)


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
                    detach_decrypt_host(control, pg, f"tab {n} 重置")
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
                bdate = control.get("booking_date")
                pass
                ok = await setup_tab(n, pg, plan, parallel=True, target_date=bdate, control=control)
                rng = await read_main_range(pg)
                date_ok = True if bdate is None else await check_date(pg, bdate)
                type_ok = await check_type(pg)
                if not ok or not date_ok or rng != (plan[0], plan[1]) or not type_ok:
                    ok = await setup_tab(n, pg, plan, parallel=False, target_date=bdate, control=control)
                    rng = await read_main_range(pg)
                    date_ok = True if bdate is None else await check_date(pg, bdate)
                    type_ok = await check_type(pg)
                if date_ok and rng == (plan[0], plan[1]) and type_ok:
                    control["slots"][n] = rng
                    control["needs_reset"].discard(n)
                    control["locked"].discard(n)
                else:
                    control["slots"].pop(n, None)
                    cur_tp = await read_room_type(pg)
                    print(f"tab {n}: ⚠️ 重载后仍未对齐到 {plan[0]}-{plan[1]} / {WANT_TYPE} (当前琴型={cur_tp})，保持锁定。")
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
        pass
        raise
    finally:
        if not cancelled:
            if not control["needs_reset"]:
                control["booking"] = False
            control["last_remaining"] = None
            control["history"] = []
            control["mode"] = None
            control["reread"] = False
            control["reset_sched_idx"] = True
            await refresh_slots(chosen, control)
            await sync_extra_accounts(control, base_start=base, arm=True)
            if base:
                print(f">> start ok: {base} ({time.monotonic() - t0:.1f}s)")


async def run_interruptible_setup(chosen, control, base, default_start_fn, stop):
    """Run initial tab setup across all tabs; automatically switches to tomorrow 07:00 if
    no slot fits before 22:00 today. Interruptible via `s HH:MM` or `date ...`."""
    while not stop.is_set():
        now_dt = datetime.now()
        if control.get("booking_date") is None:
            control["booking_date"] = now_dt.date()
        cur_base = base if base else default_start_fn()
        plans = {
            n: plan_for_start(add_minutes(cur_base, SHIFT_MINUTES if n in control["group_b"] else 0))
            for n, _ in chosen
        }
        skipped = [n for n, _ in chosen if plans[n] is None]
        if len(skipped) == len(chosen) and control["booking_date"] <= now_dt.date():
            next_d = now_dt.date() + timedelta(days=1)
            control["booking_date"] = next_d
            cur_base = EARLIEST_START
            base = cur_base
            plans = {
                n: plan_for_start(add_minutes(cur_base, SHIFT_MINUTES if n in control["group_b"] else 0))
                for n, _ in chosen
            }
            skipped = [n for n, _ in chosen if plans[n] is None]
            print(f">> date: {fmt_date_short(next_d)} {EARLIEST_START}")

        control["base_start"] = cur_base
        control["dead"].clear()
        control["dead"].update(skipped)
        if skipped:
            print(f"No slot fits before {LATEST_END} for tab(s) {skipped}.")
        if len(skipped) == len(chosen):
            print(f"No booking slot fits before {LATEST_END} on {fmt_date_short(control['booking_date'])}.")
            return

        bdate = control["booking_date"]
        active_count = len(chosen) - len(skipped)
        grouped = {}
        for n, _ in chosen:
            if plans[n] is None:
                continue
            grouped.setdefault(plans[n], []).append(n)
        summary_parts = [f"{s0}-{e0} ({d0}小时, {len(ns)}页)" for (s0, e0, d0), ns in grouped.items()]
        print(f">> setup: {fmt_date_short(bdate)} " + " / ".join(summary_parts))

        first_ready_ev = asyncio.Event()
        rt = asyncio.create_task(setup_tabs_batch(chosen, plans, control, parallel=True, first_ready_ev=first_ready_ev))
        control["retime_task"] = rt
        try:
            # FAST-START (Priority 1): the INSTANT the FIRST primary-slot tab is ready,
            # return immediately so `scheduler()` starts fetching remaining count & API right away!
            # Remaining tabs finish configuring in the background without blocking monitoring!
            ev_task = asyncio.create_task(first_ready_ev.wait())
            done_set, pending_set = await asyncio.wait({ev_task, rt}, return_when=asyncio.FIRST_COMPLETED)
            for pt in pending_set:
                if pt is ev_task:
                    pt.cancel()
            if rt in done_set:
                rt.result()  # propagate DateNotAvailableError / CancelledError if batch ended early
            else:
                print(">> 首标签页就绪 · 立即启动剩余数量监测 (其余标签页后台并行配置)")
                control["bg_setup_task"] = rt
            return
        except DateNotAvailableError as e:
            print(f"\n>> {e}；保持当前状态等待（输入 q 退出）。\n")
            control["date_exhausted"] = True
            control["paused"] = True
            return
        except asyncio.CancelledError:
            if stop.is_set():
                return
            if control["retime"]:
                base = control["retime"]
                control["retime"] = None
                print(f">> start: {fmt_date_short(control['booking_date'])} {base}")
                continue
            return
        finally:
            if control.get("retime_task") is rt and rt.done():
                control["retime_task"] = None


async def rollover_to_next_date(chosen, control):
    """Triggered automatically when no booking slot is left before 22:00 on the current date.
    Advances 预计使用日期 to the next day and sets start time to 07:00 across all tabs."""
    now_dt = datetime.now()
    cur_d = control.get("booking_date") or now_dt.date()
    next_d = max(now_dt.date(), cur_d) + timedelta(days=1)
    # The booking site only offers today + tomorrow; don't try jumping > 2 days ahead
    if next_d > now_dt.date() + timedelta(days=2):
        return False

    print(f">> date: {fmt_date_short(cur_d)} -> {fmt_date_short(next_d)} {EARLIEST_START}")

    prev_d = control.get("booking_date")
    control["booking_date"] = next_d
    control["base_start"] = EARLIEST_START
    control["dead"].clear()
    control["slots"].clear()
    control["history"] = []
    control["mode"] = None
    control["last_remaining"] = None
    control["last_return_at"] = None
    control["next_window"] = None
    control["date_exhausted"] = False
    invalidate_api_template(control, "自动切换次日")

    plans = {
        n: plan_for_start(add_minutes(EARLIEST_START, SHIFT_MINUTES if n in control["group_b"] else 0))
        for n, _ in list(chosen)
    }
    try:
        await setup_tabs_batch(chosen, plans, control, parallel=True)
        await refresh_slots(chosen, control)
    except DateNotAvailableError as e:
        control["booking_date"] = prev_d
        control["dead"].update(n for n, _ in list(chosen))
        control["date_exhausted"] = True
        print(f">> {e} — 无法自动切换到更晚日期。")
        return False

    aligned = [n for n, _ in list(chosen) if n in control["slots"] and n not in control["locked"]]
    if not aligned:
        control["date_exhausted"] = True
        print(f">> 切换到 {fmt_date_short(next_d)} {EARLIEST_START} 后暂无对齐成功的标签页，将暂停等待手动核对。")
        return False

    await sync_extra_accounts(control, base_start=EARLIEST_START, arm=True)
    control["paused"] = False
    control["hold"] = False
    print(f">> date ok: {fmt_date_short(next_d)} {EARLIEST_START}")
    notify(
        "琴房监控",
        f"今日已过22:00，已自动切换至 {fmt_date_short(next_d)} {EARLIEST_START} 继续监控",
        "passive",
    )
    return True


def _current_base_start(control):
    now = datetime.now()
    bdate = control.get("booking_date") or now.date()
    # ALWAYS inspect real live non-expired tabs FIRST (never let a stale +5m base_start strand tabs!)
    if control.get("slots"):
        valid = [
            s for n, (s, _) in control["slots"].items()
            if n not in control.get("locked", ()) and n not in control.get("dead", ())
            and slot_start_dt(s, now, bdate) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 15)
        ]
        if valid:
            best_s = min(valid, key=to_min)
            control["base_start"] = best_s
            return best_s
    saved_base = control.get("base_start")
    if saved_base and slot_start_dt(saved_base, now, bdate) > now + timedelta(seconds=SHIFT_LEAD_SECONDS + 15):
        return saved_base
    _, start = default_date_and_start(now, peak=bool(control.get("peak")), booking_date=bdate)
    return start


async def configure_new_tab(tab_no, page, plan, control, busy):
    """Reliably configure time range, duration, AND 预约琴型=公用琴房 on a dynamically added tab.
    Auto-refreshes if the page hits `暂无数据` or stays stuck on `-- 至 --`!"""
    ready_ok = False
    try:
        ready = await ensure_booking_page_ready(page, control.get("url"), tab_no, control=control, max_reloads=1, wait_timeout=5.5)
        if not ready and isinstance(tab_no, int):
            new_pg = await replace_broken_tab(tab_no, page, control, why="新页加载失败")
            if new_pg is not None:
                page = new_pg
                ready = True
        if not ready:
            print(f"tab {tab_no}: 新页暂未就绪，转交后台恢复。")
            control["needs_reset"].add(tab_no)
            return False
        await asyncio.sleep(0.18)

        bdate = control.get("booking_date")
        ok = await setup_tab(tab_no, page, plan, parallel=True, target_date=bdate, control=control)
        page = _live_page_for_tab(control, tab_no, page)
        if page is None or page.is_closed():
            control["needs_reset"].add(tab_no)
            return False
        type_ok = await check_type(page)
        plan_ok = await plan_applied(page, *plan)
        date_ok = True if bdate is None else await check_date(page, bdate)

        if not (ok and type_ok and plan_ok and date_ok):
            await setup_tab(tab_no, page, plan, parallel=False, target_date=bdate, control=control)
            page = _live_page_for_tab(control, tab_no, page)
            if page is None or page.is_closed():
                control["needs_reset"].add(tab_no)
                return False
            type_ok = await check_type(page)

        if not type_ok:
            pass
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
            pass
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
            stagger = effective_stagger(control)
            need_config = control.get("auto_setup", True)
            base = _current_base_start(control) if need_config else None

            next_no = max((n for n, _ in chosen), default=0) + 1
            new_nos = [next_no + i for i in range(add_count)]
            cur_len_start = len(chosen)

            # Balance new tabs accurately between `base` (earliest active slot!) and `base + 5m`
            # so `base` NEVER gets stranded with 1 tab while 15 tabs sit idle on `base + 5m` / `base + 10m`!
            next_slot_s = add_minutes(base, SHIFT_MINUTES) if base else None
            existing_base_nos = [
                en for en, _ in chosen
                if en not in control["dead"] and en not in control["locked"]
                and (control["slots"].get(en) or (None,))[0] == base
            ]
            existing_next_nos = [
                en for en, _ in chosen
                if en not in control["dead"] and en not in control["locked"]
                and (control["slots"].get(en) or (None,))[0] == next_slot_s
            ]
            # Inherit group_b polarity from existing `base` tabs so tabs on the SAME slot stay in the SAME shift group!
            base_is_gb = bool(existing_base_nos) and all(en in control["group_b"] for en in existing_base_nos)
            n_on_base = len(existing_base_nos)
            n_on_next = len(existing_next_nos)

            plans = {}
            for n in new_nos:
                busy[n] = True if need_config else False
                if need_config:
                    control["locked"].add(n)
                control["shift_by"][n] = (2 * SHIFT_MINUTES) if stagger else SHIFT_MINUTES
                if stagger and next_slot_s and plan_for_start(next_slot_s) is not None and n_on_base > n_on_next:
                    # Put on `base + 5m` only when `base` ALREADY has strictly more tabs than `base + 5m`!
                    assign_slot = next_slot_s
                    n_on_next += 1
                    if not base_is_gb:
                        control["group_b"].add(n)
                    else:
                        control["group_b"].discard(n)
                else:
                    # Prioritize filling `base` (current earliest active slot) FIRST!
                    assign_slot = base
                    n_on_base += 1
                    if base_is_gb:
                        control["group_b"].add(n)
                    else:
                        control["group_b"].discard(n)
                if need_config and assign_slot:
                    plans[n] = plan_for_start(assign_slot)

            eff_conc = apply_concurrency(control)
            sem = asyncio.Semaphore(eff_conc) if eff_conc > 0 else None

            async def open_and_setup_one(idx, n):
                if idx > 0:
                    await asyncio.sleep(min(idx * 0.14, 2.2))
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
            results = await asyncio.gather(*(open_and_setup_one(i, n) for i, n in enumerate(new_nos)), return_exceptions=True)
            elapsed = time.monotonic() - t0
            had_fail = any(r is not True for r in results)
            print(f">> tabs: {len(chosen)} (+{add_count}, {elapsed:.1f}s)")
            if need_config:
                auto_tune_concurrency(control, add_count, elapsed, had_fail)
        else:
            remove_count = cur_n - target_n
            removed = 0
            pages_to_close = []
            ae = control.get("api_engine") or {}
            dec_pages_set = set(id(pg) for pg in (ae.get("decrypt_pages") or []))
            if ae.get("decrypt_page") is not None:
                dec_pages_set.add(id(ae["decrypt_page"]))
            protected_nos = {control.get("armed_tab"), control.get("next_armed_tab"), ae.get("source_tab"), ae.get("queue_loader_tab")}
            # Also keep at least one Group B tab so 0ms time-shift relay stays ready!
            for n_gb in sorted(control.get("group_b") or ()):
                if n_gb not in control["dead"] and n_gb not in control["locked"]:
                    protected_nos.add(n_gb)
                    break

            for _ in range(remove_count):
                if len(chosen) <= 1:
                    break
                idx = None
                # Pass 1: close idle, unlocked, non-protected, non-decrypt-host tabs first
                for i in range(len(chosen) - 1, -1, -1):
                    cn, cpg = chosen[i]
                    if (cn not in control["locked"] and cn not in protected_nos
                            and id(cpg) not in dec_pages_set and not busy.get(cn)):
                        idx = i
                        break
                # Pass 2: allow closing non-protected tabs even if backup decrypt host
                if idx is None:
                    for i in range(len(chosen) - 1, -1, -1):
                        cn, _ = chosen[i]
                        if cn not in control["locked"] and cn not in protected_nos:
                            idx = i
                            break
                # Pass 3: any unlocked tab
                if idx is None:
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

            closing_set = control.setdefault("closing_pages", set())
            for pg in pages_to_close:
                closing_set.add(id(pg))
                detach_decrypt_host(control, pg, "减少标签页关闭宿主")
            await asyncio.gather(*(pg.close() for pg in pages_to_close), return_exceptions=True)
            print(f">> tabs: {len(chosen)} (-{removed})")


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
        conc_txt = "不限" if str(cval) == "0" else str(cval)
    else:
        cval = a.get("auto_concurrency") or HW_PROFILE["recommended"]
        conc_txt = f"自动({cval})"
    stag_txt = "关" if a.get("stagger", "y").lower() == "n" else "开(+5m)"
    host = urllib.parse.urlsplit(a.get("url", "")).netloc or _short_url(a.get("url", ""), 24)
    ex_cnt = len(load_extra_urls_from_answers(a))
    site_lbl = f"网站 {host} ({1+ex_cnt}链)" if ex_cnt else f"网站 {host}"
    n_t_disp = f"{a.get('tabs')}" if a.get("tabs_mode") == "manual" and str(a.get("tabs", "")).isdigit() else f"自动"
    p_t_disp = f"{a.get('peak_tabs')}" if a.get("peak_tabs_mode") == "manual" and str(a.get("peak_tabs", "")).isdigit() else f"{AUTO_TABS_BROWSER}"
    t_disp = f"普通{n_t_disp}/峰{p_t_disp}"
    floor_v = a.get("floor")
    floor_txt = "任意" if str(floor_v).lower() in ("any", "off", "none") else f"{floor_v or DEFAULT_FLOOR}层"
    api_txt = "关" if a.get("api_mode") == "off" else "自动"
    rows = [
        (site_lbl,    f"目标 普通{a.get('target', '?')}/峰{a.get('peak_target', '1')}", f"房号 {a.get('room') or '任意'} ({floor_txt})"),
        (f"页数 {t_disp}",  f"并发 {conc_txt}",                                                f"错峰 {stag_txt}"),
        (f"接口 {api_txt}", f"高峰 {'自动' if a.get('peak_auto') == 'y' else '关'}",           f"每日 {a.get('daily') or '关'} / 通知 {'开' if notify_on else '关'}"),
    ]
    widths = [max(_disp_width(r[i]) for r in rows) for i in range(3)]
    bar = _box_line(widths)
    return [bar] + [_box_row(r, widths) for r in rows] + [bar]


def parse_startup_overrides(raw_line, base_answers, now=None):
    """Parse the startup reuse prompt:
      - '' / 'y' / 'yes'        -> ('reuse', copy, {}, [], None)
      - 'n' / 'no'              -> ('reset', {}, {}, [], None)
      - 't 26 room 1841 ...'    -> ('override', updated_copy, extra_opts, changes, None)
      - invalid token/value     -> ('error', None, {}, [], err_msg)
    """
    if now is None:
        now = datetime.now()
    line = raw_line.strip()
    low = line.lower()
    if low in ("", "y", "yes"):
        return "reuse", dict(base_answers), {}, [], None
    if low in ("n", "no"):
        return "reset", {}, {}, [], None

    # Expand k=v tokens (except http/https URLs) so both `t 26` and `t=26` work
    tokens = []
    for tok in line.split():
        if "=" in tok and not tok.lower().startswith(("http://", "https://")):
            k, v = tok.split("=", 1)
            if k:
                tokens.append(k)
            if v:
                tokens.append(v)
        else:
            tokens.append(tok)

    ans = dict(base_answers)
    extra = {}
    changes = []
    i = 0
    while i < len(tokens):
        raw_tok = tokens[i]
        tok = raw_tok.lower()

        def need_arg(name):
            if i + 1 >= len(tokens):
                return None, f"{name} 缺少参数"
            return tokens[i + 1], None

        # Bare URL(s) pasted directly: first replaces primary if not yet set in this override, extras append!
        if tok.startswith(("http://", "https://")):
            if not extra.get("_url_replaced"):
                ans["url"] = raw_tok
                extra["_url_replaced"] = True
                changes.append("website=updated")
            else:
                cur_ex = load_extra_urls_from_answers(ans)
                if raw_tok not in cur_ex and raw_tok != ans.get("url"):
                    cur_ex.append(raw_tok)
                    ans["extra_urls"] = json.dumps(cur_ex, ensure_ascii=False)
                    changes.append(f"+link({1+len(cur_ex)}链)")
            i += 1
            continue

        # Bare numbers: 4 digits -> room, 1-3 digits -> target
        if tok.isdigit():
            if len(tok) == 4:
                ans["room"] = tok
                changes.append(f"room={tok}")
                i += 1
                continue
            elif 1 <= len(tok) <= 3 and int(tok) >= 1:
                ans["target"] = str(int(tok))
                changes.append(f"t={int(tok)}")
                i += 1
                continue
            return "error", None, {}, [], f"无效数字: {raw_tok}"

        if tok in ("t", "target"):
            arg, err = need_arg(tok)
            if err or not arg.isdigit() or int(arg) < 1:
                return "error", None, {}, [], f"target 需要正整数 (收到: {arg or '空'})"
            ans["target"] = str(int(arg))
            extra["manual_target"] = True
            changes.append(f"t={int(arg)}")
            i += 2
        elif tok in ("pt", "peaktarget", "peak_target"):
            arg, err = need_arg(tok)
            if err or not arg.isdigit() or int(arg) < 1:
                return "error", None, {}, [], f"pt 需要正整数 (收到: {arg or '空'})"
            ans["peak_target"] = str(int(arg))
            changes.append(f"pt={int(arg)}")
            i += 2
        elif tok == "room":
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al in ("off", "any", "none"):
                ans["room"] = ""
                changes.append("room=any")
            elif arg.isdigit() and 3 <= len(arg) <= 5:
                ans["room"] = arg
                changes.append(f"room={arg}")
            else:
                return "error", None, {}, [], f"room 需要房号或 off (收到: {arg})"
            i += 2
        elif tok == "floor":
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al in ("any", "off", "none"):
                ans["floor"] = "any"
                changes.append("floor=any")
            elif arg.isdigit():
                ans["floor"] = arg
                changes.append(f"floor={arg}")
            else:
                return "error", None, {}, [], f"floor 需要楼层数字或 any (收到: {arg})"
            i += 2
        elif tok in ("s", "start"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            clk = parse_clock(arg)
            if not clk:
                return "error", None, {}, [], f"无效时间: {arg} (如 07:00 / 15:30)"
            extra["start"] = clk
            changes.append(f"s={clk}")
            i += 2
        elif tok in ("date", "d"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            bd = parse_booking_date(arg, now)
            if bd is None:
                return "error", None, {}, [], f"无效日期: {arg} (如 today / tomorrow / 11-29)"
            extra["date"] = bd
            changes.append(f"date={fmt_date_short(bd)}")
            i += 2
            if i < len(tokens) and parse_clock(tokens[i]):
                clk = parse_clock(tokens[i])
                extra["start"] = clk
                changes.append(f"s={clk}")
                i += 1
        elif tok == "peak":
            nxt = tokens[i + 1].lower() if i + 1 < len(tokens) else ""
            if nxt in ("off", "no", "n", "0"):
                extra["peak"] = False
                ans["peak_auto"] = "n"
                changes.append("peak=off")
                i += 2
            elif nxt == "auto":
                extra["peak"] = False
                ans["peak_auto"] = "y"
                changes.append("peak=auto")
                i += 2
            elif nxt in ("on", "y", "yes", "1"):
                extra["peak"] = True
                ans["peak_auto"] = "n"
                changes.append("peak=on")
                i += 2
            elif nxt.isdigit() and int(nxt) >= 1:
                extra["peak"] = True
                ans["peak_auto"] = "n"
                ans["peak_target"] = str(int(nxt))
                changes.append(f"peak=on(pt={int(nxt)})")
                i += 2
            else:
                extra["peak"] = True
                ans["peak_auto"] = "n"
                changes.append("peak=on")
                i += 1
        elif tok in ("ptabs", "ptab", "peaktabs", "peak_tabs"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al == "auto":
                ans["peak_tabs_mode"] = "auto"
                ans["peak_tabs"] = str(AUTO_TABS_BROWSER)
                changes.append(f"ptabs=auto({AUTO_TABS_BROWSER})")
            elif arg.isdigit() and 1 <= int(arg) <= 30:
                ans["peak_tabs_mode"] = "manual"
                ans["peak_tabs"] = str(int(arg))
                changes.append(f"ptabs={int(arg)}")
            else:
                return "error", None, {}, [], f"ptabs 需要 auto 或 1-30 (收到: {arg})"
            i += 2
        elif tok in ("tabs", "tab"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al == "auto":
                ans["tabs_mode"] = "auto"
                changes.append("tabs=auto")
            elif arg.isdigit() and 1 <= int(arg) <= 30:
                ans["tabs_mode"] = "manual"
                ans["tabs"] = str(int(arg))
                changes.append(f"tabs={int(arg)}")
            else:
                return "error", None, {}, [], f"tabs 需要 auto 或 1-30 (收到: {arg})"
            i += 2
        elif tok in ("conc", "concurrency"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al == "auto":
                ans["concurrency_mode"] = "auto"
                changes.append("conc=auto")
            elif arg.isdigit() and 0 <= int(arg) <= 30:
                ans["concurrency_mode"] = "manual"
                ans["concurrency"] = str(int(arg))
                changes.append(f"conc={int(arg)}")
            else:
                return "error", None, {}, [], f"conc 需要 auto 或 0-30 (收到: {arg})"
            i += 2
        elif tok in ("api", "direct"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al in ("off", "no", "n", "0"):
                ans["api_mode"] = "off"
                changes.append("api=off")
            elif al in ("auto", "on", "y", "yes", "1"):
                ans["api_mode"] = "auto"
                changes.append("api=auto")
            else:
                return "error", None, {}, [], f"api 需要 auto / off (收到: {arg})"
            i += 2
        elif tok in ("pools", "pool"):
            arg, err = need_arg(tok)
            if err or not arg.isdigit() or not (1 <= int(arg) <= 8):
                return "error", None, {}, [], f"pools 需要 1-8 (收到: {arg or '空'})"
            ans["pools"] = str(int(arg))
            changes.append(f"pools={int(arg)}")
            i += 2
        elif tok == "rate":
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al == "auto":
                ans["rate_mode"] = "auto"; ans["target_rate"] = ""
                ans["gap_mode"] = "auto"; ans["manual_gap"] = ""
                changes.append("rate=auto")
            elif al == "max":
                ans["rate_mode"] = "max"; ans["target_rate"] = ""
                ans["gap_mode"] = "auto"; ans["manual_gap"] = ""
                changes.append("rate=max")
            else:
                try:
                    rv = float(arg)
                except ValueError:
                    rv = -1.0
                if not (0.5 <= rv <= 25.0):
                    return "error", None, {}, [], f"rate 需要 auto / max / 0.5-25 (收到: {arg})"
                ans["rate_mode"] = "manual"; ans["target_rate"] = f"{rv:g}"
                ans["gap_mode"] = "auto"; ans["manual_gap"] = ""
                changes.append(f"rate={rv:g}/s")
            i += 2
        elif tok == "gap":
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al == "auto":
                ans["gap_mode"] = "auto"; ans["manual_gap"] = ""
                ans["rate_mode"] = "auto"; ans["target_rate"] = ""
                changes.append("gap=auto")
            else:
                try:
                    gv = float(arg)
                except ValueError:
                    gv = -1.0
                if not (0.04 <= gv <= 5.0):
                    return "error", None, {}, [], f"gap 需要 auto / 0.04-5.0 (收到: {arg})"
                ans["gap_mode"] = "manual"; ans["manual_gap"] = f"{gv:.2f}"
                ans["rate_mode"] = "auto"; ans["target_rate"] = ""
                changes.append(f"gap={gv:.2f}s")
            i += 2
        elif tok in ("inflight", "inf"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al == "auto":
                ans["inflight_mode"] = "auto"
                changes.append("inflight=auto")
            elif arg.isdigit() and 0 <= int(arg) <= 60:
                ans["inflight_mode"] = "manual"
                ans["inflight"] = str(int(arg))
                changes.append(f"inflight={int(arg)}")
            else:
                return "error", None, {}, [], f"inflight 需要 auto 或 0-60 (收到: {arg})"
            i += 2
        elif tok in ("stagger", "group"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al in ("on", "y", "yes", "1"):
                ans["stagger"] = "y"
                extra["stagger"] = True
                changes.append("stagger=on")
            elif al in ("off", "n", "no", "0"):
                ans["stagger"] = "n"
                extra["stagger"] = False
                changes.append("stagger=off")
            else:
                return "error", None, {}, [], f"stagger 需要 on / off (收到: {arg})"
            i += 2
        elif tok in ("precal", "cal", "calibrate"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al in ("on", "y", "yes", "1"):
                ans["precal_mode"] = "on"
                changes.append("precal=on")
            elif al == "auto":
                ans["precal_mode"] = "auto"
                changes.append("precal=auto")
            elif al in ("off", "n", "no", "0"):
                ans["precal_mode"] = "off"
                changes.append("precal=off")
            else:
                return "error", None, {}, [], f"precal 需要 on / auto / off (收到: {arg})"
            i += 2
        elif tok in ("setup", "autoset"):
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al in ("on", "y", "yes", "1"):
                ans["auto"] = "y"
                changes.append("setup=on")
            elif al in ("off", "n", "no", "0"):
                ans["auto"] = "n"
                changes.append("setup=off")
            else:
                return "error", None, {}, [], f"setup 需要 on / off (收到: {arg})"
            i += 2
        elif tok == "daily":
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            al = arg.lower()
            if al in ("off", "no", "none"):
                ans["daily"] = ""
                changes.append("daily=off")
            else:
                clk = parse_clock(arg)
                if not clk:
                    return "error", None, {}, [], f"daily 需要 HH:MM 或 off (收到: {arg})"
                ans["daily"] = clk
                changes.append(f"daily={clk}")
            i += 2
        elif tok == "notify":
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            if arg.lower() in ("off", "none", "clear"):
                ans["notify"] = ""
                changes.append("notify=off")
            else:
                ans["notify"] = arg
                changes.append("notify=on")
            i += 2
        elif tok in ("url", "link", "website", "site", "web"):
            nxt = tokens[i + 1] if i + 1 < len(tokens) else ""
            if nxt.lower().startswith(("http://", "https://")):
                ans["url"] = nxt
                changes.append("website=updated")
                i += 2
            elif nxt == "" or nxt.lower() in (
                "t", "target", "pt", "room", "floor", "s", "start", "date", "d",
                "peak", "tabs", "tab", "ptabs", "ptab", "peaktabs", "peak_tabs", "conc", "api", "pools", "rate", "gap",
                "inflight", "inf", "stagger", "setup", "daily", "notify", "speed",
            ):
                # User typed bare `website` / `url` -> prompt ONLY for new URL while reusing everything else!
                ans.pop("url", None)
                extra["ask_url"] = True
                changes.append("website=重填")
                i += 1
            else:
                return "error", None, {}, [], f"website 必须以 http:// 或 https:// 开头 (或只输 website 再粘贴)"
        elif tok in ("addlink", "addlinks", "addurl"):
            added_cnt = 0
            cur_ex = load_extra_urls_from_answers(ans)
            while i + 1 < len(tokens) and tokens[i + 1].lower().startswith(("http://", "https://")):
                u_add = tokens[i + 1]
                if u_add not in cur_ex and u_add != ans.get("url"):
                    cur_ex.append(u_add)
                    added_cnt += 1
                i += 1
            if added_cnt == 0:
                return "error", None, {}, [], "addlink 后请粘贴 http(s):// 链接"
            ans["extra_urls"] = json.dumps(cur_ex, ensure_ascii=False)
            changes.append(f"+{added_cnt}链(共{1+len(cur_ex)}链)")
            i += 1
        elif tok in ("clearlinks", "clearurls"):
            ans["extra_urls"] = "[]"
            changes.append("links=仅主链")
            i += 1
        elif tok == "salvo":
            arg, err = need_arg(tok)
            if err or arg.lower() not in ("spread", "sync"):
                return "error", None, {}, [], f"salvo 需要 spread / sync (收到: {arg or '空'})"
            ans["salvo_mode"] = arg.lower()
            changes.append(f"salvo={arg.lower()}")
            i += 2
        elif tok == "lead":
            arg, err = need_arg(tok)
            if err or not arg.isdigit() or not (0 <= int(arg) <= 3):
                return "error", None, {}, [], f"lead 需要 0-3 (收到: {arg or '空'})"
            ans["salvo_lead"] = str(int(arg))
            changes.append(f"lead={int(arg)}")
            i += 2
        elif tok in ("other", "keepother"):
            arg, err = need_arg(tok)
            if err or arg.lower() not in ("ask", "keep", "cancel"):
                return "error", None, {}, [], f"other 需要 ask / keep / cancel (收到: {arg or '空'})"
            ans["other_policy"] = arg.lower()
            changes.append(f"other={arg.lower()}")
            i += 2
        elif tok == "friend":
            arg, err = need_arg(tok)
            if err or arg.lower() not in ("on", "off", "y", "n", "yes", "no"):
                return "error", None, {}, [], f"friend 需要 on / off (收到: {arg or '空'})"
            pol = "keep" if arg.lower() in ("on", "y", "yes") else "ask"
            ans["other_policy"] = pol
            changes.append(f"friend={'on' if pol == 'keep' else 'off'}")
            i += 2
        elif tok == "speed":
            arg, err = need_arg(tok)
            if err:
                return "error", None, {}, [], err
            smap = {"auto": "auto", "a": "auto", "slow": "slow", "w": "slow",
                    "normal": "seq", "seq": "seq", "boost": "boost", "fast": "boost", "f": "boost"}
            if arg.lower() not in smap:
                return "error", None, {}, [], f"speed 需要 auto / slow / normal / boost (收到: {arg})"
            extra["speed"] = smap[arg.lower()]
            changes.append(f"speed={SPEED_TEXT.get(extra['speed'], 'auto')}")
            i += 2
        else:
            return "error", None, {}, [], f"未知选项: {raw_tok} (示例: t 26 room 1841 s 15:30)"

    # Validate start time against date if user provided `s` or `date`
    eff_date = extra.get("date")
    if eff_date is not None and earliest_slot_for_date(now, eff_date) is None:
        return "error", None, {}, [], f"{fmt_date_short(eff_date)} 在 {LATEST_END} 前已无可用时段"
    if "start" in extra:
        check_d = eff_date if eff_date is not None else default_date_and_start(now, peak=bool(extra.get("peak")))[0]
        ok_s, err_s = check_start_choice(extra["start"], now, booking_date=check_d)
        if not ok_s:
            return "error", None, {}, [], err_s
        extra["start"] = ok_s
        extra["date"] = check_d

    return "override", ans, extra, changes, None


def apply_base(control):
    """Back to the settings YOU chose (not the numbers the tool worked out during the day)."""
    a = control.get("answers") or {}
    if a.get("target", "").strip().isdigit():
        control["target"] = int(a["target"])
    if a.get("peak_target", "").strip().isdigit() and int(a["peak_target"]) >= 1:
        control["peak_target"] = int(a["peak_target"])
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
    """Only applies to automatic peak detection (`peak auto`).
    NEVER overrides a peak mode that the user manually turned on."""
    if remaining == 0:
        if not control.get("peak_auto"):
            return
        control["zero_count"] += 1
        if not control["peak"] and control["zero_count"] >= PEAK_AUTO_ZEROS:
            control["peak"] = True
            control["peak_by_auto"] = True
            control["next_window"] = None
            invalidate_api_template(control, "auto_peak_tab_only", keep_sniffer=True)
            pt = control.get("peak_target", 1)
            maybe_autoscale_tabs(control, time.monotonic())
            print(f">> peak: on (auto · 纯Tab · target {pt} · 峰页 {desired_peak_tabs(control)})")
            notify("琴房监控", f"已自动进入高峰模式(纯Tab)，高峰目标 remaining == {pt}", "passive")
    else:
        control["zero_count"] = 0
        if control["peak"] and control.get("peak_by_auto") and remaining >= PEAK_AUTO_OFF_AT:
            control["peak"] = False
            control["peak_by_auto"] = False
            maybe_autoscale_tabs(control, time.monotonic())
            print(f">> peak: off (auto · target {control['target']} · 普通页数 {desired_normal_tabs(control)})")
            notify("琴房监控", f"当前剩余 {remaining} 间，已退出自动高峰模式", "passive")


def daily_due(control, now):
    """True once on every new day, when the daily start time has come."""
    daily = control.get("daily_time")
    if not daily or control["cycle_date"] >= now.date():
        return False
    return to_min(now.strftime("%H:%M")) >= to_min(daily)


def day_start(control):
    """The start date & time for a new day (auto-rolls to tomorrow 07:00 if past 22:00 limit)."""
    now = datetime.now()
    bdate, start = default_date_and_start(now, peak=bool(control.get("peak")), booking_date=now.date())
    control["booking_date"] = bdate
    control["date_exhausted"] = False
    return start


async def daily_rollover(chosen, control):
    """A new day: back to the settings you chose, refresh every tab and set it up again in parallel."""
    today = datetime.now().date()
    control["cycle_date"] = today
    print(f"\n=== NEW DAY ({today}): refreshing the tabs and starting again with your saved settings ===")
    apply_base(control)
    for key in ("dead", "locked", "needs_reset", "slots"):
        control[key].clear()
    invalidate_api_template(control, "新的一天刷新")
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


def active_target(control):
    """Active target remaining count: peak_target in peak mode, target in normal mode."""
    return control.get("peak_target", 1) if control.get("peak") else control["target"]


def should_book(control, remaining, target=None, prev_rem=None):
    """Trigger on exact match `remaining == want`, OR downward crossing when a burst skips past
    `want` by 1-2 rooms (e.g. 27 -> 25 with target=26 -> still catches the wave!)."""
    if remaining is None or remaining <= 0:
        return False
    want = active_target(control) if target is None else target
    if remaining == want:
        return True
    if prev_rem is not None and prev_rem > want and 0 < remaining < want and (want - remaining) <= 2:
        return True
    return False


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
    if is_peak_extended(control, now):
        until = (next_release_time(now) - now).total_seconds()
        if until > 30.0:
            return False
    slot = control["slots"].get(tab_no)
    return bool(slot) and slot_start_dt(slot[0], now, control.get("booking_date")) < peak_min_start(now)


def classify_alloc_failure(text):
    """Detect immediate allocation failure on the post-booking screen.
    Returns ('has_booking', reason) | ('limit_reached', reason) | ('retryable', reason) | (None, None)."""
    if not text:
        return None, None
    t = re.sub(r"\s+", " ", text)
    if any(k in t for k in ("尚有", "未结束琴房预约", "最多存在", "已有预约", "重复预约")):
        m = re.search(r"(琴房分配失败[^关闭再试]*|您当前[^关闭再试]*|[^ ]*未结束[^ ]*)", t)
        return "has_booking", (m.group(1).strip() if m else "已有未结束预约")
    if any(k in t for k in ("超过最大上限", "最大上限", "次数超过", "预约次数", "已达上限", "超过上限", "黑名单", "不可预约", "暂停预约", "禁用")):
        m = re.search(r"(琴房分配失败[^关闭再试]*|当日[^关闭再试]*|今日[^关闭再试]*|[^ ]*上限[^关闭再试]*)", t)
        return "limit_reached", (m.group(1).strip() if m else "当日预约次数已达上限")
    if any(k in t for k in ("琴房分配失败", "分配失败", "预约失败", "暂无可用", "已被预约", "已约满")):
        m = re.search(r"(琴房分配失败[^关闭再试]*|分配失败[^关闭再试]*|预约失败[^关闭再试]*)", t)
        return "retryable", (m.group(1).strip() if m else "琴房分配失败")
    return None, None


async def read_booked_room(page, digits, before, tab_no=0, diag=None):
    """Wait for async room allocation result: returns ('ok', room_str) | ('has_booking', reason)
    | ('failed', reason) | ('timeout', None)."""
    deadline = time.monotonic() + ROOM_WAIT_SECONDS
    while time.monotonic() < deadline:
        if page.is_closed():
            return "timeout", None
        txt = await page_text(page)
        fail_kind, fail_reason = classify_alloc_failure(txt)
        if fail_kind is not None:
            if diag:
                diag.log_site_text(tab_no, "post_book_fail", fail_reason)
            return (fail_kind if fail_kind in ("has_booking", "limit_reached") else "failed"), fail_reason
        new = [c for c in room_candidates(txt, digits) if c not in before]
        if new:
            return "ok", new[0]
        if diag:
            try:
                scan = await page.evaluate(SCAN_PAGE_ANOMALIES_JS, [REMAINING_LABEL, EXPIRED_TEXT])
                if isinstance(scan, dict) and scan.get("state") in ("unknown_overlay", "unexpected_page", "redirect"):
                    ov = " | ".join(o.get("text", "") if isinstance(o, dict) else str(o) for o in (scan.get("overlays") or []))
                    if ov:
                        fk, fr = classify_alloc_failure(ov)
                        if fk is not None:
                            diag.log_site_text(tab_no, "post_book_fail", fr)
                            return (fk if fk in ("has_booking", "limit_reached") else "failed"), fr
                        diag.log_site_text(tab_no, "post_book", ov, url=scan.get("url", ""))
            except Exception:
                pass
        await asyncio.sleep(0.25)
    if diag:
        try:
            diag.log_anomaly(tab_no, "ROOM_READ_TIMEOUT", "could not read room number", page_excerpt=(await page_text(page))[:300])
        except Exception:
            pass
    return "timeout", None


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
    """Back to the booking page: 1 quick reload; if still broken (`-- 至 --` / `暂无数据`),
    IMMEDIATELY closes the broken tab and opens a brand-new fresh tab, then aligns time/type."""
    detach_decrypt_host(control, page, f"tab {tab_no} 重载")
    ready = await ensure_booking_page_ready(
        page, control["url"], tab_no, control=control, max_reloads=1, wait_timeout=5.5, force_reload=True
    )
    if not ready and isinstance(tab_no, int):
        new_pg = await replace_broken_tab(tab_no, page, control, why="重载未就绪")
        if new_pg is None:
            raise RuntimeError("关闭并重开新页后仍未恢复")
        page = new_pg
    elif not ready:
        raise RuntimeError("重载后页面仍未就绪")
    plan = plan_for_start(tab_start(control, tab_no, None))
    if plan is None:
        mark_finished(control, tab_no)
        return
    bdate = control.get("booking_date")
    ok = await setup_tab(tab_no, page, plan, parallel=True, target_date=bdate, control=control)
    page = _live_page_for_tab(control, tab_no, page)
    rng = await read_main_range(page) if not page.is_closed() else None
    if rng:
        control["slots"][tab_no] = rng
    if not ok:
        raise RuntimeError(f"重载后配置未对齐({rng})")


async def recover_broken_tab_task(tab_no, page, control, busy):
    """Independent background fault-recovery worker: replaces & re-aligns ONE broken/needs_reset tab
    WITHOUT ever pausing or blocking API / healthy tab remaining-count monitoring!"""
    try:
        cur_pg = _live_page_for_tab(control, tab_no, page)
        await reload_tab(tab_no, cur_pg, control)
        control["needs_reset"].discard(tab_no)
        control["locked"].discard(tab_no)
        (control.get("tab_recover_at") or {}).pop(tab_no, None)
        print(f">> tab {tab_no}: 后台恢复就绪")
    except asyncio.CancelledError:
        raise
    except Exception as e:
        control.setdefault("tab_recover_at", {})[tab_no] = time.monotonic() + 12.0
        if control.get("diag"):
            control["diag"].log_anomaly(tab_no, "BG_RECOVER_FAIL", str(e)[:120])
        print(f">> tab {tab_no}: 后台恢复暂败({str(e)[:50]})，12s后再试 (不影响主监控)")
    finally:
        if tab_no in busy:
            busy[tab_no] = False


def booked_ok(tab_no, control, room, wanted, remaining):
    control["needs_reset"].add(tab_no)
    control["locked"].add(tab_no)
    control["paused"] = True
    control["wrong_rooms"] = 0
    lbl = f"房 {room}" if room else f"rem={remaining}"
    if control.get("diag"):
        control["diag"].log_book_flow({"tab": tab_no, "room": room, "rem": remaining, "outcome": "kept" if room else "booked_no_check"})
    print(f"\n>>> booked: {lbl} (tab {tab_no}) · paused (r继续 / q退出)\n")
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
    print(f"    KEEP IT?   [Y/n]   y + Enter = keep it    n + Enter = cancel it")
    print(f"    (no answer within {CONFIRM_SECONDS} s -> KEPT automatically / 超时自动保留; "
          f"while this question is open, n means NO)\n")
    alert(f"❓ 房间 {room} 要保留吗? Keep room {room}? [Y/n]",
          f"Higher than {wanted}. Answer n on the Mac within {CONFIRM_SECONDS} s to cancel, otherwise it is KEPT automatically (超时自动保留).", "critical")
    try:
        while True:
            left = deadline - time.monotonic()
            if left <= 0:
                print(f"    No answer for {CONFIRM_SECONDS} s - keeping room {room} automatically (超时自动保留).")
                return True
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
    control["resolving_room"] = room
    try:
        if decision == "ask":
            if await ask_keep(control, tab_no, room, wanted):
                booked_ok(tab_no, control, room, wanted, n_booked)
                return
            decision = "declined"

        after = "continue"
        if decision == "wrong_floor":
            print(f"\n>> tab {tab_no}: 房 {room} ({room_floor(room)}层 != {control['floor']}层) -> 自动取消中...")
            after = "window" if peak else "pause"
        elif peak:
            print(f">> tab {tab_no}: 房 {room} -> 自动取消中...")
            after = "window"
        else:
            control["wrong_rooms"] += 1
            ev = evaluate_precal_result(wanted, control.get("floor"), control["target"], n_booked, room, mid_spike=False)
            if decision == "recalc":
                print(f"\n>> tab {tab_no}: 房 {room} (rem={n_booked}, 要 {wanted})")
            if control["wrong_rooms"] > MAX_ROOM_RETRIES or not ev["valid"]:
                print(f"   偏差过大或无法推算({ev['reason']})，保留原目标 target={control['target']}，后台取消房 {room} 中(监测不停)...")
                after = "pause" if control["wrong_rooms"] > MAX_ROOM_RETRIES else "continue"
            else:
                new_target = ev["new_target"]
                control["target"] = new_target
                remember(control, target=new_target)
                update_precal_memory(control, wanted, control.get("total_rooms"), new_target, n_booked, room)
                print(f"   新目标 -> {new_target} (已记忆·总{control.get('total_rooms') or '?'})，后台取消房 {room} 中(监测不停)...")
        if control.get("diag"):
            control["diag"].log_book_flow({
                "tab": tab_no, "room": room, "rem": n_booked,
                "wanted": wanted, "floor": control.get("floor"),
                "decision": decision, "after": after,
                "outcome": f"auto_cancel_{decision}",
            })
        alert()

        nxt_rel = None
        if after == "window":
            # Stop firing useless checks immediately while cancelling!
            nxt_rel = next_release_time(datetime.now())
            control["next_window"] = nxt_rel - timedelta(seconds=RELEASE_EARLY_SECONDS)

        await cancel_with_retry(page, control, room)
        # Release booking lock IMMEDIATELY after cancel succeeds so target booking is never delayed by tab reload!
        control["booking"] = False
        print(f">> tab {tab_no}: 房 {room} 已取消 (监测全程未中断) · 恢复页面中...")
        try:
            await reload_tab(tab_no, page, control)
            control["locked"].discard(tab_no)
        except Exception:
            control["needs_reset"].add(tab_no)

        if after == "window":
            if nxt_rel is None or datetime.now() >= control["next_window"]:
                nxt_rel = next_release_time(datetime.now())
                control["next_window"] = nxt_rel - timedelta(seconds=RELEASE_EARLY_SECONDS)
            print(f">> tab {tab_no}: 已就绪 · 等下轮放号 {nxt_rel:%H:%M}")
        elif after == "pause":
            control["paused"] = True
            print(f">> tab {tab_no}: 已取消并暂停 (输 r 继续 / ? 面板)")
        else:
            print(f">> tab {tab_no}: 已就绪 · 目标 remaining == {control['target']}")
    except Exception as e:
        await dump_html(page, tab_no)
        control["needs_reset"].add(tab_no)
        control["paused"] = True
        print(f"\n!!! Tab {tab_no}: could not cancel room {room} by itself ({str(e)[:110]}).")
        print("    PAUSED. Cancel it by hand in Chrome (我的预约 -> 取消预约 -> 确定), then type r.\n")
        alert(f"⚠️ 取消失败 Cancel failed (room {room})", "Please cancel it by hand in Chrome, then type r.", "critical")
    finally:
        control["resolving_room"] = None


async def after_booking(tab_no, page, control, n_booked, before):
    wanted, floor = control["room"], control["floor"]
    diag = control.get("diag")
    digits = len(wanted) if wanted else ROOM_DIGITS
    status, val = await read_booked_room(page, digits, before, tab_no=tab_no, diag=diag)

    # Multi-account salvo coordination: if any extra account also fired in this round,
    # hand off to _finalize_salvo() so we keep the single BEST room and auto-cancel losers!
    sr = _salvo_round(control)
    if len(sr["fired_ids"]) > 1:
        sr["results"][1] = {
            "acc_id": 1, "acc": None, "page": page, "tab_no": tab_no,
            "status": status, "val": val, "rem": n_booked,
        }
        sr["pending_ids"].discard(1)
        if not sr["pending_ids"] and not sr.get("resolved"):
            await _finalize_salvo(control)
        return
    reset_salvo_round(control)

    if status == "has_booking":
        control["booked"] = False
        control["booking"] = False
        control["needs_reset"].add(tab_no)
        control["locked"].add(tab_no)
        control["paused"] = True
        if diag:
            diag.log_book_flow({"tab": tab_no, "rem": n_booked, "outcome": "already_has_booking", "reason": val})
        print(f"\n>> book stop: 已有未结束预约 · paused (r继续 / q退出)\n")
        alert("已有未结束预约", f"{val}", "timeSensitive")
        return

    if status == "limit_reached":
        control["booked"] = False
        control["booking"] = False
        control["paused"] = True
        await dismiss_any_modal(page)
        if diag:
            diag.log_book_flow({"tab": tab_no, "rem": n_booked, "outcome": "daily_limit_reached", "reason": val})
        print(f"\n>> book stop: {val} · paused (q退出 / r继续)\n")
        alert("当日预约已达上限", f"{val}", "timeSensitive")
        return

    if status == "failed":
        control["booked"] = False
        control["booking"] = False
        if diag:
            diag.log_book_flow({"tab": tab_no, "rem": n_booked, "outcome": "alloc_failed", "reason": val})
        print(f">> tab {tab_no}: book fail ({val[:40]}) · resume")
        await dismiss_any_modal(page)
        return

    if not wanted and not floor:
        booked_ok(tab_no, control, val if status == "ok" else None, None, n_booked)
        return

    if status != "ok" or not val:
        control["needs_reset"].add(tab_no)
        control["locked"].add(tab_no)
        control["paused"] = True
        print(f"\n>> tab {tab_no}: booked (rem={n_booked}), room unreadable · paused (check Chrome, r继续)\n")
        alert("⚠️ 看不到房号 Room number not readable", f"Booked at remaining {n_booked} - please check Chrome.", "critical")
        return

    room = val
    decision = judge_room(room, wanted, floor, control["peak"])
    if decision == "keep":
        booked_ok(tab_no, control, room, wanted, n_booked)
        return
    control["locked"].add(tab_no)
    control["spawn"](resolve_booking(tab_no, page, control, n_booked, room, wanted, decision))


async def watch_manual_checks(chosen, control, busy, stop):
    while not stop.is_set() and not control.get("browser_closed"):
        for n, pg in list(chosen):
            if stop.is_set() or control.get("browser_closed"):
                return
            try:
                if (pg.is_closed() or busy.get(n) or n in control["locked"] or n in control["dead"]
                        or n == control.get("armed_tab") or n == control.get("next_armed_tab")
                        or n == (control.get("api_engine") or {}).get("queue_loader_tab")
                        or n in (control.get("disarming_tabs") or ())):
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
        prev_rem = control.get("last_remaining")
        record_reading(control, value)
        auto_peak_check(control, value)
        man_slot_lbl = (control["slots"].get(tab_no) or ("??:??",))[0]
        print(f"{time.strftime('%H:%M:%S')}  [{man_slot_lbl}] {f'tab {tab_no}:':<7s}  remaining = {str(value):>3s}  (manual check)")
        ae = control.get("api_engine")
        if ae and ae.get("status") == "active" and prev_rem is not None and abs(prev_rem - value) >= 2:
            ae["stale_strikes"] = ae.get("stale_strikes", 0) + 1
            if ae["stale_strikes"] >= 2:
                schedule_api_recovery(control, f"API({prev_rem})与手动查询({value})不一致，重抓模板", immediate=True)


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
    check_api_auto_recover(control)
    ae = control.get("api_engine") or {}
    diag = control.get("diag")
    api_allowed = is_api_allowed(control)
    need_passive_sniff = (
        not api_allowed
        and not ae.get("sniff_path_sub")
        and not ae.get("capture_busy")
        and ae.get("capture_attempts", 0) < 2
    )
    need_capture = (
        (
            api_allowed
            and ae.get("status") == "idle"
            and not ae.get("probing")
            and not ae.get("capture_busy")
            and ae.get("capture_attempts", 0) < 2
            and tab_no in primary_slot_tabs(control)
            and (earliest_active_slot(control) is None or control["slots"].get(tab_no) == earliest_active_slot(control))
        )
        or need_passive_sniff
    )
    if need_capture:
        ae["capture_busy"] = True
    need_backup_dec = (
        not need_capture
        and api_allowed
        and ae.get("status") == "active"
        and bool(ae.get("enc_field"))
        and not ae.get("backup_dec_busy")
        and page not in (ae.get("decrypt_pages") or [])
        and len(ae.get("decrypt_pages") or []) < 3
    )
    if need_backup_dec:
        ae["backup_dec_busy"] = True
    sniff_sub = ae.get("sniff_path_sub")
    sniff_jpath = ae.get("sniff_json_path")

    captures = []
    req_start_map = {}
    loop = asyncio.get_running_loop()
    net_fut = loop.create_future()
    sniff_ef = ae.get("sniff_enc_field")
    attach_listener = need_capture or need_backup_dec or bool(sniff_sub)

    def _on_req(req):
        try:
            if req.resource_type in ("xhr", "fetch") and not _STATIC_EXT_RE.search(req.url):
                req_start_map[id(req)] = time.monotonic()
        except Exception:
            pass

    async def _on_resp(resp):
        try:
            req = resp.request
            if req.resource_type not in ("xhr", "fetch") or _STATIC_EXT_RE.search(resp.url):
                return
            t_r = time.monotonic()
            t_req = req_start_map.get(id(req), t0)
            txt = await resp.text()
            if need_capture or need_backup_dec:
                captures.append({
                    "url": resp.url,
                    "method": req.method,
                    "status": resp.status,
                    "req_headers": dict(req.headers),
                    "post_data": req.post_data,
                    "text": txt,
                    "rtt_ms": (t_r - t0) * 1000.0,
                    "t_resp": t_r,
                    "click_to_req_ms": (t_req - t0) * 1000.0,
                    "req_to_resp_ms": (t_r - t_req) * 1000.0,
                })
            if not net_fut.done():
                if EXPIRED_TEXT in txt:
                    net_fut.set_result(("expired", None, txt, t_r))
                elif sniff_sub and sniff_sub in resp.url and resp.status == 200:
                    check_txt = txt
                    if sniff_ef:
                        try:
                            dec = await _decrypt_api_response(control, txt)
                            if dec:
                                check_txt = dec
                        except Exception:
                            check_txt = ""
                    if check_txt:
                        inspect_backend_json(check_txt, diag, src=f"T{tab_no}")
                        note_total_rooms(control, check_txt)
                    val = _extract_remaining_from_payload(check_txt, sniff_jpath) if check_txt else None
                    if val is not None:
                        net_fut.set_result(("ok", val, check_txt, t_r))
        except Exception:
            pass

    try:
        # Strategy 3: quick 1ms JS check & dismiss any lingering popup from previous non-blocking close
        await ensure_popup_closed(page)
        # Instant page health guard: if tab degraded to `暂无数据` or `-- 至 --`, auto-refresh immediately!
        h_pre = await check_page_health(page)
        if h_pre.get("status") in ("broken", "loading_dash", "blank"):
            if need_capture:
                ae["capture_busy"] = False
            if need_backup_dec:
                ae["backup_dec_busy"] = False
            if not control.get("hold") and not stop.is_set():
                print(f"tab {tab_no}: 检测到异常页面({h_pre.get('reason')}) -> 自动刷新恢复")
                await reload_tab(tab_no, page, control)
            return
        # Silent guard: ensure 预约琴型 == 公用琴房 before querying (no noisy logs)
        if not await check_type(page):
            fixed_tp = False
            try:
                fixed_tp = await _run_with_bg_fallback(
                    page,
                    lambda: ensure_room_type(page),
                    lambda: check_type(page),
                    parallel=True,
                )
            except Exception:
                pass
            if not fixed_tp:
                if need_capture:
                    ae["capture_busy"] = False
                if need_backup_dec:
                    ae["backup_dec_busy"] = False
                control["locked"].add(tab_no)
                control["needs_reset"].add(tab_no)
                print(f"tab {tab_no}: ⚠️ 无法设为「{WANT_TYPE}」，已暂停该标签页查询。")
                return
            t0 = time.monotonic()
        if need_capture or need_backup_dec:
            try:
                await page.evaluate(JSON_PARSE_HOOK_JS)
            except Exception:
                pass

        if attach_listener:
            page.on("request", _on_req)
            page.on("response", _on_resp)
        try:
            # Strategy 3: Direct JS click (zero Playwright actionability/mouse-move overhead)
            await fast_click_text(page, "自动分配查询", timeout=15000)

            remaining = None
            body_text = ""
            t_ret = None
            state = None

            if sniff_sub and not need_capture and not need_backup_dec:
                # Race network response sniffer against DOM popup — network response wins in <1ms!
                dom_task = asyncio.create_task(wait_state(page, tab_no=tab_no, diag=diag))
                done_set, pending_set = await asyncio.wait(
                    {net_fut, dom_task},
                    timeout=CHECK_TIMEOUT_SECONDS,
                    return_when=asyncio.FIRST_COMPLETED,
                )
                if net_fut in done_set and not net_fut.cancelled():
                    dom_task.cancel()
                    try:
                        await dom_task
                    except BaseException:
                        pass
                    state, remaining, _, t_ret = net_fut.result()
                elif dom_task in done_set:
                    state = dom_task.result()
                else:
                    dom_task.cancel()
                    raise TimeoutError("check timed out waiting for query response")
            else:
                state = await wait_state(page, tab_no=tab_no, diag=diag)
        finally:
            if attach_listener:
                for ev, fn in (("request", _on_req), ("response", _on_resp)):
                    try:
                        page.remove_listener(ev, fn)
                    except Exception:
                        pass

        if state == "expired":
            if need_capture:
                ae["capture_busy"] = False
            if need_backup_dec:
                ae["backup_dec_busy"] = False
            await do_shift(tab_no, page, control, "website says the start time expired")
            return
        if state == "toast_retry":
            if need_capture:
                ae["capture_busy"] = False
            if need_backup_dec:
                ae["backup_dec_busy"] = False
            await asyncio.sleep(0.2)
            return
        if state in ("anomaly", "redirect"):
            if need_capture:
                ae["capture_busy"] = False
            if need_backup_dec:
                ae["backup_dec_busy"] = False
            await dismiss_any_modal(page)
            if state == "redirect":
                control["paused"] = True
                print(f">> tab {tab_no}: login/redirect · paused")
            elif not control.get("hold"):
                print(f"tab {tab_no}: 页面异常 -> 自动刷新恢复")
                await reload_tab(tab_no, page, control)
            return

        if remaining is None:
            remaining, body_text = await read_remaining_with_text(page)
            t_ret = time.monotonic()

        query_rtt = (t_ret or time.monotonic()) - t0
        prev_rem = control.get("last_remaining")
        if remaining is not None:
            note_query_return(control, query_rtt, t_ret)
            record_reading(control, remaining)
            auto_peak_check(control, remaining)

        # Strategy 1: single-flight capture & verify query API (ONLY 1 tab at a time!)
        if need_capture:
            if remaining is not None and captures:
                t_dom_done = t_ret or time.monotonic()
                for c_item in captures:
                    if "t_resp" in c_item:
                        c_item["resp_to_dom_ms"] = (t_dom_done - c_item["t_resp"]) * 1000.0
                slot_sig = (control.get("booking_date"), control["slots"].get(tab_no))
                ae["capture_attempts"] = ae.get("capture_attempts", 0) + 1
                # Await briefly inline (pure CryptoJS replay takes <10ms; HTTP verify takes ~2s on just 1 tab)
                # so the page is still on the exact same context and never races another tab!
                try:
                    await try_capture_and_verify_api(control, page, tab_no, list(captures), remaining, slot_sig)
                finally:
                    ae["capture_busy"] = False
            else:
                ae["capture_busy"] = False
        elif need_backup_dec:
            try:
                if remaining is not None and captures:
                    await try_register_backup_decryptor(control, page, tab_no, list(captures), remaining)
            finally:
                ae["backup_dec_busy"] = False

        target = active_target(control)
        acc1_should_fire = dispatch_extra_salvo_triggers(control, remaining, prev_rem) if remaining is not None else False

        if (acc1_should_fire and not control["booking"] and not control["paused"]
                and not control["hold"] and is_due(control, tab_no, 1)):
            print(f"tab {tab_no}: remaining = {remaining}, but this tab's start time has arrived - "
                  f"moving its time instead of booking")
            await fast_close_popup(page)
            await do_shift(tab_no, page, control, "system time reached the start time")
            return

        if (acc1_should_fire and not control["booking"] and not control["paused"]
                and not control["hold"]):
            sr = _salvo_round(control)
            sr["fired_ids"].add(1)
            sr["pending_ids"].add(1)
            control["booking"] = True
            control["booking_active"] = True
            try:
                tab_slot_lbl = (control["slots"].get(tab_no) or ("??:??",))[0]
                print(f"{time.strftime('%H:%M:%S')}  [{tab_slot_lbl}] tab {tab_no}: hit {remaining} -> book")
                if not body_text:
                    await wait_until(lambda: is_visible(page, "开始自动分配"), timeout=1.5, interval=0.02)
                    body_text = await page_text(page)
                wanted_room, floor = control["room"], control["floor"]
                digits = len(wanted_room) if wanted_room else ROOM_DIGITS
                before = set(room_candidates(body_text, digits)) if (wanted_room or floor) else set()
                t_tbk = time.monotonic()
                q_body_ref = ae.get("body")
                q_body_str = q_body_ref.decode("utf-8", errors="ignore") if isinstance(q_body_ref, (bytes, bytearray)) else (q_body_ref or "")
                tbk_fut = asyncio.get_running_loop().create_future()
                async def _on_tbk_resp(resp):
                    try:
                        req = resp.request
                        if req.resource_type not in ("xhr", "fetch") or _STATIC_EXT_RE.search(resp.url):
                            return
                        pd = req.post_data or ""
                        if q_body_str and pd == q_body_str:
                            return
                        txt = await resp.text()
                        if not tbk_fut.done():
                            tbk_fut.set_result((resp.url, req.method, resp.status, dict(req.headers), pd, txt, time.monotonic()))
                    except Exception:
                        pass
                page.on("response", _on_tbk_resp)
                try:
                    try:
                        await fast_click_text(page, "开始自动分配", timeout=5000)
                    except Exception:
                        control["booking"] = False
                        raise
                    control["booked"] = True
                    try:
                        u, m, st, hdrs, pd, txt, t_br = await asyncio.wait_for(tbk_fut, timeout=4.5)
                        bk_plain = await _decrypt_api_response(control, txt) if ae.get("enc_field") else txt
                        bk_rtt = (t_br - t_tbk) * 1000.0
                        if diag:
                            diag.log_net_probe("BOOK_XHR", u, m, st, bk_rtt, diag.protocol, hdrs, pd, txt,
                                               rem=remaining, extra={"pre_armed": True, "src": f"T{tab_no}",
                                                                     "decrypted_resp": _sanitize_body_for_log(bk_plain)[:450] if bk_plain else None})
                        if bk_plain:
                            ok_be, be_err, _ = inspect_backend_json(bk_plain, diag, src=f"BOOK_T{tab_no}")
                            if not ok_be and be_err and "处理中" not in be_err:
                                print(f"{time.strftime('%H:%M:%S')}  tab {tab_no}: book fail ({be_err[:50]})")
                                if diag:
                                    diag.log_book_flow({"trigger": f"T{tab_no}", "tab": tab_no, "rem": remaining,
                                                        "target": target, "book_rtt_ms": round(bk_rtt, 1),
                                                        "outcome": "backend_rejected", "err": be_err[:120]})
                                control["booked"] = False
                                control["booking"] = False
                                await dismiss_any_modal(page)
                                return
                    except asyncio.TimeoutError:
                        pass
                finally:
                    try:
                        page.remove_listener("response", _on_tbk_resp)
                    except Exception:
                        pass
                if diag:
                    diag.log_book_flow({"trigger": f"T{tab_no}", "tab": tab_no, "rem": remaining, "target": target,
                                        "query_ms": round(query_rtt * 1000, 1), "outcome": "clicked_waiting_room"})
                # Click already submitted -> resume live remaining-count monitoring IMMEDIATELY while waiting for room!
                control["booking_active"] = False
                try:
                    await after_booking(tab_no, page, control, remaining, before)
                except Exception as e:
                    control["needs_reset"].add(tab_no)
                    control["locked"].add(tab_no)
                    control["paused"] = True
                    print(f"\n!!! Tab {tab_no}: booked, but something went wrong afterwards ({str(e)[:100]}).")
                    print("    PAUSED - please check the page in Chrome by hand, then type r.\n")
                    alert("⚠️ 预约后出错 Problem after booking", f"Tab {tab_no}: please check Chrome.", "critical")
            finally:
                control["booking_active"] = False
            return

        # If Direct API just activated on this tab, keep this tab's popup OPEN as a pre-armed instant-book tab!
        api_slot = (ae.get("slot_sig") or (None, None))[1]
        same_api_slot = (api_slot is None) or (control["slots"].get(tab_no) == api_slot)
        api_just_armed = (
            is_api_allowed(control)
            and ae.get("status") == "active"
            and same_api_slot
            and not control.get("paused")
            and not control.get("hold")
            and not is_due(control, tab_no, SHIFT_LEAD_SECONDS + 5)
            and control.get("armed_tab") in (None, tab_no)
            and await is_visible(page, "开始自动分配")
        )
        if api_just_armed:
            control["armed_tab"] = tab_no
        else:
            if not body_text:
                await wait_until(lambda: is_visible(page, "关闭"), timeout=0.6, interval=0.02)
            await fast_close_popup(page)

        (control.get("tab_err_streak") or {}).pop(tab_no, None)
        cycle = time.monotonic() - t0
        stats["avg"] = 0.7 * stats["avg"] + 0.3 * cycle
        note_check_time(control, cycle)
        tab_slot_lbl = (control["slots"].get(tab_no) or ("??:??",))[0]
        if diag:
            diag.log_check(f"T{tab_no}", t0, t_ret or time.monotonic(), query_rtt, cycle, remaining, control["checking"], "ok", slot=tab_slot_lbl)
        print(f"{time.strftime('%H:%M:%S')}  [{tab_slot_lbl}] {f'tab {tab_no}:':<7s}  remaining = {str(remaining):>3s}  "
              f"(query {query_rtt:.2f}s, total {cycle:.2f}s)")
    except asyncio.CancelledError:
        raise
    except Exception as e:
        if need_capture:
            ae["capture_busy"] = False
        if need_backup_dec:
            ae["backup_dec_busy"] = False
        err_s = str(e)[:140]
        if (stop.is_set() or control.get("browser_closed") or page.is_closed()
                or "has been closed" in err_s or "TargetClosed" in err_s):
            if not stop.is_set() and not control.get("browser_closed"):
                purge_dead_tab(control, tab_no=tab_no, page=page, reason="closed_detected", announce=True)
            return
        streaks = control.setdefault("tab_err_streak", {})
        streaks[tab_no] = streaks.get(tab_no, 0) + 1
        if diag:
            diag.log_anomaly(tab_no, "CHECK_ERR", f"streak={streaks[tab_no]} {err_s}")
        print(f"tab {tab_no}: err ({err_s[:70]})")
        await dismiss_any_modal(page)
        is_stuck = (streaks[tab_no] >= 2 or "Timeout" in err_s or "destroyed" in err_s or "closed" in err_s
                    or not await is_visible(page, "自动分配查询"))
        if is_stuck and not control.get("hold") and not stop.is_set():
            try:
                await reload_tab(tab_no, page, control)
                (control.get("tab_err_streak") or {}).pop(tab_no, None)
                if diag:
                    diag.log_tab(tab_no, "recovered", "auto_reload")
                print(f"tab {tab_no}: recovered")
            except Exception as re_err:
                print(f"tab {tab_no}: 自动刷新恢复失败 ({str(re_err)[:80]})，已标记待重置。")
                control["needs_reset"].add(tab_no)
                control["locked"].add(tab_no)


async def _handle_page_dialog(d, lifecycle=None):
    try:
        ctrl = lifecycle.get("control") if lifecycle else None
        diag = ctrl.get("diag") if ctrl else None
        if diag and d.message:
            diag.log_site_text(0, f"js_dialog:{d.type}", d.message)
        if d.type == "beforeunload":
            await d.accept()
        else:
            await d.dismiss()
    except Exception:
        pass


async def _cleanup_lifecycle(lifecycle, stop):
    """Guaranteed fast, deadlock-free teardown for Command+Q (Chrome or Terminal), Ctrl+C, or `q`."""
    _arm_exit_watchdog(2.0)
    for key in ("pages_future", "sched_task", "watcher", "listener"):
        t = lifecycle.get(key)
        if t is not None and not t.done():
            t.cancel()
    tasks = list(lifecycle.get("tasks") or ())
    for t in tasks:
        if not t.done():
            t.cancel()
    if tasks:
        try:
            await asyncio.wait_for(asyncio.gather(*tasks, return_exceptions=True), timeout=1.2)
        except Exception:
            pass

    control = lifecycle.get("control")
    if control is not None:
        cancel_active_time_tasks(control)
        try:
            await control["http_pool"].close()
        except Exception:
            pass
        for ec in list(control.get("extra_contexts") or ()):
            try:
                await asyncio.wait_for(ec.close(), timeout=1.0)
            except Exception:
                pass
        if control.get("pool_browser"):
            try:
                await asyncio.wait_for(control["pool_browser"].close(), timeout=1.5)
            except Exception:
                pass
        for ea in list(control.get("extra_accounts") or ()):
            try:
                await asyncio.wait_for(save_extra_account_state(ea), timeout=0.6)
            except Exception:
                pass
            try:
                if ea.get("ctx"):
                    await asyncio.wait_for(ea["ctx"].close(), timeout=0.8)
            except Exception:
                pass
        if control.get("acc_browser"):
            try:
                await asyncio.wait_for(control["acc_browser"].close(), timeout=1.5)
            except Exception:
                pass
        if control.get("diag"):
            if control["diag"].check_records:
                print("\n" + control["diag"].summary_text(control, window_sec=60.0))
            control["diag"].close()

        # Keep Chrome open ONLY on normal `q` after booking (never when user pressed Command+Q / closed Chrome!)
        q_wait = lifecycle.get("queue")
        f_stop = lifecycle.get("force_stop")
        if (control.get("booked") and q_wait is not None and not lifecycle.get("force_quit")
                and not lifecycle.get("browser_closed") and not control.get("force_quit")):
            _cancel_exit_watchdog()
            print("Chrome stays open so you can finish on the page.")
            print("Press Enter here when you are done (this closes Chrome).")
            try:
                q_task = asyncio.create_task(q_wait.get())
                f_task = asyncio.create_task(f_stop.wait()) if f_stop is not None else None
                wait_set = {q_task, f_task} if f_task is not None else {q_task}
                _, pending = await asyncio.wait(wait_set, return_when=asyncio.FIRST_COMPLETED)
                for pt in pending:
                    pt.cancel()
            except (_ShutdownRequested, asyncio.CancelledError):
                pass
            _arm_exit_watchdog(2.0)

    ctx = lifecycle.get("ctx")
    if ctx is not None and not lifecycle.get("browser_closed"):
        lifecycle["closing_by_us"] = True
        try:
            await asyncio.wait_for(ctx.close(), timeout=1.2)
        except Exception:
            pass
    _terminate_child_procs()
    _cancel_exit_watchdog()


async def main():
    global PICKER_LOCK, SETUP_CONCURRENCY
    _cancel_exit_watchdog()
    PICKER_LOCK = asyncio.Lock()
    print(f"琴房监控 v{VERSION}")

    loop = asyncio.get_running_loop()
    stop = asyncio.Event()
    force_stop = asyncio.Event()
    done = asyncio.Event()
    lifecycle = {
        "ctx": None,
        "queue": None,
        "force_stop": force_stop,
        "browser_closed": False,
        "closing_by_us": False,
        "force_quit": False,
        "sig_count": 0,
        "control": None,
        "sched_task": None,
        "pages_future": None,
        "tasks": [],
        "listener": None,
        "watcher": None,
    }

    def trigger_shutdown(reason="signal", browser_closed=False):
        lifecycle["sig_count"] += 1
        if lifecycle["sig_count"] >= 2 and not browser_closed:
            _terminate_child_procs()
            os._exit(0)
        lifecycle["force_quit"] = True
        if browser_closed:
            lifecycle["browser_closed"] = True
        ctrl = lifecycle.get("control")
        if ctrl is not None:
            ctrl["force_quit"] = True
            if browser_closed:
                ctrl["browser_closed"] = True
            cancel_active_time_tasks(ctrl)
            hp = ctrl.get("http_pool")
            if hp is not None:
                hp.abort_all()
        if not stop.is_set():
            if browser_closed:
                print("\n>> browser closed · exit")
            else:
                print("\n>> exit")
        force_stop.set()
        stop.set()
        _arm_exit_watchdog(2.0)
        for key in ("pages_future", "sched_task", "watcher", "listener"):
            t = lifecycle.get(key)
            if t is not None and not t.done():
                t.cancel()
        for t in list(lifecycle.get("tasks") or ()):
            if not t.done():
                t.cancel()

    for sig in (signal.SIGINT, signal.SIGTERM, getattr(signal, "SIGHUP", None)):
        if sig is None:
            continue
        try:
            loop.add_signal_handler(sig, lambda s=sig: trigger_shutdown(f"sig:{s}", browser_closed=False))
        except (NotImplementedError, RuntimeError, ValueError):
            pass

    async with async_playwright() as p:
        try:
            await _run_main_session(p, loop, stop, done, lifecycle, trigger_shutdown)
        except (_ShutdownRequested, asyncio.CancelledError):
            pass
        except Exception:
            if not stop.is_set() and not lifecycle["force_quit"] and not lifecycle["browser_closed"]:
                raise
        finally:
            await _cleanup_lifecycle(lifecycle, stop)


async def _run_main_session(p, loop, stop, done, lifecycle, trigger_shutdown):
    global SETUP_CONCURRENCY
    if True:
        ctx = None
        while ctx is None and not stop.is_set():
            last_error = None
            for channel, folder in (("chrome", PROFILE_DIR), (None, PROFILE_DIR_CHROMIUM)):
                try:
                    options = dict(headless=False, no_viewport=True,
                                   args=CHROME_ARGS,
                                   ignore_default_args=["--enable-automation"])
                    if channel:
                        options["channel"] = channel
                    ctx = await p.chromium.launch_persistent_context(folder, **options)
                    lifecycle["ctx"] = ctx
                    def _on_page_closed(pg, reason="manual_closed"):
                        if lifecycle.get("closing_by_us"):
                            return
                        if id(pg) in (lifecycle.get("pre_closing") or ()):
                            lifecycle["pre_closing"].discard(id(pg))
                            return
                        ctrl = lifecycle.get("control")
                        if ctrl is not None and id(pg) in (ctrl.get("closing_pages") or ()):
                            ctrl["closing_pages"].discard(id(pg))
                            return
                        if ctrl is not None:
                            purge_dead_tab(ctrl, page=pg, reason=reason, announce=True)
                        # If all pages in Chrome are now closed, exit cleanly!
                        try:
                            remaining_open = [p_i for p_i in ctx.pages if not p_i.is_closed()]
                        except Exception:
                            remaining_open = []
                        if not remaining_open:
                            trigger_shutdown("all_pages_closed", browser_closed=True)

                    def _on_page_error(pg, err):
                        ctrl = lifecycle.get("control")
                        diag = ctrl.get("diag") if ctrl else None
                        if diag:
                            diag.log_anomaly(0, "JS_PAGEERROR", str(err)[:220], url=getattr(pg, "url", ""))

                    def _on_console_msg(pg, msg):
                        try:
                            if msg.type == "error":
                                ctrl = lifecycle.get("control")
                                diag = ctrl.get("diag") if ctrl else None
                                if diag:
                                    diag.log_anomaly(0, "CONSOLE_ERR", str(msg.text)[:220], url=getattr(pg, "url", ""))
                        except Exception:
                            pass

                    def _bind_page(pg):
                        pg.on("dialog", lambda d: asyncio.create_task(_handle_page_dialog(d, lifecycle)))
                        pg.on("close", lambda _p=pg: _on_page_closed(_p, "manual_closed"))
                        pg.on("crash", lambda _p=pg: _on_page_closed(_p, "crashed"))
                        pg.on("pageerror", lambda err, _p=pg: _on_page_error(_p, err))
                        pg.on("console", lambda msg, _p=pg: _on_console_msg(_p, msg))

                    ctx.on("close", lambda _c=None: None if lifecycle.get("closing_by_us") else trigger_shutdown("browser_close", browser_closed=True))
                    ctx.on("page", _bind_page)
                    for existing_pg in ctx.pages:
                        _bind_page(existing_pg)
                    break
                except Exception as e:
                    last_error = e
            if ctx is None:
                print("Could not open a browser:", str(last_error)[:200])
                print("Close any other window of this tool and try again. If it keeps failing, "
                      "delete the folder ~/.piano-monitor and start again.")
                await async_input("Press Enter to try again... ", stop=stop)

        if ctx is None or stop.is_set():
            return

        saved = load_settings()
        answers = {}
        reuse = False
        startup_extra = {}
        used = set()
        if saved:
            print(f"\n上次配置 ({saved.get('saved', '?')}):")
            for line in describe_settings(saved["answers"]):
                print(line)
            while True:
                raw_reuse = await async_input(
                    "沿用配置？[回车=沿用 / n=重设 / 改项如 website <链接> t 26 room 1841 s 15:30]: ",
                    stop=stop,
                )
                rmode, upd_ans, extra_o, chg_list, rerr = parse_startup_overrides(raw_reuse, saved["answers"])
                if rmode == "error":
                    print(f"  {rerr}")
                    continue
                if rmode == "reset":
                    reuse = False
                    break
                reuse = True
                saved["answers"] = upd_ans
                startup_extra = extra_o
                if chg_list:
                    print(">> override: " + ", ".join(chg_list))
                break

        async def ask(key, prompt):
            if reuse and key != "start" and key in saved["answers"] and key not in used:
                used.add(key)
                value = saved["answers"][key]
                answers[key] = value
                return value
            used.add(key)
            value = (await async_input(prompt, stop=stop)).strip()
            answers[key] = value
            return value

        saved_a = saved["answers"] if (saved and isinstance(saved.get("answers"), dict)) else {}
        extra_urls = load_extra_urls_from_answers(saved_a) if reuse else []
        url = ""
        while not url.startswith("http"):
            raw_u = await ask("url", "粘贴琴房预约链接 (支持多个链接空格分隔，不限个数): ")
            parsed_urls = extract_urls_from_text(raw_u)
            if parsed_urls:
                url = parsed_urls[0]
                answers["url"] = url
                for eu in parsed_urls[1:]:
                    if eu != url and eu not in extra_urls:
                        extra_urls.append(eu)
        if not reuse:
            raw_ex = (await async_input(
                "额外预约链接 (可选，不限个数，多个用空格分隔；直接回车跳过): ",
                stop=stop,
            )).strip()
            for eu in extract_urls_from_text(raw_ex):
                if eu != url and eu not in extra_urls:
                    extra_urls.append(eu)
        answers["extra_urls"] = json.dumps(extra_urls, ensure_ascii=False)
        if extra_urls:
            print(f">> 多链接协同: 主链接 + {len(extra_urls)} 个额外链接 (共 {1 + len(extra_urls)} 个)")

        saved_api_mode = saved_a.get("api_mode") if saved_a.get("api_mode") in ("auto", "off") else "auto"
        startup_peak = bool(startup_extra.get("peak", False))

        # Independent Normal tab config
        if reuse and saved_a.get("tabs_mode") == "manual" and str(saved_a.get("tabs", "")).isdigit():
            tabs_mode = "manual"
            normal_tabs = max(1, min(30, int(saved_a["tabs"])))
        else:
            tabs_mode = "auto"
            normal_tabs = AUTO_TABS_BROWSER if saved_api_mode == "off" else AUTO_TABS_API

        # Independent Peak tab config
        if saved_a.get("peak_tabs_mode") == "manual" and str(saved_a.get("peak_tabs", "")).isdigit():
            peak_tabs_mode = "manual"
            peak_tabs = max(1, min(30, int(saved_a["peak_tabs"])))
        else:
            peak_tabs_mode = "auto"
            peak_tabs = AUTO_TABS_BROWSER

        n_tabs = peak_tabs if startup_peak else normal_tabs
        answers["tabs_mode"] = tabs_mode
        answers["tabs"] = str(normal_tabs)
        answers["peak_tabs_mode"] = peak_tabs_mode
        answers["peak_tabs"] = str(peak_tabs)
        saved_auto_c = int(saved_a["auto_concurrency"]) if str(saved_a.get("auto_concurrency", "")).isdigit() and int(saved_a["auto_concurrency"]) >= 1 else HW_PROFILE["recommended"]
        if reuse and saved_a.get("concurrency_mode") == "manual" and str(saved_a.get("concurrency", "")).isdigit():
            conc_mode = "manual"
            auto_conc = saved_auto_c
            manual_conc = int(saved_a["concurrency"])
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

        async def safe_goto_page(pg, target_url, is_initial=False):
            """Navigate resiliently: retries if Chrome's startup about:blank/newtab interrupts goto."""
            if is_initial:
                try:
                    await pg.wait_for_load_state("domcontentloaded", timeout=2000)
                except Exception:
                    pass
                await asyncio.sleep(0.15)
            last_err = None
            for attempt in range(4):
                if stop.is_set() or pg.is_closed():
                    return False
                try:
                    await pg.goto(target_url, wait_until="domcontentloaded", timeout=30000)
                    return True
                except Exception as e:
                    last_err = e
                    es = str(e)
                    if stop.is_set() or pg.is_closed() or "has been closed" in es or "TargetClosed" in es:
                        return False
                    if "interrupted by another navigation" in es or "ERR_ABORTED" in es:
                        await asyncio.sleep(0.35 + 0.15 * attempt)
                        try:
                            # If the page already landed on the target host, wait for it instead of retrying
                            if urllib.parse.urlsplit(target_url).netloc in (pg.url or ""):
                                await pg.wait_for_load_state("domcontentloaded", timeout=10000)
                                return True
                        except Exception:
                            pass
                        continue
                    if attempt < 2:
                        await asyncio.sleep(0.4)
                        continue
                    raise
            if last_err is not None:
                raise last_err
            return False

        async def open_tab(first_page=None):
            async def _go():
                if stop.is_set():
                    return None
                pg = first_page
                is_init = pg is not None
                if pg is None or pg.is_closed():
                    pg = await ctx.new_page()
                    is_init = False
                try:
                    ok = await safe_goto_page(pg, url, is_initial=is_init)
                    if ok:
                        return pg
                except Exception:
                    if stop.is_set():
                        return None
                    # If the initial startup tab was wedged by about:blank, open a fresh tab and replace it!
                    if is_init:
                        fresh = await ctx.new_page()
                        ok2 = await safe_goto_page(fresh, url, is_initial=False)
                        if ok2:
                            try:
                                if not pg.is_closed():
                                    lifecycle.setdefault("pre_closing", set()).add(id(pg))
                                    await pg.close()
                            except Exception:
                                pass
                            return fresh
                    raise
                return pg if (not stop.is_set() and not pg.is_closed()) else None
            if open_sem is not None:
                async with open_sem:
                    return await _go()
            return await _go()

        blank = ctx.pages[0] if ctx.pages else None
        jobs = [open_tab(blank)] + [open_tab() for _ in range(n_tabs - 1)]
        pages_future = asyncio.ensure_future(asyncio.gather(*jobs))
        lifecycle["pages_future"] = pages_future

        shift_by = {n: SHIFT_MINUTES for n in range(1, n_tabs + 1)}
        group_b = set()
        if reuse:
            peak = bool(startup_extra.get("peak", False))
            peak_auto_choice = saved_a.get("peak_auto", "n") == "y"
            answers["peak"] = "n"
        else:
            raw = (await async_input(
                f"\n是否开启高峰模式 (PEAK mode)? 每 {RELEASE_STEP} 分钟放号窗口抢房\n"
                f"  直接按回车默认 n (关闭) | 输入 y 开启本次高峰模式 | 输入 auto 剩余0自动开启 [n/y/auto]: ",
                stop=stop,
            )).strip().lower()
            peak = raw in ("y", "yes")
            peak_auto_choice = (raw == "auto")
            answers["peak"] = "n"   # 永远不把高峰模式持久化为 y，确保下次启动默认仍为关闭
            if peak or peak_auto_choice:
                raw_ptabs = (await async_input(
                    f"[高峰模式] 独立标签页数 (纯Tab抢房，与普通模式独立，直接回车默认 [{peak_tabs}]): ",
                    stop=stop,
                )).strip().lower()
                if raw_ptabs == "auto":
                    peak_tabs_mode = "auto"
                    peak_tabs = AUTO_TABS_BROWSER
                elif raw_ptabs.isdigit() and 1 <= int(raw_ptabs) <= 30:
                    peak_tabs_mode = "manual"
                    peak_tabs = int(raw_ptabs)
                answers["peak_tabs_mode"] = peak_tabs_mode
                answers["peak_tabs"] = str(peak_tabs)
            if peak and n_tabs != peak_tabs:
                prev_fut = pages_future
                if peak_tabs > n_tabs:
                    extra_jobs = [open_tab() for _ in range(peak_tabs - n_tabs)]
                    async def _merge_pages(pf, ej):
                        a_pgs, b_pgs = await asyncio.gather(pf, asyncio.gather(*ej))
                        return list(a_pgs) + list(b_pgs)
                    pages_future = asyncio.ensure_future(_merge_pages(prev_fut, extra_jobs))
                else:
                    async def _trim_pages(pf, keep_k):
                        pgs = list(await pf)
                        for extra_pg in pgs[keep_k:]:
                            try:
                                await extra_pg.close()
                            except Exception:
                                pass
                        return pgs[:keep_k]
                    pages_future = asyncio.ensure_future(_trim_pages(prev_fut, peak_tabs))
                lifecycle["pages_future"] = pages_future
                n_tabs = peak_tabs
                shift_by = {n: SHIFT_MINUTES for n in range(1, n_tabs + 1)}

        init_date, _ = default_date_and_start(datetime.now(), peak=peak, booking_date=startup_extra.get("date"))

        def default_start():
            nonlocal init_date
            bdate, start = default_date_and_start(datetime.now(), peak=peak, booking_date=init_date)
            init_date = bdate
            return start

        auto = "y"
        answers["auto"] = "y"
        typed_start = ""
        stagger_on = False
        if auto != "n":
            if n_tabs >= 2:
                if "stagger" in startup_extra:
                    stagger_on = bool(startup_extra["stagger"])
                    answers["stagger"] = "y" if stagger_on else "n"
                elif tabs_mode == "auto" and saved_api_mode != "off":
                    stagger_on = True
                    answers["stagger"] = "y"
                else:
                    ans = (await ask("stagger", "是否分两组错开 5 分钟换时段？[Y/n]: ")).lower()
                    stagger_on = ans != "n"
                if stagger_on and not peak:
                    group_b = {n for n in range(1, n_tabs + 1) if (n - 1) % 2 == 1}
                    for n in shift_by:
                        shift_by[n] = 2 * SHIFT_MINUTES
            else:
                stagger_on = saved_a.get("stagger", "y").lower() != "n"
            def_s = default_start()
            if startup_extra.get("start"):
                typed_start = startup_extra["start"]
            else:
                if init_date > datetime.now().date():
                    print(f">> date: {fmt_date_short(init_date)} {def_s}")
                while True:
                    date_hint = f"{fmt_date_short(init_date)} {def_s}"
                    ans = await ask("start", f"预约开始时间 (直接回车默认 {date_hint}，或输入如 07:00 / 15:30): ")
                    if not ans:
                        break
                    choice, err = check_start_choice(ans, datetime.now(), booking_date=init_date)
                    if choice:
                        typed_start = choice
                        break
                    print("  " + err)

        saved_norm_t = int(saved_a["target"]) if str(saved_a.get("target", "")).isdigit() and int(saved_a["target"]) >= 1 else None
        saved_peak_t = int(saved_a["peak_target"]) if str(saved_a.get("peak_target", "")).isdigit() and int(saved_a["peak_target"]) >= 1 else 1

        if reuse and saved_norm_t is not None:
            target = saved_norm_t
            peak_target = saved_peak_t
            answers["target"] = str(target)
            answers["peak_target"] = str(peak_target)
            pass
        elif peak:
            peak_target = None
            while peak_target is None:
                raw = (await async_input(
                    f"\n[高峰模式] 目标剩余数量 (Book when remaining == X, 直接回车沿用 [{saved_peak_t}]): ",
                    stop=stop,
                )).strip()
                if raw == "":
                    peak_target = saved_peak_t
                elif raw.isdigit() and int(raw) >= 1:
                    peak_target = int(raw)
                else:
                    print("  Please type a whole number >= 1, for example 1 or 10.")
            target = saved_norm_t if saved_norm_t is not None else peak_target
            answers["target"] = str(target)
            answers["peak_target"] = str(peak_target)
        else:
            target = None
            while target is None:
                prompt_t = (f"\n[普通模式] 目标剩余数量 (Book when remaining == X, 直接回车沿用 [{saved_norm_t}]): "
                            if saved_norm_t is not None else
                            "\n[普通模式] 目标剩余数量 (Book when remaining == X, 如 26): ")
                raw = (await async_input(prompt_t, stop=stop)).strip()
                if raw == "" and saved_norm_t is not None:
                    target = saved_norm_t
                elif raw.isdigit() and int(raw) >= 1:
                    target = int(raw)
                else:
                    print("  Please type a whole number >= 1, for example 26.")
            peak_target = saved_peak_t
            if peak_auto_choice:
                while True:
                    raw_pt = (await async_input(
                        f"[高峰模式] 独立目标剩余数量 (自动进入高峰时使用, 直接回车沿用 [{saved_peak_t}]): ",
                        stop=stop,
                    )).strip()
                    if raw_pt == "":
                        peak_target = saved_peak_t
                        break
                    if raw_pt.isdigit() and int(raw_pt) >= 1:
                        peak_target = int(raw_pt)
                        break
                    print("  Please type a whole number >= 1, for example 1.")
            answers["target"] = str(target)
            answers["peak_target"] = str(peak_target)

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

        if not (reuse and "daily" in saved["answers"]):
            print("\n每日定时重启: 每天到点自动刷新并按当前配置重新监控（需保持 Mac 不休眠）。")
        daily_time = None
        while True:
            raw = await ask("daily", "每日启动时间 (如 12:40，直接回车跳过): ")
            if raw == "":
                break
            daily_time = parse_clock(raw)
            if daily_time:
                break
            print("  请输入如 12:40 的时间，或直接回车跳过。")
        if not (reuse and "notify" in saved["answers"]):
            print("\n手机推送通知 (免费): 支持 Bark（粘贴 Key 或链接）或 ntfy（输入 ntfy:主题）。")
        raw = await ask("notify", "推送 Key (直接回车跳过): ")
        NOTIFY["bark"], NOTIFY["ntfy"] = parse_notify(raw)
        if NOTIFY["bark"] or NOTIFY["ntfy"]:
            notify("琴房监控", "Notifications work 通知正常 ✅", "passive")
            print("A test message was sent to your iPhone.")
        answers["peak"] = "n"
        answers["peak_auto"] = "y" if peak_auto_choice else "n"
        answers["speed"] = startup_extra.get("speed", "auto")
        if saved_a.get("inflight_mode") in ("auto", "manual"):
            answers["inflight_mode"] = saved_a["inflight_mode"]
        if str(saved_a.get("inflight", "")).isdigit():
            answers["inflight"] = str(saved_a["inflight"])
        if saved_a.get("gap_mode") in ("auto", "manual"):
            answers["gap_mode"] = saved_a["gap_mode"]
        if saved_a.get("manual_gap"):
            answers["manual_gap"] = str(saved_a["manual_gap"])
        if saved_a.get("rate_mode") in ("auto", "manual", "max"):
            answers["rate_mode"] = saved_a["rate_mode"]
        if saved_a.get("target_rate"):
            answers["target_rate"] = str(saved_a["target_rate"])
        if saved_a.get("api_mode") in ("auto", "off"):
            answers["api_mode"] = saved_a["api_mode"]
        if str(saved_a.get("pools", "")).isdigit():
            answers["pools"] = str(saved_a["pools"])
        if saved_a.get("salvo_mode") in ("spread", "sync"):
            answers["salvo_mode"] = saved_a["salvo_mode"]
        if str(saved_a.get("salvo_lead", "")).isdigit():
            answers["salvo_lead"] = str(saved_a["salvo_lead"])
        if saved_a.get("other_policy") in ("ask", "keep", "cancel"):
            answers["other_policy"] = saved_a["other_policy"]
        if str(saved_a.get("api_queue_size", "")).isdigit():
            answers["api_queue_size"] = str(saved_a["api_queue_size"])
        if saved_a.get("precal_mode") in ("on", "auto", "off"):
            answers["precal_mode"] = saved_a["precal_mode"]
        if saved_a.get("precal_memory"):
            answers["precal_memory"] = saved_a["precal_memory"] if isinstance(saved_a["precal_memory"], str) else json.dumps(saved_a["precal_memory"], ensure_ascii=False)
        answers.pop("start", None)
        save_settings(answers)
        if daily_time:
            try:
                _start_caffeinate()
            except Exception:
                pass

        # ---- 2. wait for user login, then start command listener BEFORE initial setup so `s HH:MM` can interrupt it
        pages = await pages_future
        lifecycle["pages_future"] = None
        if stop.is_set():
            return
        pages = [pg for pg in pages if pg is not None and not pg.is_closed()]
        if not pages:
            return
        n_tabs = len(pages)
        chosen = list(enumerate(pages, 1))
        pre_extra_accounts = []
        pre_acc_browser = None
        if extra_urls:
            tmp_ctrl = {"pw": p, "acc_browser": None, "extra_accounts": []}
            for eu in extra_urls:
                await open_extra_account(tmp_ctrl, eu)
            pre_extra_accounts = tmp_ctrl["extra_accounts"]
            pre_acc_browser = tmp_ctrl["acc_browser"]
        extra_msg = f" + {len(pre_extra_accounts)} 个独立隔离账号窗口" if pre_extra_accounts else ""
        await async_input(f"\n已打开 {n_tabs} 个标签页{extra_msg}（如需登录请先在浏览器登录并刷新），准备好后按回车开始自动配置...", stop=stop)

        queue = asyncio.Queue()
        lifecycle["queue"] = queue
        start_input_thread(loop, queue, stop=stop)
        busy = {n: False for n, _ in chosen}
        control = {"target": target, "peak_target": peak_target, "paused": False, "booked": False, "shift_by": shift_by,
                   "slots": {}, "reread": False, "dead": set(),
                   "last_remaining": None, "checking": 0, "api_checking": 0, "tab_checking": 0, "mode": None, "hold": False,
                   "last_start": None, "booking": False, "needs_reset": set(), "retime": None,
                   "base_start": None, "booking_date": init_date, "date_exhausted": False,
                   "retime_gen": 0, "retime_task": None, "shift_tasks": {},
                   "url": url, "group_b": group_b,
                   "speed": answers["speed"], "history": [], "mode_since": 0.0,
                   "check_times": [], "manual": set(),
                   "answers": answers, "daily_time": daily_time, "cycle_date": datetime.now().date(),
                   "peak_auto": answers["peak_auto"] == "y", "peak_by_auto": False, "zero_count": 0,
                   "room": room, "locked": set(), "wrong_rooms": 0, "room_log": [], "spawn": None,
                   "floor": floor, "peak": peak, "next_window": None, "confirm": None,
                   "pw": p, "ctx": ctx, "chosen": chosen, "busy": busy, "tab_lock": asyncio.Lock(),
                   "tabs_mode": tabs_mode, "normal_tabs": normal_tabs,
                   "peak_tabs_mode": peak_tabs_mode, "peak_tabs": peak_tabs,
                   "tabs_synced_profile": "peak" if peak else "normal",
                   "manual_close_hold": False, "scaling_tabs": False,
                   "pools": 1, "extra_contexts": [], "pool_browser": None,
                   "extra_accounts": [], "acc_browser": None, "extra_sync_busy": False,
                   "salvo_mode": saved_a.get("salvo_mode") if saved_a.get("salvo_mode") in ("spread", "sync") else "sync",
                   "salvo_lead": int(saved_a["salvo_lead"]) if str(saved_a.get("salvo_lead", "")).isdigit() else 1,
                   "other_policy": saved_a.get("other_policy") if saved_a.get("other_policy") in ("ask", "keep", "cancel") else "ask",
                   "salvo_round": None, "total_rooms": None,
                   "auto_setup": auto != "n", "stagger": stagger_on,
                   "concurrency_mode": conc_mode, "auto_concurrency": auto_conc, "concurrency": manual_conc,
                   "booking_active": False, "resolving_room": None, "armed_tab": None, "next_armed_tab": None,
                   "api_queue_size": int(saved_a["api_queue_size"]) if str(saved_a.get("api_queue_size", "")).isdigit() else API_QUEUE_SIZE,
                   "precal_mode": saved_a.get("precal_mode") if saved_a.get("precal_mode") in ("on", "auto", "off") else "auto",
                   "precal_memory": load_precal_memory(saved_a),
                   "manual_target_override": bool(startup_extra.get("manual_target")),
                   "cal_tracker": None, "precal_state": None,
                   "bg_setup_task": None, "tab_recover_at": {},
                   "query_rtts": [], "return_times": [], "last_return_at": None,
                   "inflight_mode": saved_a.get("inflight_mode") if saved_a.get("inflight_mode") in ("auto", "manual") else "auto",
                   "inflight": int(saved_a["inflight"]) if str(saved_a.get("inflight", "")).isdigit() else 0,
                   "rate_mode": saved_a.get("rate_mode") if saved_a.get("rate_mode") in ("auto", "manual", "max") else "auto",
                   "target_rate": float(saved_a["target_rate"]) if (saved_a.get("rate_mode") == "manual" and re.fullmatch(r"\d+(?:\.\d+)?", str(saved_a.get("target_rate", "")))) else None,
                   "gap_mode": "manual" if (saved_a.get("gap_mode") == "manual" and saved_a.get("manual_gap")) else "auto",
                   "manual_gap": float(saved_a["manual_gap"]) if (saved_a.get("gap_mode") == "manual" and re.fullmatch(r"\d+(?:\.\d+)?", str(saved_a.get("manual_gap", "")))) else None,
                   "api_mode": saved_a.get("api_mode") if saved_a.get("api_mode") in ("auto", "off") else "auto",
                   "api_engine": {"status": "idle", "probing": False, "fail_streak": 0, "queue": {}, "slot_gen": 0, "queue_gen": 0},
                   "http_pool": KeepAliveHttpPool(max_workers=32),
                   "diag": DiagLogger(),
                   "closing_pages": set(),
                   "tab_err_streak": {},
                   "browser_closed": lifecycle["browser_closed"],
                   "force_quit": lifecycle["force_quit"]}
        control["extra_accounts"] = pre_extra_accounts
        control["acc_browser"] = pre_acc_browser
        reset_salvo_round(control)
        lifecycle["control"] = control
        apply_concurrency(control)
        control["diag"].log_event("SESSION", {
            "version": VERSION, "platform": sys.platform, "hw": HW_PROFILE,
            "tabs": len(chosen), "api_mode": control["api_mode"],
            "rate_mode": control["rate_mode"], "target_rate": control["target_rate"],
            "inflight_mode": control["inflight_mode"], "inflight": control["inflight"],
        })
        pass
        stats = {"avg": FIRST_GUESS_CYCLE}
        tasks = lifecycle["tasks"]

        # Start listener early so `s HH:MM` or `q` works immediately during initial setup!
        listener = asyncio.create_task(safe_listener(queue, control, stop, done))
        lifecycle["listener"] = listener

        if auto != "n":
            base = None
            if typed_start:
                choice, err = check_start_choice(typed_start, datetime.now(), booking_date=control["booking_date"])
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
            print(f">> 已跳过自动时段配置（setup off）。注意：首次查询前仍会自动校对「预约琴型={WANT_TYPE}」，输入 setup on 可恢复全自动。")

        if stop.is_set():
            return

        if control.get("bg_setup_task") is None:
            await refresh_slots(chosen, control)
        print(format_dashboard(control) + "\n")
        watcher = asyncio.create_task(watch_manual_checks(chosen, control, busy, stop))
        lifecycle["watcher"] = watcher

        async def run(n, pg):
            busy[n] = True
            try:
                await check_once(n, pg, control, stop, stats)
            finally:
                if n in busy:
                    busy[n] = False
                control["tab_checking"] = max(0, control["tab_checking"] - 1)
                control["checking"] = max(0, control["checking"] - 1)

        async def run_api():
            try:
                await check_once_direct_api(control, chosen, busy, stop)
            finally:
                control["api_checking"] = max(0, control["api_checking"] - 1)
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

        sched = {"i": 0, "announced": False, "dead_announced": False, "window_open": None,
                 "wait_announced_for": None, "last_wait_print": 0.0,
                 "gap": None, "inflight_logged": None, "next_launch": 0.0, "next_tab_launch": 0.0,
                 "last_probe": 0.0, "last_diag_summary": time.monotonic()}

        def spawn(coro):
            tasks[:] = [t for t in tasks if not t.done()]
            task = asyncio.create_task(coro)

            def finished(t):
                if t.cancelled():
                    return
                exc = t.exception()
                if exc is not None:
                    if control.get("diag"):
                        control["diag"].log_anomaly(0, "BG_TASK_ERR", repr(exc)[:200])
                    print(f">> 后台任务异常已隔离: {str(exc)[:90]} (主监控继续运行)")
            task.add_done_callback(finished)
            tasks.append(task)
            return task

        control["spawn"] = spawn

        async def scheduler():
            while not stop.is_set():
                sync_tabs_state(control, chosen, busy)
                if daily_due(control, datetime.now()):
                    if control["checking"] > 0 or any(busy.values()):
                        await asyncio.sleep(0.2)
                        continue
                    await daily_rollover(chosen, control)
                    sched["announced"] = False
                    sched["dead_announced"] = False
                    sched["window_open"] = None
                    continue
                # Proactive date rollover: if today has no bookable slots left before 22:00
                # and every live tab's slot is expired/missing, mark today finished and roll over to tomorrow 07:00!
                now_roll = datetime.now()
                cur_bdate = control.get("booking_date") or now_roll.date()
                if (chosen and cur_bdate == now_roll.date()
                        and earliest_slot_for_date(now_roll, cur_bdate) is None
                        and not control.get("date_exhausted") and control.get("auto_setup", True)
                        and not control.get("hold")):
                    all_past = True
                    for n_chk, _ in list(chosen):
                        if n_chk in control["dead"]:
                            continue
                        sl = control["slots"].get(n_chk)
                        if sl and not is_due(control, n_chk, SHIFT_LEAD_SECONDS):
                            all_past = False
                            break
                    if all_past:
                        for n_chk, _ in list(chosen):
                            control["dead"].add(n_chk)
                            control["slots"].pop(n_chk, None)

                if chosen and all(n in control["dead"] for n, _ in list(chosen)):
                    if not control.get("date_exhausted") and control.get("auto_setup", True) and not control.get("hold"):
                        if control["checking"] > 0 or any(busy.values()):
                            await asyncio.sleep(0.2)
                            continue
                        rolled = await rollover_to_next_date(chosen, control)
                        if rolled:
                            sched["announced"] = False
                            sched["dead_announced"] = False
                            sched["window_open"] = None
                            sched["next_launch"] = 0.0; sched["next_tab_launch"] = 0.0
                            continue
                    if not sched["dead_announced"]:
                        sched["dead_announced"] = True
                        control["paused"] = True
                        sched["announced"] = True
                        cur_d = control.get("booking_date") or datetime.now().date()
                        print(f"\nNo booking slot is left before {LATEST_END} on {fmt_date_short(cur_d)} "
                              f"(and no later date is available). The tool stays open (paused).")
                        print("   Type `date tomorrow` / `r` to retry, or q + Enter to quit.\n")
                        if control.get("daily_time"):
                            print(f"   Daily mode: tomorrow at {control['daily_time']} it starts again by itself.\n")
                        notify("琴房监控", f"{fmt_date_short(cur_d)} 已无可用时段且暂无更晚日期", "passive")
                    await asyncio.sleep(0.5)
                    continue
                if control["hold"]:
                    if not sched["announced"] and not any(busy.values()):
                        print(">> status: hold")
                        sched["announced"] = True
                    await asyncio.sleep(0.3)
                    continue

                # 1) Explicit user global retime (`s HH:MM` / `date`): interrupt & align all tabs
                if control["retime"]:
                    if control["checking"] > 0 or any(busy.values()):
                        await asyncio.sleep(0.1)
                        continue
                    rt = asyncio.create_task(reset_and_retime(chosen, control, allow_reset=not control["paused"]))
                    control["retime_task"] = rt
                    try:
                        await rt
                    except DateNotAvailableError as e:
                        print(f"\n>> {e}（已暂停，请输入 date today 或其他有效日期）\n")
                        control["paused"] = True
                    except asyncio.CancelledError:
                        if stop.is_set():
                            raise
                    finally:
                        if control.get("retime_task") is rt:
                            control["retime_task"] = None
                    continue

                # 2) Independent non-blocking background recovery for individual broken/used tabs:
                # NEVER blocks remaining-count monitoring!
                if control["needs_reset"] and not control["paused"]:
                    now_rec = time.monotonic()
                    rec_at = control.setdefault("tab_recover_at", {})
                    for rn_bad in list(control["needs_reset"]):
                        if busy.get(rn_bad) or rn_bad in control["dead"]:
                            continue
                        if now_rec < rec_at.get(rn_bad, 0.0):
                            continue
                        pg_bad = _live_page_for_tab(control, rn_bad, None)
                        if pg_bad is not None:
                            busy[rn_bad] = True
                            rec_at[rn_bad] = now_rec + 5.0
                            spawn(recover_broken_tab_task(rn_bad, pg_bad, control, busy))

                if control.get("reread"):
                    control["reread"] = False
                    await refresh_slots(chosen, control)

                now_dt = datetime.now()
                # Keep extra accounts (Account 2..N) synced to Account 1's active slot & hot-armed (0ms click!)
                if (active_extra_accounts(control) and not control["paused"] and not control["hold"]
                        and not control["booking"] and not control.get("extra_sync_busy")):
                    p_tabs_ex = primary_slot_tabs(control)
                    p_slots_ex = [control["slots"][nn][0] for nn in p_tabs_ex if nn in control.get("slots", {})]
                    want_ex_s = min(p_slots_ex, key=to_min) if p_slots_ex else None
                    want_ex_pl = plan_for_start(want_ex_s) if want_ex_s else None
                    need_ex = False
                    for ea in active_extra_accounts(control):
                        if ea.get("busy"):
                            continue
                        if want_ex_pl and ea.get("slot") != (want_ex_pl[0], want_ex_pl[1]):
                            need_ex = True
                            break
                        if (not control.get("peak") and not ea.get("armed")
                                and not _salvo_round(control)["fired_ids"]
                                and (control.get("last_remaining") or 0) > 0):
                            need_ex = True
                            break
                    if need_ex and want_ex_s:
                        async def _do_ex_sync(bs=want_ex_s):
                            control["extra_sync_busy"] = True
                            try:
                                await sync_extra_accounts(control, base_start=bs, arm=True)
                            finally:
                                control["extra_sync_busy"] = False
                        spawn(_do_ex_sync())

                # 5-Shot Sliding API Magazine + 0ms Dual-Armed Relay:
                # (A) Whenever active API slot hits -SHIFT_LEAD_SECONDS, swap to queued next API in 0ms!
                ae_cur = control.get("api_engine") or {}
                if (is_api_allowed(control) and ae_cur.get("status") == "active"
                        and not control["paused"] and not control["hold"] and not control["booking"]):
                    cur_sig = ae_cur.get("slot_sig")
                    cur_bdate_api = (cur_sig[0] if (cur_sig and cur_sig[0]) else (control.get("booking_date") or now_dt.date()))
                    cur_rng_api = cur_sig[1] if (cur_sig and len(cur_sig) >= 2) else None
                    if cur_rng_api and now_dt >= slot_start_dt(cur_rng_api[0], now_dt, cur_bdate_api) - timedelta(seconds=SHIFT_LEAD_SECONDS):
                        promote_queued_api(control, reason=f"时段 {cur_rng_api[0]} 到点自动换弹", force_next=True)
                        cur_sig = ae_cur.get("slot_sig")
                        cur_rng_api = cur_sig[1] if (cur_sig and len(cur_sig) >= 2) else None

                    # (B) Background magazine loader: keep next 5 future 5-min APIs pre-loaded & topped up!
                    q_want_now = desired_api_queue_slots(control)
                    q_cur_now = prune_expired_api_queue(control, now_dt)
                    need_mag_load = bool(q_want_now) and any(k not in q_cur_now for k in q_want_now)
                    if need_mag_load and not ae_cur.get("queue_busy") and len(chosen) >= 2:
                        # Prefer a spare tab that is NOT armed_tab, NOT next_armed_tab, NOT source_tab
                        # (e.g. Tab 3 in default 3-tab API mode; falls back to non-armed Tab 2 in 2-tab mode)
                        arm_no = control.get("armed_tab")
                        narm_no = control.get("next_armed_tab")
                        src_no_cur = ae_cur.get("source_tab")
                        loader_pick = None
                        for pass_strict in (True, False):
                            for ln, lpg in list(chosen):
                                if (busy.get(ln) or ln in control["dead"] or ln in control["locked"]
                                        or ln in control["manual"] or ln == arm_no or ln == narm_no):
                                    continue
                                if pass_strict and ln == src_no_cur:
                                    continue
                                if pass_strict and len(chosen) >= 3 and cur_rng_api and control["slots"].get(ln) == (add_minutes(cur_rng_api[0], SHIFT_MINUTES), plan_for_start(add_minutes(cur_rng_api[0], SHIFT_MINUTES))[1] if plan_for_start(add_minutes(cur_rng_api[0], SHIFT_MINUTES)) else None):
                                    # Keep one tab dedicated to next-slot pre-arm when >= 3 tabs exist!
                                    continue
                                loader_pick = (ln, lpg)
                                break
                            if loader_pick is not None:
                                break
                        if loader_pick is not None:
                            ln, lpg = loader_pick
                            ae_cur["queue_busy"] = True
                            ae_cur["queue_loader_tab"] = ln
                            busy[ln] = True
                            ae_cur["queue_task"] = spawn(fill_api_magazine_task(ln, lpg, control, busy))

                    # (C) 25s before current slot expires, pre-arm an idle tab on `cur_s + 5m` so booking is ALSO 0ms!
                    if (cur_rng_api and not ae_cur.get("prearm_busy") and control.get("next_armed_tab") is None
                            and now_dt >= slot_start_dt(cur_rng_api[0], now_dt, cur_bdate_api) - timedelta(seconds=RELAY_LEAD_SECONDS)):
                        nxt_pl = plan_for_start(add_minutes(cur_rng_api[0], SHIFT_MINUTES))
                        nxt_rng = (nxt_pl[0], nxt_pl[1]) if nxt_pl else None
                        if nxt_rng:
                            for pn, ppg in list(chosen):
                                if (pn != control.get("armed_tab") and pn != ae_cur.get("queue_loader_tab")
                                        and not busy.get(pn) and pn not in control["dead"]
                                        and pn not in control["locked"] and pn not in control["manual"]
                                        and control["slots"].get(pn) == nxt_rng):
                                    ae_cur["prearm_busy"] = True
                                    busy[pn] = True
                                    spawn(prearm_next_slot_tab(pn, ppg, control, busy))
                                    break

                # Pre-Booking Room Calibration (`precal`: on / auto / off):
                # Runs ONLY on steady downward descent, outside 5-min release windows, >=150s before slot start!
                precal_go, _, _, precal_slot = precal_need_and_gate(control, now_dt=now_dt, now_m=time.monotonic())
                if precal_go and precal_slot:
                    ae_pc = control.get("api_engine") or {}
                    arm_no_pc = control.get("armed_tab")
                    loader_pc = ae_pc.get("queue_loader_tab")
                    probe_pick = None
                    # Prefer an idle non-armed tab on `precal_slot`, then any idle tab on `precal_slot`, then any idle tab
                    for pass_lvl in (0, 1, 2):
                        for pn, ppg in list(chosen):
                            if (busy.get(pn) or pn in control["dead"] or pn in control["locked"]
                                    or pn in control["manual"] or pn == loader_pc or pn == control.get("next_armed_tab")):
                                continue
                            if pass_lvl == 0 and (pn == arm_no_pc or control["slots"].get(pn) != precal_slot):
                                continue
                            if pass_lvl == 1 and control["slots"].get(pn) != precal_slot:
                                continue
                            probe_pick = (pn, ppg)
                            break
                        if probe_pick is not None:
                            break
                    if probe_pick is not None:
                        pn, ppg = probe_pick
                        busy[pn] = True
                        spawn(run_precal_probe(pn, ppg, control, busy, control["last_remaining"], precal_slot))

                due = None
                loader_skip = (control.get("api_engine") or {}).get("queue_loader_tab")
                for n, pg in list(chosen):
                    if (busy.get(n) or n in control["dead"] or n in control["locked"]
                            or n in control["manual"] or n == loader_skip):
                        continue
                    if is_due(control, n, SHIFT_LEAD_SECONDS):
                        due = (n, pg, "system time reached the start time")
                        break
                    if needs_preshift(control, n, now_dt):
                        due = (n, pg, f"peak mode: start time moved before the release at "
                                      f"{next_release_time(now_dt):%H:%M}")
                        break
                if due:
                    if control.get("armed_tab") == due[0]:
                        control["armed_tab"] = None
                        await fast_close_popup(due[1])
                    if control.get("next_armed_tab") == due[0]:
                        control["next_armed_tab"] = None
                        await fast_close_popup(due[1])
                    busy[due[0]] = True
                    sched["wait_announced_for"] = None
                    control["shift_tasks"][due[0]] = spawn(run_shift(*due))
                    await asyncio.sleep(0.1)
                    continue

                # Instant silence while a tab is executing booking click / reading room / waiting for y/n confirm
                confirm_open = bool(control.get("confirm") and not control["confirm"]["future"].done())
                if control.get("booking_active") or confirm_open:
                    sched["next_launch"] = 0.0; sched["next_tab_launch"] = 0.0
                    await asyncio.sleep(0.08)
                    continue

                if control["paused"]:
                    sched["next_launch"] = 0.0; sched["next_tab_launch"] = 0.0
                    control["last_return_at"] = None
                    if not sched["announced"] and control["checking"] == 0:
                        print(f">> status: paused (target {active_target(control)})")
                        sched["announced"] = True
                    await asyncio.sleep(0.3)
                    continue
                sched["announced"] = False

                if control["peak"]:
                    maybe_autoscale_tabs(control, time.monotonic())
                    now_dt = datetime.now()
                    wake_dt, rel_lbl = peak_wait_target(control, now_dt)
                    if wake_dt is not None:
                        sched["window_open"] = False
                        sched["next_launch"] = 0.0; sched["next_tab_launch"] = 0.0
                        control["last_return_at"] = None
                        now_m = time.monotonic()
                        # Only announce wait AFTER all in-flight checks & cancel/shift tasks finish,
                        # so the wait status is GUARANTEED to be the very last line on screen!
                        if control["checking"] == 0 and not any(busy.values()) and not control.get("resolving_room"):
                            left_s = max(0.0, (wake_dt - now_dt).total_seconds())
                            if sched["wait_announced_for"] != rel_lbl:
                                sched["wait_announced_for"] = rel_lbl
                                sched["last_wait_print"] = now_m
                                print(f"{time.strftime('%H:%M:%S')}  >> peak wait -> {rel_lbl} (剩 {_fmt_countdown(left_s)} · ?状态 / r立刻)")
                            elif left_s >= 15.0 and (now_m - sched["last_wait_print"]) >= 60.0:
                                sched["last_wait_print"] = now_m
                                print(f"{time.strftime('%H:%M:%S')}  >> peak wait -> {rel_lbl} (剩 {_fmt_countdown(left_s)})")
                        await asyncio.sleep(0.35)
                        continue
                    control["next_window"] = None
                    sched["wait_announced_for"] = None
                    ext_now = is_peak_extended(control, now_dt)
                    want_win_state = "extend" if ext_now else "open"
                    if sched["window_open"] != want_win_state:
                        sched["window_open"] = want_win_state
                        sched["next_launch"] = 0.0; sched["next_tab_launch"] = 0.0
                        control["last_return_at"] = None
                        if ext_now:
                            print(f"{time.strftime('%H:%M:%S')}  >> peak extend (rem={control.get('last_remaining')} >= pt={active_target(control)} · 继续监控)")
                        else:
                            print(f"{time.strftime('%H:%M:%S')}  >> peak window: open")

                wanted, note = decide_speed(control)
                mode = control["mode"]
                if mode is None or wanted != mode:
                    slower = mode is not None and SPEED_RANK[wanted] < SPEED_RANK[mode]
                    fast_relieve = bool(control["peak"] and is_peak_extended(control))
                    if (mode is None or not slower or control["speed"] != "auto" or fast_relieve
                            or time.monotonic() - control["mode_since"] >= MODE_MIN_SECONDS):
                        mode = wanted
                if mode != control["mode"]:
                    control["mode"] = mode
                    control["mode_since"] = time.monotonic()
                    sched["next_launch"] = 0.0; sched["next_tab_launch"] = 0.0
                    sched["gap"] = None
                    sched["inflight_logged"] = None
                    control["last_return_at"] = None
                    print(f">> speed: {SPEED_TEXT[mode]}")

                if mode != "boost" and control["checking"] > 0:
                    await asyncio.sleep(0.2)
                    continue
                if (mode == "slow" and control["last_start"] is not None
                        and time.monotonic() - control["last_start"] < SLOW_INTERVAL):
                    await asyncio.sleep(0.5)
                    continue

                check_api_auto_recover(control)
                snapshot_chosen = list(chosen)
                ensure_api_slot_matches_earliest(control, snapshot_chosen)
                maybe_autoscale_tabs(control, time.monotonic())
                if not snapshot_chosen:
                    await asyncio.sleep(0.2)
                    continue

                if control.get("reset_sched_idx"):
                    control["reset_sched_idx"] = False
                    sched["i"] = 0

                if mode == "boost":
                    armed_no = control.get("armed_tab")
                    primary_set = primary_slot_tabs(control, snapshot_chosen)
                    usable = [n for n, _ in snapshot_chosen if n in primary_set]
                    if not usable:
                        usable = [n for n, _ in snapshot_chosen if n not in control["dead"] and n not in control["locked"]
                                  and n not in control["manual"]]
                    poll_tabs = [n for n in usable if n != armed_no]
                    if not usable:
                        await asyncio.sleep(0.15)
                        continue
                    now_m = time.monotonic()
                    ae_b = control.get("api_engine") or {}
                    api_active = is_api_allowed(control) and ae_b.get("status") == "active"
                    pools = max(1, int(control.get("pools", 1) or 1))

                    # API-FIRST architecture:
                    # - When API is healthy: PURE API Boost (~6/s, 14 in-flight, ~2.1-2.3s fresh RTT, zero tab contention).
                    # - When API stalls (>4.5s silent) or fails/cooldown/off: Browser Tabs immediately step in ("顶上")!
                    api_last_ok = max(ae_b.get("last_ok_at") or 0.0, ae_b.get("active_since") or 0.0, control.get("mode_since") or 0.0) or now_m
                    api_silence = (now_m - api_last_ok) if (api_active and control["api_checking"] >= 2) else 0.0
                    api_stalled = api_active and (api_silence >= API_STALL_SECONDS or ae_b.get("fail_streak", 0) >= 1)

                    if api_active and api_silence >= API_STALL_RESET_SECONDS:
                        schedule_api_recovery(control, f"API连续{int(api_silence)}s无响应，自动重连", immediate=False)
                        api_active = False
                        api_stalled = False
                    elif api_stalled and not ae_b.get("stall_announced"):
                        ae_b["stall_announced"] = True
                        print(">> api stall · tab on")

                    # One-time passive warmup of 1 backup decrypt host so Tab 1 reload never drops API
                    need_one_backup_host = (
                        api_active
                        and not api_stalled
                        and bool(ae_b.get("enc_field"))
                        and len(ae_b.get("decrypt_pages") or []) < 2
                        and not ae_b.get("backup_dec_busy")
                        and control["tab_checking"] == 0
                        and len(poll_tabs) >= 1
                    )

                    # Zero-lag booking synergy: when NO tab is hot-armed (e.g. rem==0 / peak window),
                    # API alone would incur +3.3s re-query lag on hit! So either switch to browser tabs
                    # (if >=6 tabs) OR run API + live browser tabs together so a live tab clicks in 0ms!
                    no_arm_boost = (
                        api_active
                        and armed_no is None
                        and (control.get("peak") or control.get("last_remaining") == 0 or active_target(control) <= 3)
                        and len(poll_tabs) >= 1
                    )
                    if api_active and no_arm_boost and len(poll_tabs) >= 6:
                        # Plenty of browser tabs -> pure browser boost with <1ms XHR sniffer + 0ms instant book!
                        api_limit = 0
                        api_gap = 999.0
                        tab_limit = effective_inflight(control, len(poll_tabs))
                        tab_gap = boost_gap(control, len(poll_tabs), tab_limit)
                        target_rate = 1.0 / tab_gap
                        lim_sig = ("tab-0ms", tab_limit, pools)
                    elif api_active:
                        api_limit = effective_inflight(control, len(usable))
                        api_gap = boost_gap(control, len(usable), api_limit)
                        if api_stalled or no_arm_boost:
                            tab_limit = max(1, min(len(poll_tabs), 15 * pools)) if poll_tabs else 0
                            tab_gap = boost_gap(control, max(1, len(poll_tabs)), max(1, tab_limit)) if tab_limit > 0 else 999.0
                        else:
                            tab_limit = 0
                            tab_gap = 999.0
                        target_rate = 1.0 / api_gap
                        lim_sig = ("api", api_limit, api_stalled, no_arm_boost)
                    else:
                        api_limit = 0
                        api_gap = 999.0
                        tab_limit = effective_inflight(control, len(usable))
                        tab_gap = boost_gap(control, len(usable), tab_limit)
                        target_rate = 1.0 / tab_gap
                        lim_sig = ("tab", tab_limit, pools)

                    if now_m - sched["last_diag_summary"] >= 15.0:
                        sched["last_diag_summary"] = now_m
                        diag = control.get("diag")
                        if diag:
                            r5, mg10 = return_metrics(control, now_m)
                            diag.log_event("RATE_SUMMARY", {
                                "api_active": api_active, "api_stalled": api_stalled,
                                "pools": pools, "usable_tabs": len(usable),
                                "inflight": control["checking"],
                                "api_inflight": control["api_checking"],
                                "tab_inflight": control["tab_checking"],
                                "api_limit": api_limit, "tab_limit": tab_limit,
                                "target_rate": round(target_rate, 2),
                                "rate_5s": round(r5, 2), "max_gap_10s": round(mg10, 2),
                                "rtt_p75": round(query_rtt_p75(control), 2), "protocol": ("direct-http" if api_active else (diag.browser_protocol or diag.protocol)),
                            })

                    gap_sig = round(target_rate, 1)
                    if (sched["gap"] is None or sched["inflight_logged"] != lim_sig
                            or abs(gap_sig - sched["gap"]) >= 0.8):
                        sched["gap"] = gap_sig
                        sched["inflight_logged"] = lim_sig
                        if api_limit > 0 and tab_limit == 0:
                            print(f">> boost · api {target_rate:.1f}/s (inf {api_limit})")
                        elif api_limit > 0 and tab_limit > 0:
                            print(f">> boost · api+tab (inf {api_limit}+{tab_limit})")
                        else:
                            print(f">> boost · tab {target_rate:.1f}/s (inf {tab_limit})")

                    launched_any = False

                    # Channel 1: Direct API (Primary)
                    if api_active and api_limit > 0 and control["api_checking"] < api_limit and now_m >= sched["next_launch"]:
                        control["api_checking"] += 1
                        control["checking"] += 1
                        control["last_start"] = now_m
                        spawn(run_api())
                        launched_any = True
                        if sched["next_launch"] == 0.0 or (now_m - sched["next_launch"]) > api_gap * 1.5:
                            sched["next_launch"] = now_m + api_gap
                        else:
                            sched["next_launch"] = sched["next_launch"] + api_gap

                    # Passive one-shot backup decrypt host warmup (only once, keeps 2 decrypt hosts alive)
                    if need_one_backup_host:
                        dpages = ae_b.get("decrypt_pages") or []
                        for n, pg in snapshot_chosen:
                            if n in poll_tabs and not busy.get(n) and pg not in dpages:
                                busy[n] = True
                                control["tab_checking"] += 1
                                control["checking"] += 1
                                spawn(run(n, pg))
                                launched_any = True
                                break

                    # Channel 2: Browser Tabs (ONLY active when API is off/recovering/stalled!)
                    tab_pool = poll_tabs if api_active else usable
                    if tab_limit > 0 and tab_pool:
                        last_ret = control.get("last_return_at")
                        tab_at_cap = control["tab_checking"] >= tab_limit
                        tab_due = now_m >= sched["next_tab_launch"]
                        idle_tab_exists = any(not busy.get(n) for n in tab_pool)
                        is_probe = (
                            not api_active
                            and not tab_at_cap
                            and idle_tab_exists
                            and last_ret is not None
                            and (now_m - last_ret) >= GAP_FILL_SILENCE
                            and (now_m - sched["last_probe"]) >= GAP_FILL_COOLDOWN
                        )
                        if (not tab_at_cap and tab_due) or is_probe:
                            started_tab = False
                            for _ in range(len(snapshot_chosen)):
                                n, pg = snapshot_chosen[sched["i"] % len(snapshot_chosen)]
                                sched["i"] += 1
                                if not busy.get(n) and n in tab_pool:
                                    busy[n] = True
                                    control["tab_checking"] += 1
                                    control["checking"] += 1
                                    control["last_start"] = now_m
                                    spawn(run(n, pg))
                                    started_tab = True
                                    launched_any = True
                                    break
                            if started_tab:
                                if is_probe:
                                    sched["last_probe"] = now_m
                                    sched["next_tab_launch"] = now_m + tab_gap
                                else:
                                    if sched["next_tab_launch"] == 0.0 or (now_m - sched["next_tab_launch"]) > tab_gap * 1.5:
                                        sched["next_tab_launch"] = now_m + tab_gap
                                    else:
                                        sched["next_tab_launch"] = sched["next_tab_launch"] + tab_gap

                    if launched_any:
                        await asyncio.sleep(0.005)
                    else:
                        next_due = min(
                            sched["next_launch"] if api_active else 1e18,
                            sched["next_tab_launch"] if tab_limit > 0 else 1e18,
                        )
                        wait_s = min(0.025, max(0.005, next_due - now_m))
                        await asyncio.sleep(wait_s)
                else:
                    api_active = is_api_allowed(control) and (control.get("api_engine") or {}).get("status") == "active"
                    if api_active:
                        control["api_checking"] += 1
                        control["checking"] += 1
                        control["last_start"] = time.monotonic()
                        spawn(run_api())
                        started = True
                    else:
                        started = False
                        primary_set = primary_slot_tabs(control, snapshot_chosen)
                        for _ in range(len(snapshot_chosen)):
                            n, pg = snapshot_chosen[sched["i"] % len(snapshot_chosen)]
                            sched["i"] += 1
                            if not busy.get(n) and n in primary_set:
                                busy[n] = True
                                control["tab_checking"] += 1
                                control["checking"] += 1
                                control["last_start"] = time.monotonic()
                                spawn(run(n, pg))
                                started = True
                                break
                    sched["gap"] = None
                    sched["next_launch"] = 0.0; sched["next_tab_launch"] = 0.0
                    await asyncio.sleep(0.2 if started else 0.15)

        while not stop.is_set():
            st = asyncio.create_task(scheduler())
            lifecycle["sched_task"] = st
            try:
                await st
            except asyncio.CancelledError:
                if stop.is_set():
                    break
            except Exception as e:
                if stop.is_set() or control.get("browser_closed"):
                    break
                control["paused"] = True
                control["hold"] = True
                sched["announced"] = True
                print(f"\n!!! Unexpected problem: {e!r}")
                print(traceback.format_exc()[-700:])
                print("    HOLD. The tool keeps running - type r to try again, or q to quit.\n")
                notify("⚠️ 程序出错 Tool error", f"{str(e)[:90]} - on hold, please look at the Mac.", "timeSensitive")
                await asyncio.sleep(1.0)
            finally:
                if lifecycle.get("sched_task") is st:
                    lifecycle["sched_task"] = None


if __name__ == "__main__":
    while True:
        try:
            asyncio.run(main())
            break
        except (KeyboardInterrupt, _ShutdownRequested):
            print("\n已安全退出。")
            break
        except EOFError:
            break
        except Exception:
            _cancel_exit_watchdog()
            traceback.print_exc()
            print("\n!!! The tool hit a problem it could not handle by itself.")
            _flush_stdin_buffer()
            try:
                if input("Press Enter to start it again, or type q + Enter to quit: ").strip().lower() == "q":
                    break
            except (EOFError, KeyboardInterrupt):
                break
    _cancel_exit_watchdog()
    _terminate_child_procs()
    try:
        sys.stdout.flush()
        sys.stderr.flush()
    except Exception:
        pass
    os._exit(0)
