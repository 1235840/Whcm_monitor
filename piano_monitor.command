#!/bin/bash
# 琴房监控 / Piano Room Monitor  -  double-click this file to start.
# It first CHECKS what is already on this Mac and installs ONLY what is missing.
# Automatically detects all piano_monitor*.py versions in this folder and launches the LATEST one.

cd "$(dirname "$0")" || exit 1
ENV_DIR="$HOME/.piano-monitor"
VENV="$ENV_DIR/venv"
export PATH="$HOME/.local/bin:$PATH"
export UV_NO_MODIFY_PATH=1            # never touch the user's shell settings

# places where a real Python / Chrome may already be
SYS_PYTHONS=(/opt/homebrew/bin/python3 /usr/local/bin/python3 /Library/Frameworks/Python.framework/Versions/Current/python3)
CHROME_APPS=("/Applications/Google Chrome.app" "$HOME/Applications/Google Chrome.app")

ok()   { echo "  ✓ $1"; }
miss() { echo "  ✗ $1"; }

wait_close() {
  echo
  read -r -p "按回车键关闭窗口 / Press Enter to close this window... " _
}

fail() {
  echo
  echo "!!! $1"
  echo "    请检查网络后重新双击本文件 / Check your internet, then double-click this file again."
  wait_close
  exit 1
}

# ---------------------------------------------------------------- auto-detect latest piano_monitor*.py
# Supports: piano_monitor_0.8.1.py, piano_monitor_v0.10.0.py, piano_monitor-1.2.0-beta.1.py, piano_monitor.py, etc.
# Uses semantic version comparison (0.10.0 > 0.8.1, 0.8.1 > 0.8.1-rc1 > 0.8.1-beta.2 > 0.8.0) and reads
# internal VERSION = "..." when the filename itself does not contain a semantic version.
TARGET_SCRIPT=""
TARGET_VERSION=""
FOUND_COUNT=0

file_mtime() {
  if [ "$(uname -s)" = "Darwin" ]; then
    stat -f %m "$1" 2>/dev/null || echo 0
  else
    stat -c %Y "$1" 2>/dev/null || echo 0
  fi
}

select_latest_script() {
  local candidates=()
  local f base ver_in_file mtime
  local ver_re='^piano_monitor([_-]?[vV]?[0-9][0-9A-Za-z._-]*)\.py$'
  shopt -s nullglob
  for f in piano_monitor.py piano_monitor*.py; do
    [ -f "$f" ] || continue
    base="$(basename "$f")"
    # Match piano_monitor.py OR piano_monitor[_-]?[vV]?<digit>...py (skip unrelated files like piano_monitor_helper.py)
    if [ "$base" = "piano_monitor.py" ] || [[ "$base" =~ $ver_re ]]; then
      local dup=0 existing
      for existing in "${candidates[@]}"; do
        if [ "$existing" = "$base" ]; then dup=1; break; fi
      done
      [ "$dup" -eq 0 ] && candidates+=("$base")
    fi
  done
  shopt -u nullglob

  FOUND_COUNT="${#candidates[@]}"
  [ "$FOUND_COUNT" -eq 0 ] && return 1

  # Build records: filename<TAB>internal_version<TAB>mtime
  local records=""
  for f in "${candidates[@]}"; do
    # Extract VERSION = "x.y.z" from first 250 lines without invoking Python
    ver_in_file="$(head -n 250 "$f" 2>/dev/null | sed -nE 's/^[[:space:]]*VERSION[[:space:]]*=[[:space:]]*["'\'']([^"'\'']+)["'\''].*$/\1/p' | head -n 1)"
    mtime="$(file_mtime "$f")"
    records="${records}${f}"$'\t'"${ver_in_file}"$'\t'"${mtime}"$'\n'
  done

  local picked
  picked="$(printf '%s' "$records" | awk -F '\t' '
    function parse_ver(v, arr,    core, pre, pre_low, n, i, stage, prenum) {
      gsub(/^[[:space:]]*[vV]/, "", v)
      gsub(/[[:space:]]+$/, "", v)
      core = v
      pre = ""
      if (match(v, /^[0-9]+(\.[0-9]+)*/)) {
        core = substr(v, 1, RLENGTH)
        pre = substr(v, RLENGTH + 1)
      } else {
        core = "0"
        pre = v
      }
      n = split(core, arr, ".")
      arr["len"] = n
      for (i = 1; i <= n; i++) arr[i] = arr[i] + 0

      # Release rank: hotfix/patch (5) > final release (4) > rc (3) > beta/b (2) > alpha/a (1) > dev/other (0)
      gsub(/^[-_.]+/, "", pre)
      pre_low = tolower(pre)
      if (pre_low == "") {
        stage = 4; prenum = 0
      } else if (pre_low ~ /^(post|fix|hotfix|patch)/) {
        stage = 5
        prenum = (match(pre_low, /[0-9]+/) ? substr(pre_low, RSTART, RLENGTH) + 0 : 1)
      } else if (pre_low ~ /^rc/) {
        stage = 3
        prenum = (match(pre_low, /[0-9]+/) ? substr(pre_low, RSTART, RLENGTH) + 0 : 0)
      } else if (pre_low ~ /^(beta|b)/) {
        stage = 2
        prenum = (match(pre_low, /[0-9]+/) ? substr(pre_low, RSTART, RLENGTH) + 0 : 0)
      } else if (pre_low ~ /^(alpha|a)/) {
        stage = 1
        prenum = (match(pre_low, /[0-9]+/) ? substr(pre_low, RSTART, RLENGTH) + 0 : 0)
      } else {
        stage = 0
        prenum = (match(pre_low, /[0-9]+/) ? substr(pre_low, RSTART, RLENGTH) + 0 : 0)
      }
      arr["stage"] = stage
      arr["prenum"] = prenum
    }

    function cmp_ver(v1, v2,    a, b, maxn, i, x, y) {
      parse_ver(v1, a)
      parse_ver(v2, b)
      maxn = (a["len"] > b["len"]) ? a["len"] : b["len"]
      for (i = 1; i <= maxn; i++) {
        x = (i <= a["len"]) ? a[i] : 0
        y = (i <= b["len"]) ? b[i] : 0
        if (x != y) return (x > y) ? 1 : -1
      }
      if (a["stage"] != b["stage"]) return (a["stage"] > b["stage"]) ? 1 : -1
      if (a["prenum"] != b["prenum"]) return (a["prenum"] > b["prenum"]) ? 1 : -1
      return 0
    }

    {
      fname = $1
      f_internal = $2
      mtime = $3 + 0
      if (fname == "") next

      f_ver = ""
      explicit_semver = 0
      tmp = fname
      sub(/^piano_monitor/, "", tmp)
      sub(/\.py$/, "", tmp)
      sub(/^[_-]+/, "", tmp)
      if (tmp != "") {
        # Treat as explicit filename version if it has a dot (0.8.1) or leading v/V (v2),
        # OR if the file has no internal VERSION="..." (so piano_monitor_14.py download copies
        # with internal VERSION="0.8.1" do not falsely sort as v14.0.0!)
        if (tmp ~ /^[vV][0-9]/ || tmp ~ /^[0-9]+\.[0-9]/) {
          f_ver = tmp
          sub(/^[vV]/, "", f_ver)
          explicit_semver = 1
        } else if (f_internal == "") {
          f_ver = tmp
        }
      }

      if (f_ver != "") {
        eff_ver = f_ver
      } else if (f_internal != "") {
        eff_ver = f_internal
        sub(/^[vV]/, "", eff_ver)
      } else {
        eff_ver = "0"
      }

      if (!has_best) {
        has_best = 1
        best_file = fname
        best_ver = eff_ver
        best_explicit = explicit_semver
        best_mtime = mtime
      } else {
        c = cmp_ver(eff_ver, best_ver)
        if (c > 0 || (c == 0 && explicit_semver > best_explicit) || (c == 0 && explicit_semver == best_explicit && mtime > best_mtime)) {
          best_file = fname
          best_ver = eff_ver
          best_explicit = explicit_semver
          best_mtime = mtime
        }
      }
    }
    END {
      if (has_best) {
        print best_file "\t" best_ver
      }
    }
  ')"

  [ -n "$picked" ] || return 1
  TARGET_SCRIPT="${picked%%$'\t'*}"
  TARGET_VERSION="${picked#*$'\t'}"
  [ "$TARGET_VERSION" = "0" ] && TARGET_VERSION=""
  return 0
}

select_latest_script

VERSION_BADGE=""
if [ -n "$TARGET_VERSION" ]; then
  VERSION_BADGE=" v${TARGET_VERSION}"
fi

clear 2>/dev/null || true
if [ -t 1 ] && [ -n "$TARGET_VERSION" ]; then
  printf '\033]0;琴房监控 v%s\007' "$TARGET_VERSION"
fi
echo "=============================================="
echo "   琴房监控  Piano Room Monitor${VERSION_BADGE}"
echo "=============================================="

if [ -z "$TARGET_SCRIPT" ]; then
  fail "当前目录未找到琴房监控脚本 (piano_monitor*.py) / No piano_monitor*.py found in this folder."
fi

# a working Python 3.9 or newer?
py_ok() {
  [ -n "$1" ] && [ -x "$1" ] && "$1" -c 'import sys; sys.exit(0 if sys.version_info >= (3, 9) else 1)' >/dev/null 2>&1
}

# Apple's /usr/bin/python3 only works after the Command Line Tools are installed;
# without them it would pop up an installer window, so it is only used when they exist.
if xcode-select -p >/dev/null 2>&1; then SYS_PYTHONS+=(/usr/bin/python3); fi

ensure_uv() {
  if command -v uv >/dev/null 2>&1; then ok "uv 已有 / uv already installed"; return 0; fi
  miss "uv 没有，正在安装 / uv missing, installing ..."
  curl -LsSf https://astral.sh/uv/install.sh | sh || return 1
  export PATH="$HOME/.local/bin:$PATH"
  command -v uv >/dev/null 2>&1
}

echo
echo "正在检查电脑上已有的软件 / Checking what is already installed ..."
if [ "$FOUND_COUNT" -gt 1 ]; then
  ok "检测到 ${FOUND_COUNT} 个版本，已选择最新：${TARGET_SCRIPT}${VERSION_BADGE:+ (${VERSION_BADGE# })}"
else
  ok "启动脚本：${TARGET_SCRIPT}${VERSION_BADGE:+ (${VERSION_BADGE# })}"
fi

# ---------------------------------------------------------------- Python + Playwright
RUN_PY=""

# 1) a Python that already has Playwright -> use it, install nothing
for c in "$VENV/bin/python" "${SYS_PYTHONS[@]}"; do
  if py_ok "$c" && "$c" -c "import playwright" >/dev/null 2>&1; then RUN_PY="$c"; break; fi
done

if [ -n "$RUN_PY" ]; then
  ok "Python + Playwright 已有 / already installed ($RUN_PY)"
else
  # 2) own environment from an earlier run?
  if py_ok "$VENV/bin/python"; then
    ok "Python 已有 / Python already installed (own copy)"
    RUN_PY="$VENV/bin/python"
  else
    # 3) a Python somewhere on this Mac? -> make a small private environment from it
    BASE_PY=""
    for c in "${SYS_PYTHONS[@]}"; do
      if py_ok "$c"; then BASE_PY="$c"; break; fi
    done
    mkdir -p "$ENV_DIR"
    rm -rf "$VENV"
    if [ -n "$BASE_PY" ] && "$BASE_PY" -m venv "$VENV" >/dev/null 2>&1; then
      ok "Python 已有，无需安装 / Python found, nothing to install ($BASE_PY)"
    else
      # 4) no Python at all -> install a private copy (no password needed)
      miss "没有找到 Python，正在安装 / Python not found, installing ..."
      rm -rf "$VENV"
      ensure_uv || fail "uv 安装失败 / Could not install uv."
      uv venv --seed --python 3.12 "$VENV" || fail "Python 安装失败 / Could not install Python."
    fi
    RUN_PY="$VENV/bin/python"
  fi

  if "$RUN_PY" -c "import playwright" >/dev/null 2>&1; then
    ok "Playwright 已有 / already installed"
  else
    miss "没有 Playwright，正在安装 / Playwright missing, installing ..."
    if ! "$RUN_PY" -m pip install --disable-pip-version-check playwright; then
      echo "官方源失败，改用镜像重试 / Trying a mirror ..."
      "$RUN_PY" -m pip install --disable-pip-version-check -i https://pypi.tuna.tsinghua.edu.cn/simple playwright \
        || fail "Playwright 安装失败 / Could not install Playwright."
    fi
  fi
fi

# ---------------------------------------------------------------- browser
CHROME_FOUND=""
for a in "${CHROME_APPS[@]}"; do
  if [ -d "$a" ]; then CHROME_FOUND="$a"; break; fi
done

if [ -n "$CHROME_FOUND" ]; then
  ok "浏览器：Google Chrome 已有 / Browser: Google Chrome already installed"
else
  HAS_CHROMIUM=$("$RUN_PY" - 2>/dev/null << 'PY'
import os
from playwright.sync_api import sync_playwright
with sync_playwright() as p:
    print("yes" if os.path.exists(p.chromium.executable_path) else "no")
PY
)
  if [ "$HAS_CHROMIUM" = "yes" ]; then
    ok "浏览器：Chromium 已下载 / Browser: Chromium already downloaded"
  else
    miss "没有浏览器，正在下载（约 150 MB）/ No browser, downloading (about 150 MB) ..."
    if ! "$RUN_PY" -m playwright install chromium; then
      echo "官方源失败，改用镜像重试 / Trying a mirror ..."
      PLAYWRIGHT_DOWNLOAD_HOST=https://cdn.npmmirror.com/binaries/playwright \
        "$RUN_PY" -m playwright install chromium \
        || fail "浏览器下载失败 / Could not download the browser."
    fi
  fi
fi

echo
echo "全部就绪，正在启动${VERSION_BADGE} (${TARGET_SCRIPT}) / All set, starting ..."
echo
"$RUN_PY" "$TARGET_SCRIPT"
echo
echo "程序已结束 / The program has finished."
wait_close
