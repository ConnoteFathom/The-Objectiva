#!/bin/bash
# Double-click this file on a Mac to open The Objectiva. (It also works on Linux: run it from a terminal.)
# A Terminal window opens: leave it open while you use the app, and close it when you are done.
# If this Mac has no Python 3.10 or newer yet, it says how to get it (free, from python.org).

cd "$(dirname "$0")" || exit 1

new_enough() { "$1" -c 'import sys; sys.exit(sys.version_info < (3, 10))' >/dev/null 2>&1; }

PY=""
for c in python3.15 python3.14 python3.13 python3.12 python3.11 python3.10 \
         /Library/Frameworks/Python.framework/Versions/Current/bin/python3 \
         /opt/homebrew/bin/python3 /usr/local/bin/python3 python3; do
    path="$(command -v "$c" 2>/dev/null)" || continue
    # Apple's own /usr/bin/python3 asks to install developer tools when they are missing, so skip it then.
    if [ "$path" = /usr/bin/python3 ] && [ "$(uname)" = Darwin ] && ! xcode-select -p >/dev/null 2>&1; then
        continue
    fi
    if new_enough "$path"; then PY="$path"; break; fi
done

if [ -z "$PY" ]; then
    echo
    echo "  The Objectiva needs Python (free, from python.org), version 3.10 or newer."
    echo "  This computer does not have it yet. It only has to be installed once."
    echo
    echo "  The Python download page opens now in your browser."
    echo "   1. Click the yellow \"Download Python\" button and open the file it downloads."
    echo "   2. Click Continue through the installer, then Install, and enter your Mac password."
    echo "   3. When it says the installation was successful, close it."
    echo "   4. Double-click Start Objectiva again."
    echo
    if [ "$(uname)" = Darwin ]; then open "https://www.python.org/downloads/macos/"; fi
    read -r -p "  Press Return to close this message. " _
    exit 1
fi

echo
echo "  Starting The Objectiva. It opens in your browser in a moment."
echo "  Leave this window open while you use it. To stop, close this window."
echo
exec "$PY" -m objectiva app
