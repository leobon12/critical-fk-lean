#!/usr/bin/env bash
# One part of the hosted build: runs `lake build` for at most MINUTES minutes; what is compiled already stays.
#   scripts/ci/build.sh MINUTES LOG
# Result, in the file $GITHUB_OUTPUT (or on the screen):
#   done=true    everything is built          done=false   the time ran out, the next part goes on
# Exit 1 if a file does not compile.
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
[ $# = 2 ] || { echo "usage: scripts/ci/build.sh MINUTES LOG" >&2; exit 2; }
end=$((SECONDS + $1 * 60)); log=$2; out=${GITHUB_OUTPUT:-/dev/stdout}
: > "$log"

finish() { # what happened, on the screen
  grep -E '^(error|✖)|Build completed|^Some required' "$log" | cut -c1-400 | head -n 100
  tail -n 15 "$log" | cut -c1-300
  echo 'Every five minutes: files built, free memory and swap (MB), GB read from the disk, waiting for the disk (% of ten seconds)'
  cat "$log.machine"
  echo "$1: $(grep -c ' Built ' "$log") modules built in $((SECONDS / 60)) minutes"
}

# lake writes a large *.setup.json for each module and does not need it when the module is compiled
( while sleep 60; do find .lake -path '*/build/ir/*' -name '*.setup.json' -mmin +3 -delete 2>/dev/null; done ) &
cleaner=$!

machine() { # one line on the machine
  echo "$((SECONDS / 60)) min: $(grep -c ' Built ' "$log") files, $(awk '/^MemAvailable:|^SwapFree:/ {printf "%d ", $2 / 1024}' /proc/meminfo)MB," \
    "$(awk '$3 ~ /^(sd[a-z]|nvme[0-9]+n[0-9]+)$/ {s += $6} END {printf "%d", s / 2097152}' /proc/diskstats) GB," \
    "$(sed -n 's/^full avg10=\([0-9.]*\).*/\1/p' /proc/pressure/io 2>/dev/null) %"
}
: > "$log.machine"
( while machine >> "$log.machine"; do sleep 300; done ) &
watcher=$!
trap 'kill "$cleaner" "$watcher" 2>/dev/null' EXIT

scripts/ci/limited.sh timeout -k 2m "$((end - SECONDS))" lake build >> "$log" 2>&1
rc=$?
if [ "$rc" = 0 ]; then
  echo done=true >> "$out"
  finish 'Everything is built'
elif [ "$SECONDS" -ge "$end" ]; then
  echo done=false >> "$out"
  finish 'Out of time, the next part goes on'
else
  finish 'Failed'
  exit 1
fi
