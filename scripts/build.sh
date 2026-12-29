#!/usr/bin/env bash
# Runs `lake build` and keeps the disk from filling up:   bash scripts/build.sh [ARGUMENTS OF lake build]
# For each module Lake writes a file *.setup.json of several MB (the paths of all modules below it) and leaves it there; for the 64,000 modules of this
# build that would be more than 500 GB. Lake does not need such a file once its module is compiled, so this script deletes them while the build runs.
# The exit code is that of `lake build`. With little memory compile fewer files at once: LEAN_NUM_THREADS=3 bash scripts/build.sh
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 1

clean() { # clean [TEST]: deletes the setup files, only those which pass the test of `find`
  [ ! -d .lake ] || find .lake -path '*/build/ir/*' -name '*.setup.json' "$@" -type f -delete 2>/dev/null
}

# every minute those older than 3 minutes; it ends with this script, whatever happens to it
( while sleep 60 && kill -0 "$$" 2>/dev/null; do clean -mmin +3; done ) </dev/null >/dev/null 2>&1 &
cleaner=$!
trap 'kill "$cleaner" 2>/dev/null; clean' EXIT
# Ctrl-C reaches Lake by itself. In any case this script waits until Lake has ended, since the files must be deleted as long as Lake writes them.
trap : INT TERM HUP

lake build "$@"
exit $?
