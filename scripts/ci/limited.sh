#!/usr/bin/env bash
# Runs a command and keeps 3 GB of the memory away from it.
#   scripts/ci/limited.sh COMMAND ARGUMENT...
# When the memory is full, the system then drops compiled files which the build has read, and not the programs of the machine.
# Elsewhere than on a machine which GitHub itself provides, the command runs as it is.
set -euo pipefail
[ $# -gt 0 ] || { echo "usage: scripts/ci/limited.sh COMMAND ARGUMENT..." >&2; exit 2; }
if [ "${GITHUB_ACTIONS:-}" = true ] && [ "${RUNNER_ENVIRONMENT:-}" = github-hosted ]; then
  limit=$(awk '/^MemTotal:/ {print int($2 / 1024) - 3072}' /proc/meminfo)
  echo "Memory for the build: $limit MB"
  exec sudo systemd-run --scope --quiet --uid="$(id -u)" --gid="$(id -g)" -p MemoryMax="${limit}M" \
    -- env "PATH=$PATH" "HOME=$HOME" ${LEAN_NUM_THREADS:+"LEAN_NUM_THREADS=$LEAN_NUM_THREADS"} "$@"
fi
exec "$@"
