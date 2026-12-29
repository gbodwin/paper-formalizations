#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
P='On the Structure of Unique Shortest Paths in Graphs'
lake build UniqueShortestPaths
lake env lean "$P/Audit.lean"
# leanchecker treats its argument as a module prefix. Limit concurrency so
# the import environments do not all have to fit in memory at the same time.
LEAN_NUM_THREADS=1 lake env leanchecker -v UniqueShortestPaths
