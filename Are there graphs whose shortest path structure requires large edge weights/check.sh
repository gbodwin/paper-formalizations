#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version | grep '4.34.0'
python3 register.py "${1:-2308.13054v4.pdf}"
python3 map.py
for mod in Paths Weights DAG Chain Cycles Unique Directed Undirected Grid Boundary Growth Asymptotic Padding AllSizes Ties Printed Perturb; do
  echo "Checking $mod"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true Audit.lean
leanchecker -v Paths Weights DAG Chain Cycles Unique Directed Undirected Grid Boundary Growth Asymptotic Padding AllSizes Ties Printed Perturb
python3 examples.py
python3 review_tests.py
echo "PASS"
