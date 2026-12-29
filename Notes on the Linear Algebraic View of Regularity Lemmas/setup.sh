#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# The manifest is authoritative. Shallow clones keep this setup independent.
python3 - <<'PY'
from pathlib import Path
import json, subprocess
pkgs=Path('.lake/packages')
pkgs.mkdir(exist_ok=True, parents=True)
for dep in json.loads(Path('lake-manifest.json').read_text())['packages']:
    dest=pkgs/dep['name']
    def git(*args):
        subprocess.run(['git','-C',str(dest),*args], check=True)
    if not dest.exists():
        subprocess.run(['git','init','-q',str(dest)],check=True)
        git('remote','add','origin',dep['url'])
        git('fetch','--depth=1','origin',dep['rev'])
        git('checkout','-q','FETCH_HEAD')
    if subprocess.check_output(['git','-C',str(dest),'rev-parse','HEAD'],text=True).strip()!=dep['rev']:
        raise SystemExit(f"Wrong revision in {dest}. Use a clean unpacked directory.")
PY
lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Analysis.Matrix.Normed \
  Mathlib.LinearAlgebra.Matrix.Rank Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Combinatorics.SimpleGraph.AdjMatrix Mathlib.Analysis.InnerProductSpace.SingularValues \
  Mathlib.MeasureTheory.Function.L2Space Mathlib.MeasureTheory.Constructions.UnitInterval \
  Mathlib.MeasureTheory.Integral.Prod Mathlib.Tactic
