"""Check the paper from a clean output directory with pinned dependencies installed."""
from pathlib import Path
import graphlib
import json
import os
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault('LEAN_NUM_THREADS', '2')
sources = sorted([*Path('.').glob('*.lean'), *Path('Notes').glob('*.lean')])
files = {'.'.join(p.with_suffix('').parts): p for p in sources if p.name != 'ReviewAudit.lean'}
checks = sorted(Path('checks').glob('*/*.lean'))
if len(files) != 62 or len(checks) != 16:
    sys.exit('Unexpected paper inventory')
imports = {m: set(re.findall(r'^import ([.\w]+)', p.read_text(), re.M)) & files.keys()
           for m, p in files.items()}
order = list(graphlib.TopologicalSorter(imports).static_order())
if sys.argv[1:] == ['--inventory']:
    print('61 archived modules, 16 drivers and one import-only root')
    sys.exit(0)
if sys.argv[1:]:
    sys.exit('Usage: python3 verify.py [--inventory]')
if '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b' not in subprocess.check_output(['lean', '--version'], text=True):
    sys.exit('Unexpected Lean version')
dep_path = []
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
for pkg in packages:
    repo = root / '.lake/packages' / pkg['name']
    rev = subprocess.check_output(['git', '-C', repo, 'rev-parse', 'HEAD'], text=True).strip()
    if rev != pkg['rev']:
        sys.exit('Unexpected revision for ' + pkg['name'])
    dep_path.append(str(repo / '.lake/build/lib/lean'))
lean = ['lean', '-DautoImplicit=false', '-DwarningAsError=true']
with tempfile.TemporaryDirectory() as tmp:
    os.environ['LEAN_PATH'] = os.pathsep.join([tmp, *reversed(dep_path)])
    for m in order:
        f = files[m]
        dest = Path(tmp) / f.with_suffix('.olean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        print('Building', m, flush=True)
        subprocess.run([*lean, '-o', dest, f], check=True)
    subprocess.run([*lean, 'ReviewAudit.lean'], check=True)
    for f in checks:
        result = subprocess.check_output([*lean, f.name], cwd=f.parent)
        if f.name == 'Statements.lean' and result != Path('evidence/statements.txt').read_bytes():
            sys.exit('Statement dump mismatch at ' + str(f))
    targets = sorted(set(files) - {'ReviewRoot'})
    log = subprocess.check_output(['leanchecker', '-v', *(m for m in targets if not m.startswith('Notes.'))], text=True)
    if sorted(re.findall(r'^replaying (\S+)$', log, re.M)) != targets:
        sys.exit('Replay inventory mismatch')
    print('All 61 modules replayed')
