"""Build a release closure in a new directory, audit it and replay the kernel."""
import hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

home = Path(__file__).resolve().parent
repo = home.parents[2]
stage = sys.argv[1]
top, audit, version = {
    'core': ('ReleaseGreedy', 'ReleaseAudit', '4.34.0'),
    'cover': ('Dispatch', 'DirectedAudit', '4.35.0-rc3'),
}[stage]
rows = json.loads((home / (stage+'.json')).read_text())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
mods = {m:(repo/file,source,obj,kind) for m,file,source,obj,kind in rows}
assert len(rows) == len(mods)
order, seen = [], set()
def visit(m):
    if m in seen:
        return
    seen.add(m)
    path, source, _, _ = mods[m]
    if sha(path) != source:
        raise SystemExit('Source mismatch '+m)
    for dep in re.findall(r'^import ([\w.]+)', path.read_text(), re.M):
        if dep in mods:
            visit(dep)
        elif dep.split('.')[0] not in {'Lean','Std','Init','Mathlib','Batteries','WordRAM','MinCostFlow'}:
            raise SystemExit('Unmapped dependency '+dep)
    order.append(m)
visit(top)
if seen != set(mods):
    raise SystemExit('Disconnected modules '+str(set(mods)-seen))
print('Sources verified', stage, len(seen))
if sys.argv[2] == '--sources':
    sys.exit()
work = Path(sys.argv[2]).resolve()
work.mkdir(parents=True, exist_ok=False)
os.chdir(work)
os.environ['LEAN_NUM_THREADS']='1'
os.environ['LEAN_PATH']=str(work)+os.pathsep+os.environ['LEAN_PATH']
tool = subprocess.check_output(['lean','--version'],text=True)
if 'version '+version+',' not in tool:
    raise SystemExit(tool)
print(tool)
options=['lean','-DautoImplicit=false']
for m in order:
    path, _, obj, kind = mods[m]
    src = Path(m.replace('.','/')+'.lean')
    src.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(path,src)
    target=src.with_suffix('.olean')
    flags=options.copy()
    if kind!='base':
        flags.append('-DwarningAsError=true')
    if kind=='host' or (kind=='base' and stage=='cover'):
        flags.append('-DrelaxedAutoImplicit=false')
    print('Build',kind,m,flush=True)
    subprocess.run([*flags,'-o',target,src],check=True)
    print(sha(target),target, 'same' if sha(target)==obj else 'rebuilt')
shutil.copyfile(home/(audit+'.lean'),audit+'.lean')
with open(audit+'.log','w') as log:
    subprocess.run([*options,'-DwarningAsError=true',audit+'.lean'],stdout=log,check=True)
lines=Path(audit+'.log').read_text().splitlines()
names={l.split()[2] for l in lines if l.startswith('ROOT ')}
for claim in json.loads((home/'claims.json').read_text()):
    for pr in claim['proofs']:
        if pr['stage']==stage and pr['declaration'] not in names:
            raise SystemExit('Unchecked root '+pr['declaration'])
for ln in lines:
    if ln.startswith(('PASS ','AXIOM ')):
        print(ln, flush=True)
subprocess.run(['leanchecker','--fresh','-v',top],check=True)
print('PASS fresh',top)
