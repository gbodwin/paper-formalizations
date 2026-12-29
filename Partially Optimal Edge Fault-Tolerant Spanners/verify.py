"""Run with lake env python3 'Partially Optimal Edge Fault-Tolerant Spanners/verify.py' from the repo."""
from pathlib import Path
import os, subprocess, hashlib, json, graphlib, tempfile, re, datetime
root = Path(__file__).resolve().parent
repo = root.parent
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
build = Path(tempfile.mkdtemp(prefix='partial-eft-',dir=repo/'.lake'))
(build/'PartialEFT').mkdir()
paths = [Path(x).resolve() for x in os.environ['LEAN_PATH'].split(':') if x]
paths = [x for x in paths if x != repo/'.lake/build/lib/lean']
os.environ['LEAN_PATH']=':'.join(map(str,[build]+paths))
if not __debug__:
    raise RuntimeError('Checks require Python assertions enabled')
print(datetime.datetime.now(datetime.timezone.utc), flush=True)
def run(*cmd):
    print('>',*cmd,flush=True)
    subprocess.run(cmd,cwd=root,check=True)
run('lean','--version')
sources = list(sorted((root/'PartialEFT').glob('*.lean')))+[root/'PartialEFT.lean']
mods={str(s.relative_to(root).with_suffix('')).replace('/','.'):s for s in sources}
deps={}
for m,s in mods.items():
    t=s.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|run_cmd|set_option)\b',t),m
    deps[m]=set(re.findall(r'^import (PartialEFT[.][\w.]+)$',t,re.M))
assert deps['PartialEFT']==set(mods)-{'PartialEFT'}
files=sources+[root/'MeterSmoke.lean',root/'metercheck.py',root/'Audit.lean',root/'Smoke.lean',root/'crosscheck.py',root/'verify.py',repo/'lakefile.toml',repo/'lean-toolchain',repo/'lake-manifest.json']
before = {s:sha(s) for s in files}
for m in graphlib.TopologicalSorter(deps).static_order():
    s=mods[m].relative_to(root)
    run('lean','-DautoImplicit=false','-DwarningAsError=true','-o',str(build/s.with_suffix('.olean')),str(s))
run('lean','-DautoImplicit=false','-DwarningAsError=true','Audit.lean')
run('leanchecker','--fresh','-v','PartialEFT')
with (build/'smoke.txt').open('w') as out:
    subprocess.run(['lean','-DautoImplicit=false','-DwarningAsError=true','Smoke.lean'],cwd=root,stdout=out,check=True)
run('python3','crosscheck.py',str(build/'smoke.txt'))
with (build/'meter.txt').open('w') as out:
    subprocess.run(['lean','-DautoImplicit=false','-DwarningAsError=true','MeterSmoke.lean'],cwd=root,stdout=out,check=True)
run('python3','metercheck.py',str(build/'meter.txt'))
assert before == {s:sha(s) for s in files}
print(json.dumps({str(s.relative_to(repo)):sha(s) for s in files},indent=2))
print(datetime.datetime.now(datetime.timezone.utc),'PASS')
