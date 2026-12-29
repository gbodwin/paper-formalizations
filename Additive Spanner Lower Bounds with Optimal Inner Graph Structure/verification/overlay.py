import re,pathlib,subprocess,sys
P=pathlib.Path
root=P(sys.argv[1]).resolve()/'mathlib'
cache=root/'.lake/build/lib/lean'
out=P(sys.argv[2]).resolve()
out.mkdir()
missing={}
def visit(m):
 p=P(m.replace('.','/'))
 if not m.startswith('Mathlib.') or (cache/p.with_suffix('.olean')).exists() or m in missing:return
 for a in re.findall(r"^(?:public |meta )*import (Mathlib\.[\w.]+)",(root/p.with_suffix('.lean')).read_text(),re.M):visit(a)
 missing[m]=p
for source in sorted(P('OptimalInner').glob('*.lean')):
 for m in re.findall(r'^import (Mathlib\.[\w.]+)',source.read_text(),re.M):visit(m)
dirs={d for p in missing.values() for d in p.parents if str(d)!='.'}
for d in dirs:
 (out/d).mkdir(exist_ok=True,parents=True)
 if (cache/d).exists():
  for f in (cache/d).iterdir():
   if d/f.name not in dirs: (out/d/f.name).symlink_to(f)
for m,p in missing.items():
 print(m,flush=True)
 subprocess.run(['lean','-j1','-o',str(out/p.with_suffix('.olean')),str(p.with_suffix('.lean'))],cwd=root,check=True)
