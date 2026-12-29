"""Fail closed on changed source membership, missing modules, and placeholders."""
from pathlib import Path as P
from hashlib import sha256
import os,re,sys,json,subprocess
files=sorted(P("VFTEmulators").glob("*.lean"))+[P("VFTEmulators.lean")]
assert len(files)==401
assert all(not p.is_symlink() for p in files)
for p in files:
 s=p.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|partial|implemented_by|extern|sorryAx)\b',s),p
 assert all(i.split('.')[0] in ('VFTEmulators','Mathlib') for i in re.findall(r'^import (\S+)',s,re.M)),p
print('401 paper modules, placeholder and dependency scan passed')
if '--deps' in sys.argv:
 pkgs=P('.lake/packages')
 for a in json.loads(P('lake-manifest.json').read_text())['packages']:
  d=pkgs/a['name']
  assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=d,text=True).strip()==a['rev']
  assert not subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=d)
  print(a['name'],a['rev'])
if '--objects' in sys.argv:
 out=P(os.environ['OUT'])
 assert len(list(out.rglob('*.olean')))==len(files)
 for p in files:
  o=out/p.with_suffix('.olean')
  assert o.is_file() and o.stat().st_mtime_ns>=p.stat().st_mtime_ns,p
  print('verified',p,sha256(p.read_bytes()).hexdigest(),sha256(o.read_bytes()).hexdigest())
