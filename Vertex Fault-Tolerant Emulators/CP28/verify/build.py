from pathlib import Path
import os,subprocess,re,sys,time,hashlib,concurrent.futures
from graphlib import TopologicalSorter
out=Path(os.environ['OUT'])
sources=sorted(Path('VFTEmulators').glob('*.lean'))+[Path('VFTEmulators.lean')]
graph={p.stem:[x.split('.')[-1] for x in re.findall('^import (VFTEmulators(?:[.]\\w+)?)\\s*$',p.read_text(),re.M)] for p in sources}
ps={p.stem:p for p in sources}
assert len(ps)==len(sources)
def compile_module(m):
 p=ps[m]
 obj=out/p.with_suffix('.olean')
 assert not obj.exists()
 obj.parent.mkdir(exist_ok=True,parents=True)
 t=time.time()
 pr=subprocess.run(['lean','-DwarningAsError=true','-DautoImplicit=false','-R','.','-o',str(obj),str(p)],capture_output=True,text=True)
 if pr.returncode:
  print(p,pr.stdout,pr.stderr,flush=True)
  raise RuntimeError(p)
 print('strict',p,hashlib.sha256(p.read_bytes()).hexdigest(),hashlib.sha256(obj.read_bytes()).hexdigest(),round(time.time()-t,2),flush=True)
print('modules',len(ps),flush=True)
ts=TopologicalSorter(graph);ts.prepare()
with concurrent.futures.ThreadPoolExecutor(2) as pool:
 pending={}
 while ts.is_active():
  for m in ts.get_ready():pending[pool.submit(compile_module,m)]=m
  for f in concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED).done:
   f.result();ts.done(pending.pop(f))
