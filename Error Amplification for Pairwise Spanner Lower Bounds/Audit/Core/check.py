"""Fresh paper-only build. Run using lake env python3 Audit/check.py."""
import os,re,subprocess,json,hashlib,tempfile
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path as P
root=P(__file__).resolve().parents[1]
os.chdir(root)
d=P('Audit')
def sha(p): return hashlib.sha256(P(p).read_bytes()).hexdigest()
lean=subprocess.check_output(['lean','--version'],text=True).strip()
assert '4.34.0' in lean
src={str(p.with_suffix('')).replace('/','.'):p for p in sorted(P('.').glob('**/*.lean')) if not any(s.startswith('.') for s in p.parts) and p.parts[0]!='Audit'}
digests={str(p):sha(p) for p in src.values()}
imports={m:re.findall(r'^import ([\w.]+)',p.read_text(),re.M) for m,p in src.items()}
for m,p in src.items():
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|trustCompiler|sorryAx|elab|run_cmd|macro|opaque)\b',p.read_text()),p
 assert all(x in src or x.startswith("Mathlib.") for x in imports[m]),(p,imports[m])
deps={m:[x for x in xs if x in src] for m,xs in imports.items()}
order=list(TopologicalSorter(deps).static_order())
assert set(order)==set(src) and len(src)==110
jobs=int(os.environ.get('JOBS','3'))
with tempfile.TemporaryDirectory(prefix='ea-') as tmp:
 env=os.environ.copy()
 env['LEAN_PATH']=os.pathsep.join([tmp]+[x for x in env['LEAN_PATH'].split(os.pathsep) if '/.lake/packages/' in str(P(x).resolve()) or x.endswith('-linux/lib/lean')])
 def run(args):
    s=subprocess.run(['lean','-DautoImplicit=false','-DwarningAsError=true',*args],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
    if s.returncode: raise ValueError((args,s.stdout))
    return ('lean -DautoImplicit=false -DwarningAsError=true '+' '.join(args)+'\n'+s.stdout).replace(tmp,'<fresh>')
 def replay(m):
    p=P(tmp)/(m+'Replay.lean')
    p.write_text('import LeanChecker\n#eval replayFromImports `'+m+'\n')
    return run([str(p)])+'PASS '+m+'\n'
 def build(m):
    p=src[m]
    o=P(tmp)/p.with_suffix('.olean')
    o.parent.mkdir(exist_ok=True,parents=True)
    return run(['-o',str(o),str(p)])+'PASS '+m+'\n'
 ts=TopologicalSorter(deps)
 ts.prepare()
 with ThreadPoolExecutor(max_workers=jobs) as pool, (d/'strict.log').open('w') as log,(d/'kernel.log').open('w') as kl:
    log.write(lean+'\n')
    queue=[];kernel=[];live={}
    while ts.is_active() or kernel or live:
        queue.extend(ts.get_ready())
        while (queue or kernel) and len(live)<jobs:
            fn,m=(build,queue.pop()) if queue else (replay,kernel.pop(0))
            live[pool.submit(fn,m)]=fn,m
        for f in wait(live,return_when=FIRST_COMPLETED)[0]:
            fn,m=live.pop(f)
            result=f.result()
            out=log if fn==build else kl
            out.write(result);out.flush()
            print(fn.__name__,m,flush=True)
            if fn==build:
                ts.done(m)
                kernel.append(m)
 audit=run([str(d/'Audit.lean')])
 (d/'audit.log').write_text(audit)
 n=int(re.search(r'Axiom audit passed: (\d+) declarations',audit)[1])
assert all(sha(p)==h for p,h in digests.items())
(d/'manifest.json').write_text(json.dumps(dict(lean=lean,source_sha256=digests,imports=imports,
    strict_fresh_build_and_replay_from_imports=order,recursive_audit_declarations=n,forbidden_tokens=0,
    evidence={str(d/f):sha(d/f) for f in ['check.py','Audit.lean','strict.log','kernel.log','audit.log']}),indent=2)+'\n')
print('PASS',len(src),'modules, replay and recursive audit',n,'declarations')
