"""Run with lake env python3 Audit/check.py from the supplement directory,
with the approved project's dependency objects on LEAN_PATH."""
import hashlib,os,re,sys,subprocess, json,tempfile
from pathlib import Path as P
def digest(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
p=P('Release/Fraction.lean')
assert digest(p)=='8ec13d4b272468781c92ae4db96376801bb073de64e8fa3f6c4236823af12ff3'
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|trustCompiler|sorryAx|elab|run_cmd|macro|opaque)\b',p.read_text())
version=subprocess.check_output(['lean','--version'],text=True).strip()
assert '4.34.0' in version
with tempfile.TemporaryDirectory() as tmp:
 (P(tmp)/'Release').mkdir()
 env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ['LEAN_PATH'])
 def run(name,*args):
  cmd=['lean','-DautoImplicit=false','-DwarningAsError=true',*args]
  o=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  log=(' '.join(cmd)+'\n'+o.stdout).replace(tmp,'<fresh>')
  if o.returncode:raise RuntimeError(log)
  P('Audit',name+'.log').write_text(log+'PASS Release.Fraction\n')
  return log
 run('strict','-o',tmp+'/Release/Fraction.olean',str(p))
 run('kernel','Audit/Replay.lean')
 a=run('axioms','Audit/Axioms.lean')
 n=int(re.search(r'Axiom audit passed: (\d+) declarations',a)[1])
 assert n==a.count('\nCHECK ') and n>=10 and 'sorryAx' not in a
 print('PASS strict build, replay and recursive audit of',n,'declarations')
manifest=dict(lean=version,candidate_zip_sha256='bc0ac14558d15724ad59c62085184a69245d9c733568d9a96a641ca0cb228761',module='Release.Fraction',recursive_audit=n,allowed=['propext','Classical.choice','Quot.sound'],sha256={str(f):digest(f) for f in [p,*sorted(P('Audit').glob('*.lean')),*sorted(P('Audit').glob('*.log')),P('Audit/check.py')]})
P('Audit/manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
