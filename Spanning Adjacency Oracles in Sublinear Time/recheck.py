"""Optional future strict verification in a clean project."""
import os,sys,json,re,csv,subprocess as sp
from pathlib import Path as P
os.chdir(P(__file__).resolve().parent)
sp.run([sys.executable,'-B','verify.py'],check=True)
pkgs=P(os.environ['SHARED_LEAN_PACKAGES']).resolve()
assert '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b' in sp.check_output(['lean','--version'],text=True)
out=P('_recheck').resolve()
paths=[pkgs/p['name']/'.lake/build/lib/lean' for p in json.load(open('lake-manifest.json'))['packages']]
assert all(x.is_dir() for x in paths)
out.mkdir(exist_ok=False)
os.environ.update(LEAN_PATH=os.pathsep.join(map(str,[out,*paths])),LEAN_NUM_THREADS='2',LEAN_IMPORT_WORKERS='1')
mods={x['Module']:P(x['Path']) for x in csv.DictReader(open('modules.csv'))}
built=set()
def run(*a):sp.run(['lean','-j2','-DwarningAsError=true','-DautoImplicit=false',*a],check=True)
def compile_one(n):
 if n in built:return
 src=mods[n]
 for x in re.findall(r'^import ((?:Review87|Review89|Spanning)\.\w+)',src.read_text(),re.M):compile_one(x)
 obj=out/src.with_suffix('.olean')
 obj.parent.mkdir(exist_ok=True,parents=True)
 print(n,flush=True)
 run('-o',obj,src)
 built.add(n)
for prefix,audit in [('Spanning','evidence/CP86/AllAxiomAudit.lean'),('Review87','evidence/CP87/checked/AllAxiomAudit.lean'),('Review89','evidence/CP90/AllAxiomAudit.lean')]:
 names=re.findall(r'^import ('+prefix+r'\.\w+)',P(audit).read_text(),re.M)
 assert set(names)=={n for n in mods if n.startswith(prefix+'.')}
 for n in names:compile_one(n)
 lines=sp.check_output(['leanchecker','-v',prefix],text=True,stderr=sp.STDOUT).splitlines()
 assert sorted(lines)==sorted('replaying '+n for n in names)
 run(audit)
assert built==mods.keys()

