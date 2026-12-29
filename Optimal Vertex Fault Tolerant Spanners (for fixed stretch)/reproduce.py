"""Prepare the exact checked inputs and optionally run the archived checks."""
import argparse,hashlib,json,subprocess,shutil
from pathlib import Path
here=Path(__file__).resolve().parent
def check(ok,label):
    if not ok:raise SystemExit('Failed check: '+str(label))
def read_manifest(path,root):
    for row in path.read_text().splitlines():
        digest,name=row.split('  ',1)
        rel=Path(name)
        check(not rel.is_absolute() and '..' not in rel.parts,rel)
        src=root/rel if name!='./lakefile.toml' else here/'record/lakefile.toml'
        check(not src.is_symlink() and hashlib.sha256(src.read_bytes()).hexdigest()==digest,src)
        yield rel,src
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('destination',type=Path,help='New, empty project path outside this paper folder')
    p.add_argument('--run',action='store_true',help='Also fetch pinned dependencies and replay all proof stages')
    args=p.parse_args()
    out=args.destination.resolve()
    check(not out.exists() and here not in out.parents,out)
    paper=list(read_manifest(here/'SHA256SUMS',here))
    inputs=list(read_manifest(here/'record/INPUTS.sha256',here.parent))
    check(len(inputs)==74,'build inputs')
    stages=[('verification.log',4),('review/review.log',3),('restriction/verification.log',3),
            ('restriction/check.log',2),('oracle/verification.log',3),('oracle/audit.log',2)]
    for name,count in stages:
        rows=[json.loads(x) for x in (here/name).read_text().splitlines() if x.startswith('{')]
        check(len(rows)==count and all(r['exit']==0 for r in rows),name)
    out.mkdir(parents=True)
    for rel,src in inputs:
        (out/rel).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,out/rel)
    shutil.copyfile(here/'record/INPUTS.sha256',out/'INPUTS.sha256')
    for rel,src in paper:
        if rel.parts[0] in ('review','restriction','oracle'):
            (out/rel).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src,out/rel)
    def run(*cmd,cwd=out):subprocess.run(cmd,cwd=cwd,check=True)
    run('sha256sum','--quiet','-c','INPUTS.sha256')
    print('Checked release hashes, 74 original build inputs and 17 recorded exit statuses.',flush=True)
    if not args.run:return
    run('lake','exe','cache','get',*'Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Algebra.Field.ZMod Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Basic.ENNReal.Inv Mathlib.Basic.ENNReal.Real Mathlib.Basic.Real.Basic Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.DeleteEdges Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Combinatorics.SimpleGraph.Paths Mathlib.Combinatorics.SimpleGraph.Walk.Counting Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Finset.Powerset Mathlib.Data.List.Sort Mathlib.Data.Nat.Sqrt Mathlib.NumberTheory.Bertrand Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Push Mathlib.Tactic.Ring'.split())
    run('bash',str(Path(here.name)/'checks/run.sh'))
    for d,commands in [('review',['check-review.sh']),('restriction',['run.sh','check.sh']),('oracle',['run.sh','audit.sh'])]:
        for script in commands:run('bash',script,str(out),str(out/(d+'-obj')),cwd=out/d)
    run('sha256sum','--quiet','-c','INPUTS.sha256')
if __name__=='__main__':main()
