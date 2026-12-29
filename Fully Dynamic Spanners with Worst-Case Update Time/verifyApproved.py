#!/usr/bin/env python3
"""Run via lake env python3 from the unpacked directory with dependencies cached."""
from pathlib import Path
import os,tempfile,time,resource,subprocess,re
D=Path(__file__).resolve().parent
repo=D.parent
out=Path(tempfile.mkdtemp(prefix='approved-proof-',dir=os.environ.get('DS_WORK',repo)))
env=os.environ.copy()
env['LEAN_NUM_THREADS']='2'
env['LEAN_PATH']=os.pathsep.join([str(out)]+[str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep) if p and Path(p).resolve()!=(repo/'.lake/build/lib/lean').resolve()])
def go(*cmd):
    start=time.monotonic()
    print('RUN',*cmd,flush=True)
    result=subprocess.run(cmd,env=env)
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    print(f'exit={result.returncode} wall={time.monotonic()-start:.2f}s cumulative_cpu={u.ru_utime+u.ru_stime:.2f}s peak_rss={u.ru_maxrss}KiB',flush=True)
    result.check_returncode()
def path(m):return Path(*m.split('.'))
def deps(m,mods):
    if m in mods:return
    src=(D/path(m)).with_suffix('.lean')
    if not src.is_file():
        assert m=='Init' or m.startswith(('Mathlib.','Lean.')),m
        return
    for imp in re.findall(r'^import (\S+)',src.read_text(),re.M):deps(imp,mods)
    mods.append(m)
def build(m):
    dest=(out/path(m)).with_suffix('.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    go('lean','-DautoImplicit=false','-DwarningAsError=true','-R',D,(D/path(m)).with_suffix('.lean'),'-o',dest)
if __name__=='__main__':
    for p in D.rglob('*.lean'):
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b|^\s*(opaque|macro|elab)\s',p.read_text(),re.M):
            raise ValueError(p)
    mods=[]
    deps('Approved',mods)
    deps('DynamicSpanners.Snapshots',mods)
    assert len(mods)==120
    deps('DoubleStar',mods)
    assert len(mods)==122
    print('Dependency order',mods,flush=True)
    go('lean','--version')
    for m in mods:build(m)
    build('AuditApproved')
    build('CheckOutgoing')
    go('leanchecker','-v',*['AlignThree', 'AlignTable', 'AlignBill', 'AlignChance', 'AlignScale', 'AlignBalance', 'AlignDirect', 'AlignPairs', 'AlignAppendix', 'AlignBurst', 'Align', 'DegreeRows', 'DegreePay', 'DegreeView', 'DegreeCoverage', 'DegreeBudget', 'DegreeSuccess', 'DegreeEpoch', 'Approved', 'DynamicSpanners.Bernoulli', 'DynamicSpanners.Hitting', 'DynamicSpanners.Snapshots'])
    go('leanchecker','-v','--fresh','Approved')
    go('leanchecker','-v','--fresh','DynamicSpanners.Snapshots')
    go('leanchecker','-v','--fresh','DoubleStar')
    for check in ['align','density','test_outgoing']:
        go('python3','-B',D/'checks'/(check+'.py'))
    print('VERIFIED',flush=True)
