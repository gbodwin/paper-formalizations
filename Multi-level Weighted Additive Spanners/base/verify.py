"""Run from the project root after fetching the pinned Lean and mathlib cache."""
import json, pathlib, os, re, resource, subprocess, tempfile, time, sys
from pathlib import Path
base=Path.cwd()
begin=time.monotonic()
env=dict(os.environ,LEAN_NUM_THREADS="1")
def run(*args):
    s=time.monotonic()
    start=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('+',*args,flush=True)
    proc=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(proc.stdout,end='',flush=True)
    proc.check_returncode()
    end=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('  elapsed=%.3f user=%.3f system=%.3f s'%(time.monotonic()-s,end.ru_utime-start.ru_utime,end.ru_stime-start.ru_stime),flush=True)
    return proc.stdout
def build(output):
    run('lean','--version')
    deps=json.loads(Path('lake-manifest.json').read_text())['packages']
    for dep in deps:
        path=Path('.lake/packages')/dep['name']
        if (path/'.git').exists():
            assert subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()==dep['rev']
    print('Pinned mathlib',deps[0]['rev'])
    env.pop('LEAN_PATH',None)
    paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],env=env,text=True).strip().split(':')
    env['LEAN_PATH']=':'.join([str(output)]+[str(Path(p).resolve()) for p in paths if Path(p).resolve()!=base/'.lake/build/lib/lean'])
    modules=['Graph','Cluster','Buying','Subset','Levels','Decay','Approx','Witness',
             'Access','Select','Stitch','Pairwise','Bridge','Sampling',
             'Fractional','Potential','Labels','Thick','Draws','Reliable','Greedy','Patches','Five',
             'Boost','Progress','Retry','Search','LasVegas',
             'RealGraph','Windows','Calendar','RealLabels','RealDraws','RealHubs','RealProgress',
             'RealSearch','RealFive','Guard','Uniform','Separation','RealCap','Original','ShortCut','ShortPay',
             'ShortDraw','LongHit','CubeProgress','CubeTrial','CubeSearch','CubeFive',
             'LightSeed','CountWalk','Interval','Vicinity','RealSubset','Bundle','Density','HubCover',
             'Profile','RealRates','ProfileFive','CutPaths','GroupMoves','Charge','GroupRun','CutFive','Layout','CutRate','Probe','FreeMoves','FreePaths','FreeRun','Completion','ProbeFive','ProbeRate','Mixed']
    files=[Path('MLWAS')/(m+'.lean') for m in modules]+[Path('MLWAS.lean')]
    assert set(files)==set(Path('MLWAS').rglob('*.lean'))|{Path('MLWAS.lean')}
    (output/'MLWAS').mkdir()
    flags=['-DautoImplicit=false','-DwarningAsError=true']
    for f in files:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b',f.read_text()), f
        out=output/f.with_suffix('.olean')
        run('lean',*flags,'-o',str(out.relative_to(base)),str(f))
    run('lean',*flags,'audit/Axioms.lean')
    run('lean',*flags,'-DmaxHeartbeats=0','audit/Fresh.lean')
    for m in modules:
        name='MLWAS.'+m
        assert run('leanchecker','-v',name).splitlines()==['replaying '+name]
    result=run('leanchecker','-v','MLWAS')
    assert sorted(result.splitlines())==sorted('replaying '+str(f.with_suffix('')).replace('/','.') for f in files)
    if '--also-fresh-imports' in sys.argv:
        run('leanchecker','--fresh','-v','MLWAS')
    stats=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('PASS elapsed=%.3f user=%.3f system=%.3f maxChildRSS_KiB=%d'%(time.monotonic()-begin,stats.ru_utime,stats.ru_stime,stats.ru_maxrss))
with tempfile.TemporaryDirectory(dir=base/'.lake') as out:
    build(Path(out))
