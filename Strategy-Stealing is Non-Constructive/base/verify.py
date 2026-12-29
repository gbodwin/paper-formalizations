#!/usr/bin/env python3
"""A clean build and two forms of kernel replay, with resource measurements."""
import subprocess,os,pathlib,time,tempfile,resource,re,sys,shutil
if not __debug__: raise SystemExit('Enable Python assertions')
root=pathlib.Path(__file__).resolve().parent
os.chdir(root)
t0=time.monotonic()
modules='Game Boards Moves Hex Poset Examples Circuit Program Serialize Generate Machine Width Promise StrategyStealing DFS PosetSpace Evaluate Subsets MakerSpace Upper BitTape BitEval BitProgram BitHard Nested Poison Completeness Six Counterexample Storage Banks Packed Repair Minimal Domain Readback Fidelity Results Unique Stream Crossing Separate CompleteHex Control Sheet Sweep Probe Lower Count Lookup Fetch BinaryOps Expr Translate LinkTape FrontTape SingleTape TapeResults'.split()
assert {p.stem for p in root.glob('*.lean')}==set(modules+['Audit'])
flags=['-DwarningAsError=true','-DautoImplicit=false','-t0']
assert '4.34.0' in subprocess.check_output(['lean','--version'],text=True)
print(subprocess.check_output(['lean','--version'],text=True),flush=True)
for m in modules:
    s=(root/(m+'.lean')).read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|opaque|native_decide|implemented_by|extern|run_cmd|set_option)\b',s),m
with tempfile.TemporaryDirectory(dir=root,prefix='verify-') as d:
    for m in modules+['Audit']:
        shutil.copyfile(root/(m+'.lean'),pathlib.Path(d)/(m+'.lean'))
    os.chdir(d)
    os.environ['LEAN_PATH']=d
    def run(*args):
        start=time.monotonic()
        print(' '.join(args),flush=True)
        subprocess.run(args,check=True)
        print(f'elapsed {time.monotonic()-start:.3f} s',flush=True)
    for m in modules:
        run('lean',*flags,'-o',m+'.olean',m+'.lean')
    run('lean',*flags,'Audit.lean')
    for m in modules:
        run('leanchecker','-v',m)
    shutil.copyfile(root/'fixtures.lean.in','Fixtures.lean')
    with open('cases.jsonl','wb') as out:
        print('lean --run Fixtures.lean',flush=True)
        subprocess.run(['lean','--run','Fixtures.lean'],check=True,stdout=out)
    with open('cases.jsonl','rb') as inp:
        subprocess.run([sys.executable,str(root/'crosscheck.py')],check=True,stdin=inp)
    run('leanchecker','-v','--fresh','TapeResults')
    shutil.copyfile(root/'transitions.lean.in','Transitions.lean')
    observed=subprocess.check_output(['lean',*flags,'--run','Transitions.lean'])
    assert observed == (root/'transitions.log').read_bytes()
    print(observed.decode(),end='')
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print(f'PASS   wall {time.monotonic()-t0:.3f} s   user {r.ru_utime:.3f} s   system {r.ru_stime:.3f} s   max child RSS {r.ru_maxrss} KiB')
