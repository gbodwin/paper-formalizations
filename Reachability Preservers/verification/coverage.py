"""Run after building ReachabilityPreservers. Check the coverage and prior review modules."""
from pathlib import Path
import os, re, subprocess, tempfile, time

here=Path(__file__).resolve().parent
pkg=here.parent
os.chdir(pkg.parent)
mods=sorted(p.stem for p in (pkg/'ReachabilityPreservers').glob('*.lean'))
assert len(mods)==148
assert (pkg/'ReachabilityPreservers.lean').read_text().splitlines()==['import ReachabilityPreservers.'+m for m in mods]
for p in pkg.rglob('*.lean'):
    assert not re.search(r'\b(axiom|sorry|admit|unsafe|native_decide|implemented_by|extern|sorryAx|ofReduceBool)\b',p.read_text()),p
print('Checked 148 library modules, aggregate and verification sources for forbidden tokens.',flush=True)

def step(*cmd,env=None):
    start=time.monotonic_ns()
    proc=subprocess.Popen(cmd,env=env)
    _,status,usage=os.wait4(proc.pid,0)
    proc.returncode=os.waitstatus_to_exitcode(status)
    print(cmd[0],f'exit={proc.returncode}',f'wall_ns={time.monotonic_ns()-start}',
          f'user_s={usage.ru_utime:.6f}',f'system_s={usage.ru_stime:.6f}',
          f'maxrss_KiB={usage.ru_maxrss}',flush=True)
    if proc.returncode:raise SystemExit(proc.returncode)

step('lake','--wfail','build','ReachabilityPreservers')
with tempfile.TemporaryDirectory() as tmp:
    env=os.environ.copy()
    env['LEAN_PATH']=tmp+os.pathsep+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    flags=['-DwarningAsError=true','-DautoImplicit=false']
    modules=['Author','LemmaThree','Bernoulli','Retry','Probability','Torus','Unroll','Segment','Geometry','Forced','TorusScale','Exponents','SourceTerm','Numerical','Regime','Coverage']
    for mod in modules:
        print('Compiling',mod,flush=True)
        step('lean',*flags,'-R',str(here),'-o',tmp+'/'+mod+'.olean',str(here/(mod+'.lean')),env=env)
    step('leanchecker','--fresh','-v','Coverage',env=env)
    for mod in modules:
        step('leanchecker','-v',mod,env=env)
    audit=Path(tmp)/'ReviewAudit.lean'
    src=(here/'Audit.lean').read_text().split('\nopen ReachabilityPreservers\n')[0]
    assert 'if (`ReachabilityPreservers).isPrefixOf m then' in src
    src=src.replace('import ReachabilityPreservers','import Coverage',1).replace(
        'if (`ReachabilityPreservers).isPrefixOf m then',
        'if '+' || '.join('m == `'+mod for mod in modules)+' || (`ReachabilityPreservers).isPrefixOf m then')
    audit.write_text(src)
    step('lean',*flags,str(audit),env=env)
