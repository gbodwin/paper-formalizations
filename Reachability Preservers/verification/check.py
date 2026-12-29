from pathlib import Path
import subprocess,resource,time,datetime,sys,re,os
here=Path(__file__).resolve().parent
root=here.parents[1]
os.chdir(root)
pkg=here.parent
name='ReachabilityPreservers'
modules=sorted(p.stem for p in (pkg/name).glob('*.lean'))
index=(pkg/(name+'.lean')).read_text().splitlines()
assert index==['import '+name+'.'+m for m in modules]
for file in pkg.rglob('*.lean'):
    if re.search(r'\b(axiom|sorry|admit|unsafe|native_decide|implemented_by|extern|sorryAx|ofReduceBool)\b',file.read_text()):
        raise SystemExit(f'Forbidden token in {file}')
def run(*args):
    t=time.monotonic_ns()
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(),*args,flush=True)
    p=subprocess.Popen(args)
    _,status,ru=os.wait4(p.pid,0)
    p.returncode=os.waitstatus_to_exitcode(status)
    print(f'exit={p.returncode} wall_ns={time.monotonic_ns()-t} user_s={ru.ru_utime:.6f} system_s={ru.ru_stime:.6f} maxrss_KiB={ru.ru_maxrss}',flush=True)
    if p.returncode:sys.exit(p.returncode)
run('lean','--version')
run('lake','--wfail','build',name)
run('lake','env','leanchecker','--fresh','-v',name)
run('lake','env','leanchecker','-v',name)
run('lake','env','lean','-DwarningAsError=true','-DautoImplicit=false',str((here/'Audit.lean').relative_to(root)))
run('lake','env','lean','-DwarningAsError=true','-DautoImplicit=false',str((here/'Fidelity.lean').relative_to(root)))
