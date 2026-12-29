"""Run from the paper directory after checks/check.py. Keep review checks separate."""
from pathlib import Path
import re,sys,subprocess
paper=Path(__file__).resolve().parent.parent
assert paper==Path.cwd()
source=paper/'checks/Review36.lean'
assert not re.search(r'\b(sorry|admit|axiom|sorryAx|run_tac|extern|native_decide|unsafe|implemented_by|extern)\b',source.read_text())
import json, os, time
def run(*args):
    print('RUN', *args,flush=True)
    start=time.monotonic_ns()
    p=subprocess.Popen(args)
    pid,status,r=__import__('os').wait4(p.pid,0)
    p.returncode=__import__('os').waitstatus_to_exitcode(status)
    print(json.dumps(dict(command=args,elapsed_ns=time.monotonic_ns()-start,
        user_s=r.ru_utime,sys_s=r.ru_stime,maxrss_KiB=r.ru_maxrss,status=p.returncode)),flush=True)
    if p.returncode: raise SystemExit(p.returncode)

run('lake','env','lean','-DwarningAsError=true','-DautoImplicit=false','-R',str(source.parent),'-o','.lake/build/lib/lean/Review36.olean',str(source))
run('lake','env','leanchecker','--fresh','-v','Review36')
