"""Run from the paper directory using the pinned Lake and Lean."""
from pathlib import Path
import hashlib, json, resource, subprocess, time, re
paper=Path(__file__).resolve().parent.parent
assert paper==Path.cwd()
files=sorted((paper/'VeryFaulty').glob('*.lean'))+[paper/'VeryFaulty.lean']
files+=sorted((paper/'Auxiliary').glob('*.lean'))+[paper/'Auxiliary.lean']
files+=sorted((paper/"Conclusions").glob("*.lean"))+[paper/"Conclusions.lean"]
files+=sorted((paper/"Detour").glob("*.lean"))+[paper/"Detour.lean"]
files+=sorted((paper/"Ledger").glob("*.lean"))+[paper/"Ledger.lean"]
files+=sorted((paper/"Ties").glob("*.lean"))+[paper/"Ties.lean"]
files+=sorted((paper/"Obstacle").glob("*.lean"))+[paper/"Obstacle.lean"]
files+=sorted((paper/"Density").glob("*.lean"))+[paper/"Density.lean"]
files+=sorted((paper/"Switch").glob("*.lean"))+[paper/"Switch.lean"]
names={'.'.join(f.relative_to(paper).with_suffix('').parts): f for f in files}
seen=set()
def visit(m):
    if m not in seen:
        seen.add(m)
        for dep in re.findall(r'^import ((?:VeryFaulty|Auxiliary|Conclusions|Detour|Ledger|Ties|Obstacle|Density|Switch)[.\w]*)', names[m].read_text(), re.M):
            visit(dep)
visit('Switch')
assert seen==set(names)
for f in files:
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|run_tac|unsafe|implemented_by|extern)\b',f.read_text())
    print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name,flush=True)
def run(*args):
    print('RUN', *args,flush=True)
    start=time.monotonic_ns()
    p=subprocess.Popen(args)
    pid,status,r=__import__('os').wait4(p.pid,0)
    p.returncode=__import__('os').waitstatus_to_exitcode(status)
    print(json.dumps(dict(command=args,elapsed_ns=time.monotonic_ns()-start,
        user_s=r.ru_utime,sys_s=r.ru_stime,maxrss_KiB=r.ru_maxrss,status=p.returncode)),flush=True)
    if p.returncode: raise SystemExit(p.returncode)
run('lean','--version')
run('lake','--wfail','build','Switch')
run('lake','env','lean','-DwarningAsError=true',str(paper/'checks'/'Audit.lean'))
run('lake','env','leanchecker','--fresh','-v','Switch')
