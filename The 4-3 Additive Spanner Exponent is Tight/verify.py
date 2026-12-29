"""Run from repository root using lake env python3 path/to/verify.py."""
import hashlib, os, re, resource, subprocess, tempfile, time
from pathlib import Path
paper = Path(__file__).resolve().parent
repo = paper.parent
deps = [str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep)
        if p and Path(p).resolve() != repo/'.lake/build/lib/lean']
os.chdir(paper)
clean = Path(tempfile.mkdtemp(prefix="four-thirds-",dir=repo/".lake"))
os.environ.update(LEAN_PATH=os.pathsep.join([str(clean)]+deps),LEAN_NUM_THREADS='2')
def run(*args):
    start = time.monotonic()
    print('+',*args,flush=True)
    subprocess.run(args,check=True)
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    print('wall_s=%.2f cpu_total_s=%.2f peak_kib=%d' % (time.monotonic()-start,r.ru_utime+r.ru_stime,r.ru_maxrss),flush=True)
modules = ['Additive.'+s for s in 'Base Box Product Gap Finite Size Scale Main Label Routes Packing Turns Counts Density Digits Average Designated ExactGap Deletion'.split()] + [
    'Additive','Regime','Boundary','Projection','Fidelity','Emulator','Encode','Weighted','Segments','Split','ExactFamily','Review','Layered','Appendix',
    'Obstacle.Enumerate','Obstacle.Paths','Obstacle.Decode','Obstacle.Certificate','Obstacle.Numbers','Obstacle','Main',
    'Shorter','Details','Independent','Complete']
flags = ['-DautoImplicit=false','-DwarningAsError=true']
def compile_module(name):
    src = Path(name.replace('.','/')+'.lean')
    code = src.read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern|ofReduceBool|sorryAx|run_cmd|run_tac|elab|macro)\b',code):
        raise ValueError(src)
    out = clean/src.with_suffix('.olean')
    out.parent.mkdir(exist_ok=True)
    print(src,hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
    run('lean',*flags,'-o',str(out),str(src))
if __name__ == '__main__':
    run('lean','--version')
    assert set(modules)=={p.with_suffix('').as_posix().replace('/','.') for p in Path('.').rglob('*.lean') if p.name!='Audit.lean'}
    for name in modules:
        compile_module(name)
    run('lean',*flags,'Audit.lean')
    run('python3','independent.py')
    run('leanchecker','-v',*[m for m in modules if '.' not in m])
    run('leanchecker','-v','--fresh','Complete')
    print('PASS')
