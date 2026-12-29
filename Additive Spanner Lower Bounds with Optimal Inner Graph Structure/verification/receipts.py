"""Reconcile the saved transcripts and reachability lists, without invoking Lean."""
from hashlib import sha256
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Enable Python assertions")
v = Path(__file__).resolve().parent
p = v.parent
r = v / 'receipts'
manifest = v / 'inputs.sha256'
assert sha256(manifest.read_bytes()).hexdigest() == '8ff8f331c61bd95d74dc54e7195ca8209a4bfbb443d886cee24d42fbfa4dca9f'
for line in manifest.read_text().splitlines():
    checksum, path = line.split('  ')
    assert sha256((p/path).read_bytes()).hexdigest() == checksum, path

modules = [s.split()[1] for s in (p/'OptimalInner.lean').read_text().splitlines()]
assert len(modules) == 45 and set(modules) == {x.stem for x in r.glob('*.replay')}
build = (v/'verification.log').read_text()
assert [s[10:] for s in build.splitlines() if s.startswith('replaying ')] == modules
for mod in modules:
    assert (r/(mod+'.replay')).read_text() == f'replaying {mod}\n'
pkgs = json.loads((p/'lake-manifest.json').read_bytes())['packages']
assert len(pkgs) == 9 and [x['name'] for x in pkgs] == (r/'packages').read_text().splitlines()
for pkg in pkgs:
    assert pkg['name']+' '+pkg['rev'] in build.splitlines()
audit = (r/'audit.log').read_text()
assert build.endswith(audit+'Strict compilation, replay and recursive project audit passed\n')
assert {s.split()[-1] for s in audit.splitlines() if s.startswith('Checked declarations from ')} == set(modules)
assert 'Recursive axiom check passed for 1740 declarations in 45 modules' in audit
assert 'sorryAx' not in audit
fresh = (v/'fresh.log').read_text()
assert fresh == 'replaying OptimalInner with --fresh\n'
trace = (v/'trace.log').read_text()
assert (r/'clean.log').read_text() == build+trace+'Signature, dependency and exponent checks passed.\n'+fresh+'All strict checks and fresh replay passed.\n'

*records, totals = (r/'dependencies.log').read_text().splitlines()
assert totals == 'RAW|1740|45|14163|274650|[Quot.sound, Classical.choice, propext]' and totals in trace
graph = {}
for line in records:
    tag, name, *links = line.split('|')
    assert tag == 'NODE' and name not in graph
    graph[name] = set(links)-{''}
assert len(graph) == 1740 and sum(map(len, graph.values())) == 10563
assert set.union(*graph.values()) <= graph.keys()

def closure(key, root, size):
    seen = {'OptimalInner.'+root}
    while True:
        nxt = seen.union(*(graph[n] for n in seen))
        if nxt == seen:
            break
        seen = nxt
    assert len(seen) == size
    assert sorted(seen) == (v/(key+'.txt')).read_text().splitlines()
    return seen

s = closure('spanner','theorem_1_3_finite',910)
e = closure('emulator','theorem_1_5_finite',468)
assert len(s&e) == 250 and len(graph.keys()-(s|e)) == 612
closure('product','Obstacle.theorem_6_9',748)
closure('comparison','Obstacle.original_7_19',733)
closure('table5','Table5.table5',28)
print('Frozen inputs, nine pins, replay and audit transcripts, dependency graph and five closures agree.')
