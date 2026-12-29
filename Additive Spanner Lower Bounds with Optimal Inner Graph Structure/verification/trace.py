"""Validate full clean replay, then summarize the separate Lean dependency traversal."""
from pathlib import Path
import sys
P=Path(__file__).resolve().parents[1]
B=Path(sys.argv[1])
H=B
mods=[x.split()[1] for x in (P/'OptimalInner.lean').read_text().splitlines()]
log=(B/'verification.log').read_text()
assert log.rstrip().endswith('Strict compilation, replay and recursive project audit passed')
assert len(mods)==45 and set(mods)==set(p.stem for p in B.glob('*.replay'))
assert [x.split()[-1] for x in log.splitlines() if x.startswith('replaying ')]==mods
for mod in mods:
    assert (B/(mod+'.replay')).read_text().strip()=='replaying '+mod
    assert (B/'out'/(mod.replace('.','/')+'.olean')).stat().st_size>0
assert {s.split()[-1] for s in log.splitlines() if s.startswith('Checked declarations from ')}==set(mods)
assert 'Recursive axiom check passed for 1740 declarations in 45 modules' in log
assert sorted((B/'audit.log').read_text().splitlines())==sorted(log.split('replaying OptimalInner.FullProduct\n')[1].split('Strict compilation, replay and recursive project audit passed')[0].splitlines())
print('All 45 strict module compilations and 45 per-module replays succeeded. Audit covers 1740 declarations.')
raw=(H/'dependencies.log').read_text()
lines=raw.splitlines()
assert len(lines)==1741 and lines[-1].startswith('RAW|1740|45|'),(len(lines),lines[-1][:128])
print(lines[-1])
G={}
for line in lines[:-1]:
    tag,name,*ds=line.split('|')
    assert tag=='NODE' and name not in G,(tag,name)
    G[name]=set(filter(bool,ds))
assert len(G)==1740 and set.union(*G.values())<=set(G)
print(len(G),'vertices and',sum(map(len,G.values())),'project-to-project dependency edges')
def reach(root):
    seen=set()
    stack=[root]
    while stack:
        name=stack.pop()
        if name not in seen:
            seen.add(name)
            stack.extend(G[name]-seen)
    return seen
def check(tag,root,expected,exclude):
    seen=reach('OptimalInner.'+root)
    print(tag,'closure includes',len(seen),'project declarations counting the theorem itself')
    (H/(tag+'.txt')).write_text('\n'.join(sorted(seen))+'\n')
    for n in expected.split():
        assert 'OptimalInner.'+n in seen,('missing',tag,n)
    print('Confirmed reachable',expected)
    for n in exclude.split():
        assert 'OptimalInner.'+n in G and 'OptimalInner.'+n not in seen,('unexpected',tag,n)
    if exclude: print('Confirmed independent of',exclude)
    return seen
both='Geometry.lemma_4_3 Clique.real_threshold Obstacle.density Obstacle.lemma_7_19 Attach.private_bounds'
s=check('spanner','theorem_1_3_finite','theorem_1_3 Obstacle.fixed_budget Obstacle.growth Obstacle.choose_scale Obstacle.transfer Obstacle.rigidity Obstacle.private_product Product.private_budget Obstacle.many_missing Move.charge_bound Attach.claim_A_9',both+' Clique.lemma_5_4')
e=check('emulator','theorem_1_5_finite','theorem_1_5 Clique.fixed_budget Clique.lemma_5_4 Expansion.Routes.budget Clique.claim_5_1 Clique.claim_5_2 Clique.contraction_budget Clique.contraction_detour Outer.theorem_4_1',both+' Obstacle.rigidity')
print('Shared project declarations',len(s&e))
print('Other project declarations outside both closures',len(set(G)-(s|e)))

check('product','Obstacle.theorem_6_9','Obstacle.theorem_6_9_2 Obstacle.full_count Obstacle.full_cover Obstacle.density Obstacle.lift_run Obstacle.lift_injective Obstacle.witness_exclusive Attach.claim_A_10 Product.visit_inj','')
check('comparison','Obstacle.original_7_19','Pipe.marked_reduction Obstacle.lemma_7_19 Obstacle.price_unchanged','')
check('table5','Table5.table5','Table5.lower Table5.upper Table5.generator_count Table5.column','')
