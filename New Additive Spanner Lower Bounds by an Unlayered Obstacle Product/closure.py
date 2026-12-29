"""Check compiled project-local dependencies, including generated constants."""
from pathlib import Path

ev = Path('evidence')
rows = (ev/'dependencies.tsv').read_text().splitlines()
base = Path('predecessor/dependencies.tsv').read_text().splitlines()
assert set(base) <= set(rows) and len(base) == 2131
table = {n: (m, refs) for m, n, *refs in (row.split('\t') for row in rows)}
assert len(table) == len(rows)
assert all(a in table for _, refs in table.values() for a in refs)
old_modules = {r.split('\t')[0] for r in base}
new_modules = {m for m, _ in table.values()} - old_modules
assert len(old_modules) == 115 and len(new_modules) == 9
excluded = {'Unlayered.Parameters', 'Unlayered.Forcing'}
assert excluded <= old_modules

# A path into this pair of modules would have to contain a first edge into it.
outside = [n for n, (m, _) in table.items() if m not in excluded]
assert all(table[r][0] not in excluded for n in outside for r in table[n][1])
print('All 2131 predecessor dependency rows retained.')
print('No direct edge from any of the', len(outside), 'declarations outside Parameters and Forcing enters either module.')

def closure(roots):
    todo = list(roots)
    seen = set()
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        todo.extend(table[n][1])
    modules = {table[n][0] for n in seen}
    assert not (modules & excluded)
    return seen, modules

for i, total, mc in [(1,64,9), (2,839,55), (3,565,29), (4,837,54), (5,828,54), (6,826,53)]:
    root = 'Unlayered.' + ('' if i in [1,3] else 'RealBounds.') + 'theorem' + str(i)
    seen, mods = closure([root])
    assert mods <= old_modules
    if i in {2,4,5,6}:
        assert 'Unlayered.Round.Pruned.theorem' + str(i) in seen
        assert {'Unlayered.'+m for m in ['Tolls','Shell','PrunedResults','PrunedGap','Unpruned']} <= mods
    assert len(seen) == total and len(mods) == mc
    print(root, len(seen), len(mods), 'Parameters and Forcing excluded')
    (ev/f'closure{i}.txt').write_text(''.join(table[n][0]+'\t'+n+'\n' for n in sorted(seen)))

print('No reconstructed module enters any of the six headline closures.')
print('T2, T4, T5, T6 reach their pruned versions, PrunedGap, Unpruned, Tolls and Shell.')
new = [n for n, (m, _) in table.items() if m in new_modules]
closure(new)
print('All', len(new), 'new declarations also exclude Parameters and Forcing transitively.')
for family in ('','Round.','Round.Pruned.'):
    for i in [2,4,5,6]:
        root = 'Unlayered.' + family + 'theorem' + str(i)
        seen, mods = closure([root])
        assert mods <= old_modules
        print(root, len(seen), len(mods), 'Parameters and Forcing excluded')
