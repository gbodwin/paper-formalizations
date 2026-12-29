"""Check the paper map against the import tree and replay list."""
from pathlib import Path
import csv
import hashlib
import re
import sys
from collections import Counter

root = Path(__file__).resolve().parent.parent
files = {f'SubsetFT.{p.stem}': p for p in (root/'SubsetFT').glob('*.lean')}
files['SubsetFT'] = root/'SubsetFT.lean'
files['Local18'] = root/'Local18.lean'
files['Approved'] = root/'Approved.lean'
assert len(files) == 219
replay = re.findall(r'`(SubsetFT(?:\.\w+)?)', (root/'verification/Replay.lean').read_text())
replay += re.findall(r'`(Local18|Approved)\b', (root/'verification/ApprovedAudit.lean').read_text().split('#eval do')[-1])
assert len(replay) == len(files) and set(replay) == set(files)
loaded = set()
def visit(name):
    if name in loaded:
        return
    loaded.add(name)
    for imp in re.findall(r'^import (SubsetFT(?:\.\w+)?|Local18|Approved)$', files[name].read_text(), re.M):
        assert replay.index(imp) < replay.index(name)
        visit(imp)
visit('Approved')
assert loaded == set(files)
rows = list(csv.DictReader((root/'map.tsv').open(), delimiter='\t'))
assert [int(r['id']) for r in rows] == list(range(1, 40))
refs = 0
for row in rows:
    for ref in row['lean'].split():
        if ref == '–':
            continue
        name, decl = ref.split('.')
        text = files[name if name in {'Local18', 'Approved'} else 'SubsetFT.' + name].read_text()
        assert re.search(r'\b(theorem|def|structure|abbrev) ' + re.escape(decl) + r'\b', text), ref
        refs += 1
print('Map PASS', len(rows), 'items,', refs, 'references,', len(loaded), 'modules')
print(dict(Counter(r['status'] for r in rows)))
if len(sys.argv) == 2:
    lines = Path(sys.argv[1]).read_bytes().split(b'\n')
    start = next(i for i, line in enumerate(lines) if line.startswith(b'L0@P0:'))
    lines = lines[start:start+1166]
    digest = hashlib.sha256(b'\n'.join(lines)+b'\n').hexdigest()
    assert digest == '8304b7d9e59f3873d5f710e4e36a0681c19d65c8a8f26ff3c1913c849d7d1431'
    for r in rows:
        i = int(r['line'])
        assert re.match('^L%d@P%d(?:-|:)'%(i,int(r['page'])-1),lines[i].decode())
    print('Source locations PASS', digest)
