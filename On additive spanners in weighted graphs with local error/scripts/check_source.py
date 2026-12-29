"""Compare a supplied pinned extraction to the exact version and section receipt, offline."""
from pathlib import Path
import hashlib,json,sys
record=json.loads((Path(__file__).resolve().parents[1]/'docs/source-digests.json').read_text())
assert record['stamp']=='arXiv:2103.09731v2' and record['date']=='8 May 2021'
a=Path(sys.argv[1]).read_bytes()
assert len(a)==record['view_bytes'] and hashlib.sha256(a).hexdigest()==record['view_sha256']
lines=a.splitlines(keepends=True)
assert len(lines)==record['view_lines']==1305
for i,line in enumerate(lines):assert line.startswith(f'L{i}@'.encode())
assert record['stamp'].encode() in lines[61]
assert len(record["sections"])==19
assert [i for x in record["sections"] for i in range(x["first"],x["last"]+1)]==list(range(1305))
for x in record['sections']:
    assert hashlib.sha256(b''.join(lines[x['first']:x['last']+1])).hexdigest()==x['sha256']
print(record['stamp'],len(a),'bytes',len(lines),'lines',len(record['sections']),'sections passed')
print('Extraction SHA256',record['view_sha256'])
