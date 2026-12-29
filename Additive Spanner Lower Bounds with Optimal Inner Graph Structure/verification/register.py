from pathlib import Path
import re,hashlib,subprocess,sys
P=Path(__file__).resolve().parents[1]
pdf=Path(sys.argv[1])
sha=lambda x:hashlib.sha256(x).hexdigest()
def call(*a):
    return subprocess.check_output(a)
assert sha(pdf.read_bytes())=='740f8a77d4e72d2fd1b5c2eb99fcdb45d1d449f7edad779e0365b3f42ab72437'
print('Pinned PDF',sha(pdf.read_bytes()))
pages=call('pdftotext','-layout',pdf,'-').decode().rstrip('\f').split('\f')
assert len(pages)==38
items={}
for i,page in enumerate(pages,1):
    for m in re.finditer(r'^[ \t]*(Definition|Claim|Theorem|Lemma) ([A\d]\.\d+)(.*)',page,re.M):
        kind,num,rest=m.groups()
        if rest.startswith((',',')',' specifies',' follows from',' and Property')): continue
        assert num not in items,(i,m[0])
        items[num]=kind,i

rows=[s.split('|')[1:6] for s in (P/'STATEMENTS.md').read_text().splitlines() if s.startswith('| [')]
assert len(rows)==len(items)==55
count=0
for (num,(kind,i)),(title,page,status,anchors,comparison) in zip(items.items(),rows):
    assert title.strip()==f'[{kind} {num}](https://arxiv.org/pdf/2404.18337v1#page={i})' and int(page)==i
    assert status.strip() and comparison.strip()
    if num=='1.2':
        assert not anchors.strip()
        continue
    for ref in anchors.strip().split(', '):
        mod,n,name=re.fullmatch(r'(\w+)\.lean L(\d+) \(([^)]+)\)',ref).groups()
        l=(P/'OptimalInner'/(mod+'.lean')).read_text().splitlines()[int(n)-1]
        assert re.search(r'\b(?:def|theorem|structure|abbrev|inductive|lemma) '+re.escape(name)+r'(?=\s|$)',l),(num,ref,l)
        count+=1
assert count==169
print('55 numbered statements in source order and',count,'Lean references verified.')

# Table 5 is an additional unnumbered item, separate from the 55 headings.
assert 'Table 5' in pages[6] and 'integer points contained in the convex hull' in pages[6]
assert 'Table 5:' in pages[7] and 'This work (based' in pages[7]
table_refs = [s for s in (P/'STATEMENTS.md').read_text().splitlines() if s.startswith('Table 5 references')]
assert len(table_refs)==1
pairs=re.findall(r'Table5.lean L(\d+) \((\w+)\)',table_refs[0])
assert [name for _,name in pairs]==['generators','lattice','generator_count','upper','lower','table5']
source=(P/'OptimalInner/Table5.lean').read_text().splitlines()
for line,name in pairs:
    assert re.match(r'(?:theorem|def) '+name+r'\b',source[int(line)-1])
print('Table 5, pp. 7–8, and six additional Lean references verified.')
