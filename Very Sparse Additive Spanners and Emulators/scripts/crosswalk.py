"""Rebuild and validate the exact v1 crosswalk. Run from the paper directory."""
from pathlib import Path
import csv, hashlib, json, re
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
paths=sorted([Path('SparseV1.lean'),*Path('SparseV1').glob('*.lean')])
files={p.stem:p for p in paths}
source=Path('receipts/sources.sha256')
source.write_text(''.join(sha(p)+'  '+str(p)+'\n' for p in paths))
rows=list(csv.DictReader(open('docs/map.tsv'),delimiter='\t'))
ranges={r['scope']:r for r in csv.DictReader(open('docs/ranges.tsv'),delimiter='\t')}
def scope(r):
    a,b=r['source'],r['declaration']
    if r['status']=='Background':return None
    if b=='flexible_error':return 'terminal error'
    if b=='claim_one':return 'Claim 1'
    if b=='strip_union_bound':return 'Lemma 1'
    if a.startswith('Theorem '):return a[:9]
    if a.startswith(('Claim 2','Claim 3','Algorithm 3')):return 'Algorithm 3 and Claim 3'
    if a.startswith('Claim 4'):return 'Claim 4'
    if a.startswith('Claim 5'):return 'Claim 5'
    if b=='clean':return 'multiplicative spanner'
    if a.startswith('Definition'):return 'distance semantics'
    if a.startswith('Lemma 2'):return 'Lemma 2'
    if a.startswith('Lemma 3'):return 'Lemma 3'
    return {'3':'consistent paths','4':'clusters','5':'multiplicative spanner' if b in ('small_mult','order') else 'strip selection',
        '6':'Lemma 2','8':'parameters' if b in ('parameters','distortion_round') else 'hitting and subset',
        '9':'Algorithm 4 and continuations'}[r['page']]
base='https://arxiv.org/pdf/1505.05630v1'
out=['# Proof map for arXiv 1505.05630v1','',
     'Source links use physical PDF pages. L labels refer to the recorded reader extraction. See [the range hashes](ranges.tsv) and [the full index with module hashes](crosswalk.json).',
     '', 'Each entry links to the first line of the named declaration. A repaired entry identifies a proof or statement change. Conditional entries identify an external premise. A counterexample concerns the printed rule.', '']
for row in rows:
    path=files[row['module']]
    dec=row['declaration']
    matches=list(re.finditer(r'^(?:noncomputable )?(?:theorem|structure|inductive|def|abbrev) '+re.escape(dec)+r'\b',path.read_text(),re.M))
    assert len(matches)==1,(path,dec)
    line=path.read_text()[:matches[0].start()].count('\n')+1
    page=int(row['page'])
    name=scope(row)
    loc=ranges[name] if name else None
    row.update(line=line,file=str(path),sha256=sha(path),pdf=base+'#page='+str(page),source_range=loc)
    label=f'p. {page}'+(f" · L{loc['start']}"+(f"–{loc['end']}" if loc["start"]!=loc["end"] else "") if loc else '')
    out.extend([f"### {row['source']}",'',
        f"**{row['status']}** · [{label}]({row['pdf']}) · [`{path.name} · {dec}`](../{path}#L{line})",
        '',row['note'],''])
Path('docs/crosswalk.json').write_text(json.dumps(rows,indent=2,ensure_ascii=False)+'\n')
Path('docs/crosswalk.md').write_text('\n'.join(out).rstrip()+'\n')
print(len(rows),'entries in',len(paths),'audited project files')
