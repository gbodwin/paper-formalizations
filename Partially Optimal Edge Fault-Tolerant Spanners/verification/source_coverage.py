"""Index checks on the complete pinned reader text. Semantic review is separate."""
import re, json, sys, hashlib
from pathlib import Path
root=Path(__file__).resolve().parent.parent
src=Path(sys.argv[1]).read_bytes()
idx=json.loads((root/'verification/crosswalk.json').read_text())
sha=hashlib.sha256(src).hexdigest()
assert sha==idx['reader_sha256']==json.loads((root/'source.json').read_text())['sha256']
lines=src.decode().splitlines()
assert len(lines)==1074
sections=[
(0,57,'front matter, motivation and introduction'),
(58,184,'definition, comparison table and cited prior bounds'),
(185,256,'main results, gap comparisons, conjecture and algorithms'),
(257,327,'background, extremum and greedy overview'),
(328,402,'strong blocking, structural reductions and Theorem 2.1'),
(403,454,'algorithms, cuts and Section 3 lemmas'),
(455,509,'density bound, definitions and reductions'),
(510,613,'alternating trail counts and exact sampling'),
(614,748,'possible maxima and dispersion'),
(749,827,'combination and both exponents'),
(828,885,'bibliography and Appendix A heading'),
(886,903,'Appendix B lower bound and polygon convention'),
(904,923,'Appendix A figure in reader order'),
(924,947,'octagon and incidence graph'),
(948,1027,'copy counts and change of parameters'),
(1028,1041,'edge forcing'),
(1042,1073,'Appendix C, final page marker')]
assert [i for lo,hi,_ in sections for i in range(lo,hi+1)]==list(range(len(lines)))
heads=[]
for i,line in enumerate(lines):
    assert line.startswith(f'L{i}@P')
    h=re.match(r'L\d+@P[0-9-]+: \d*((?:Theorem|Lemma|Conjecture|Corollary) [1-4BC]\.\d|(?:Definition|Algorithm) \d)(?: \(|\. | [A-Z])',line)
    if not h or i==473: continue  # L473 finishes the preceding reference to 1.6.
    rows=[r for r in idx['entries'] if any(a<=i<=b for a,b in r['reader_ranges'])]
    assert rows
    n=sum(bool(r['locations']) for r in rows)
    if not n: assert h[1] in ('Theorem 1.1','Theorem 1.2','Conjecture 1.5')
    heads.append((i,h[1]))
assert [x for _,x in heads]==[
 'Definition 1','Theorem 1.1','Theorem 1.2','Theorem 1.3','Theorem 1.4','Conjecture 1.5',
 'Theorem 1.6','Definition 2','Definition 3','Theorem 2.1','Algorithm 1','Lemma 3.1',
 'Algorithm 2','Lemma 3.2','Theorem 4.1','Definition 4','Definition 5','Lemma 4.2','Lemma 4.3',
 'Lemma 4.4','Lemma 4.5','Lemma 4.6','Theorem B.1','Theorem B.2','Corollary B.3','Lemma B.4',
 'Lemma C.1','Lemma C.2'],heads
print('PASS',sha,len(src),'bytes,',len(lines),'reader lines,',len(heads),'numbered headings indexed')
for lo,hi,title in sections:
    print(f'L{lo}–{hi}',title)
    for i,h in heads:
        if lo<=i<=hi: print('  ',i,h)
print('Theorems 1.1–1.3 are attributed results. The linear observation preceding 1.3 is proved here. Conjecture 1.5 is open.')
print('Coverage of labels and line ranges is a consistency check. See Author.md, Ledger.md and Review.md for mathematical interpretation.')
