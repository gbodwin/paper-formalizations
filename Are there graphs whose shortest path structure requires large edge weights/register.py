#!/usr/bin/env python3
"""Regenerate and independently check statement anchors against arXiv v4."""
import csv, hashlib, re, subprocess, sys, pathlib
from collections import defaultdict, Counter
from pathlib import Path
pdf = Path(sys.argv[1])
sha = '2e86a5665a8cf48dbabda05bb0997d96d4f9d2fba6474dab5eee804b76fcd632'
assert hashlib.sha256(pdf.read_bytes()).hexdigest()==sha
pages = subprocess.check_output(['pdftotext','-layout',str(pdf),'-']).decode().split('\f')
assert len(pages)==22 and 'arXiv:2308.13054v4 [cs.DS] 27 Jun 2025' in pages[0]
items = """Definition 1.1|2:23|Maximum edge weight divided by minimum, for positive weights.
Definition 1.2|3:1|Every H-shortest path is G-shortest on the same support, including ties.
Figure 1|3:17|Illustration of reweighting.
Figure 2|4:21|Unit chain and one heavy arc force a linear lower bound (§1.1, lines 6–12).
Theorem 1.3|4:24 14:47|Every n-vertex DAG admits an exact preserver of aspect O(n).
Theorem 1.4|4:33 7:35|Some directed graphs force aspect 2^Ω(n) for exact preservation.
Theorem 1.5|4:40 10:68|Some undirected graphs force aspect 2^Ω(n) for exact preservation.
Definition 1.6|5:1|Every H-shortest path has G-stretch at most α.
Theorem 1.7|5:12 10:21|Directed exponential lower bound for arbitrary finite α, including α depending on n.
Theorem 1.8|5:17 13:37|Undirected exponential lower bound for stretch 1+ε through ε = 1/12.
Definition 1.9|5:31|Every path of H-stretch ≤ αH has G-stretch ≤ αG.
Theorem 1.10|5:43 15:18|DAG lower bound αH^Ω(√n) for αH, αG > 1.
Open Question 1|6:38|Other classes with polynomial aspect.
Open Question 2|6:44|Undirected constant stretch with polynomial aspect.
Open Question 3|7:4|DAGs with polynomially bounded integer weights.
Open Question 4|7:16|Instance-optimal algorithms.
Figure 3|9:7|Alternating triangles.
Figure 4|9:24|Directed path comparisons.
Lemma 2.1|9:56|The designated directed paths are shortest, uniquely in the proof.
Lemma 2.2|9:77|Keeping these paths shortest forces aspect 2^Ω(n).
Lemma 2.3|10:34|Each designated directed path is uniquely α-approximate.
Figure 5|12:13|Pentagons with permuted cross edges.
Figure 6|12:33|Undirected path comparisons.
Lemma 3.1|12:54|The designated undirected paths are uniquely shortest.
Lemma 3.2|13:10|Keeping these paths shortest forces aspect 2^Ω(n).
Lemma 3.3|14:7|Each designated undirected path is uniquely 13/12-approximate.
Lemma 4.1|14:57|Reduced costs preserve all shortest paths in both directions.
Lemma 4.2|15:8|The reweighted aspect ratio is at most n+1.
Figure 7|15:55|Grid with rightward and upward arcs.
Lemma 5.1|16:12|One row up, vertical first is uniquely αG-approximate.
Lemma 5.2|16:41|One column right, horizontal last is uniquely αG-approximate.
Lemma 5.3|17:22|With H minimum 1 the last row and column total at least αH^(√n−1).
Equation 1|17:55|Comparison with the shifted row.
Figure 8|18:20|Grid induction paths.
Equation 2|18:35|Comparison with the shifted column.
Equation 3|18:44|Sum of the two comparisons.
Appendix A|21:1|Telescoping proof of Lemma 4.1."""
found=defaultdict(list)
for p,page in enumerate(pages,1):
 for i,line in enumerate(page.splitlines(),1):
  m=re.match(r'^\s*((?:Theorem|Definition) 1\.\d+(?= \()|Lemma [2-5]\.\d+(?=\.)|Figure \d+(?=:)|Open Question \d+(?=\.)|Appendix A)',line)
  eq=re.search(r'\(([1-3])\)\s*$',line)
  if m or eq: found[m[1] if m else 'Equation '+eq[1]].append(f'{p}:{i}')
rows=[l.split('|') for l in items.splitlines()]
assert {k:v.split() for k,v,_ in rows}==found
assert Counter(k.split()[0] for k in found)==Counter(Theorem=6,Lemma=11,Definition=4,Figure=8,Open=4,Equation=3,Appendix=1)
with open("register.csv","w",newline='') as f:
 w=csv.writer(f,lineterminator='\n')
 w.writerow(['label','pdf_page:line','printed_page','summary','source'])
 for k,v,s in rows:
  n=int(v.split(':')[0])
  w.writerow([k,v,n-1,s,'https://arxiv.org/pdf/2308.13054v4#page='+str(n)])
print('Source SHA-256 OK. Matched',len(rows),'entries and',sum(map(len,found.values())),'locations, including six restatements.')
