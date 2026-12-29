#!/usr/bin/env python3
import re, csv, hashlib
from pathlib import Path
table = """Definition 1.1|Weights.Aspect
Definition 1.2|Weights.Preserves
Definition 1.6|Weights.OneSided
Definition 1.9|Weights.TwoSided
Theorem 1.3|DAG.theorem13 DAG.theorem13_all
Theorem 1.4|AllSizes.all14 Directed.theorem14
Theorem 1.5|AllSizes.all15 Undirected.theorem15
Theorem 1.7|AllSizes.all17 Directed.theorem17
Theorem 1.8|AllSizes.all18 Undirected.theorem18
Theorem 1.10|AllSizes.all110 Asymptotic.theorem110 Growth.finite_grid
Figure 2|Chain.matching Chain.figure2
Lemma 2.1|Printed.printed21 Directed.lemma21
Lemma 2.2|Cycles.lemma22
Lemma 2.3|Printed.printed23 Directed.lemma23
Lemma 3.1|Printed.printed31 Undirected.lemma31
Lemma 3.2|Cycles.lemma32
Lemma 3.3|Printed.printed33 Undirected.lemma33
Lemma 4.1|DAG.lemma41
Lemma 4.2|DAG.lemma42
Lemma 5.1|Grid.lemma51
Lemma 5.2|Grid.lemma52
Lemma 5.3|Growth.lemma53
Equation 1|Growth.strips
Equation 2|Growth.strips
Equation 3|Growth.equation3 Growth.grow
Appendix A|DAG.telescope"""
reg={r['label']:r for r in csv.DictReader(open('register.csv'))}
mapping=dict(l.split('|') for l in table.splitlines())
assert set(mapping)=={k for k in reg if not k.startswith(('Figure','Open Question')) or k=='Figure 2'}
files={p.stem:p.read_text() for p in Path('.').glob('*.lean')}
for mod,source in files.items():
 assert not re.search(r'\b(?:sorry|admit|axiom\s+[A-Za-z0-9_.]+\s*:|unsafe|native_decide|implemented_by|extern|sorryAx|partial)\b',source),mod
 if mod!='Audit':
  assert re.search(r'`'+mod+r'\b',files['Audit']),mod
  assert mod in Path('check.sh').read_text().split('for mod in ')[1].split(';')[0].split()
out=[]
for label,targets in mapping.items():
 for token in targets.split():
  mod,name=token.split('.')
  marker='def' if label.startswith('Definition') else 'theorem'
  loc=[i for i,l in enumerate(files[mod].splitlines(),1) if l.startswith(marker+' '+name+' ')]
  assert len(loc)==1,(label,token)
  if label.startswith(('Theorem','Lemma')):
   assert re.search(r'\b'+name+r'\b',files['Audit']),name
  out.append([label,reg[label]['pdf_page:line'],mod+'.lean',loc[0],name])
with open('proof-map.csv','w',newline='') as f:
 writer=csv.writer(f,lineterminator='\n');writer.writerow(['label','PDF','file','line','declaration']);writer.writerows(out)
print('Mapped',len(mapping),'source entries to',len(out),'declaration references. Scanned',len(files),'Lean files.')

def closure(root,seen):
 if root in seen or root not in files:return
 seen.add(root)
 for dep in re.findall(r'^import (\S+)',files[root],re.M):closure(dep,seen)
roots=set(row[2].removesuffix('.lean') for row in out)
deps=set()
for root in roots:closure(root,deps)
assert not deps.intersection({'Ties','Perturb'}),deps
assert deps==set(files)-{'Ties','Perturb','Audit'},deps
print('Verified numbered proof imports exclude both footnote modules.')
