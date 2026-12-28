"""Reconcile kernel-checked values with the environment's dependency graph."""
import hashlib,json,sys
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def audit(graph, readback):
 rows=[json.loads(r) for r in graph.read_bytes().splitlines()]
 nodes={r['name']:r for r in rows}
 assert len(rows)==len(nodes) and all(not r['partial'] and not r['unsafe'] for r in rows)
 axioms={n for n,r in nodes.items() if r['axiom']}
 assert axioms=={'propext','Classical.choice','Quot.sound'}
 assert all(set(r['deps'])<=nodes.keys() for r in rows)
 data=[json.loads(r) for r in readback.read_bytes().splitlines()]
 expected={'ports':['StartupInterface.Ready.named'],'sourceCount':['StartupInterface.census'],
 'preserver':['CheckJoined.check','CheckedStartup.startup','RestorableShortestPaths.Distributed.Truncated.PortExecution.preserver'],
 'spanner':['CheckSpannerBudget.both','RestorableShortestPaths.Distributed.Truncated.PortExecution.spanner']}
 for name in ('physical₂','physical₃','additive₂','additive₃'):
  expected[name]=['StartupInterface.ports','IndependentTemporal.'+name]
  if name.startswith('physical'):expected[name].append('StartupInterface.sourceCount')
 assert len(data)==8 and {r['name'] for r in data}=={'StartupInterface.'+n for n in expected}
 checks={}
 for a in data:
  name=a['name'];r=nodes[name]
  assert r['kind']=='theorem' and a['checked_value'] and r['type']==a['type'] and set(r['deps'])==set(a['refs'])
  pending=[name];seen=set()
  while pending:
   q=pending.pop()
   if q in seen:continue
   seen.add(q);pending.extend(nodes[q]['deps'])
  assert set(a['axioms'])==set(r['axioms'])==seen&axioms
  required=expected[name.split('.')[-1]]
  assert set(required)<=seen,(name,set(required)-seen)
  checks[name]={'reachable':len(seen),'type_sha256':sha(r['type'].encode()),'required':required}
 imported=[(n,r['module'],r['deps']) for n,r in sorted(nodes.items()) if r['module']!='Interface']
 return dict(axioms=sorted(axioms),nodes=len(nodes),imported=len(imported),
  imported_dependency_sha256=sha(json.dumps(imported,separators=(',',':')).encode()),roots=checks)
if __name__=='__main__':
 print(json.dumps(audit(Path(sys.argv[1]),Path(sys.argv[2])),sort_keys=True,indent=2))
