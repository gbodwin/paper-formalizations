"""Audit the exact module set and transitive declaration closure. Run after Audit.lean."""
import json,sys,csv
from collections import deque
from pathlib import Path
if not __debug__:raise SystemExit("run Python without -O")
root=Path(__file__).resolve().parent
folder=Path(sys.argv[1]).resolve()
def lines(p):return p.read_text().splitlines()
assert not (folder/'strict-violations.txt').read_bytes()
mods=lines(root/'modules.txt')
units=set(mods)
assert {'.'.join(p.relative_to(root/'Proof').with_suffix('').parts) for p in (root/'Proof').rglob('*.lean')}==units
info=json.loads((folder/'summary.json').read_text())
assert len(units)==len(mods)==info['project_modules']==785
assert units<=set(lines(folder/'import-closure-loaded.txt'))
allowed={'propext','Classical.choice','Quot.sound'}
G={}
for line in lines(folder/'recursive-dependencies.tsv')[1:]:
    x,o,k,t,b,u,p=line.split('\t')
    assert x not in G and u==p=='false'
    G[x]=(o,k,[e for e in t.split(',')+b.split(',') if e])
roots=set()
for line in lines(folder/'actual-owner-inventory.tsv')[1:]:
    o,x,k,u,p=line.split('\t')
    assert o in units and x not in roots and k!='axiom' and (o,k)==G[x][:2] and u==p=='false'
    roots.add(x)
assert {x for x,v in G.items() if v[0] in units}==roots
assert {x for x,v in G.items() if v[1]=='axiom'}==allowed
assert info['findings']==0 and info['recursive_constants']==len(G)
assert info['project_declarations']==len(roots)
def bfs(names):
    prev=dict.fromkeys(names)
    q=deque(names)
    while q:
        x=q.popleft()
        for y in G[x][2]:
            if y not in prev:prev[y]=x;q.append(y)
    return prev
assert bfs(sorted(roots)).keys()==G.keys()
def resolve(s):
    if s in roots:return s
    names=[x for x in roots if x.endswith('.'+s)]
    assert len(names)==1,(s,names)
    return names[0]
paths={}
def check(name,dependencies):
    x=resolve(name);B=bfs([x]);found={}
    for y in dependencies.split():
        z=resolve(y)
        assert z in B,(name,z)
        path=[]
        while z:path.append(z);z=B[z]
        found[y]=path[::-1]
    paths[x]=dict(constants=len(B),axioms=sorted(allowed.intersection(B)),dependencies=found)
check('Layers.approved_sampler','Exact.simple_count Exact.one_fault Sampler.quota Sampler.rate Sampler.reps Sampler.size')
check('VertexLower.competition_obstruction','VertexLower.large_instance VertexLower.ratio')
check('LightEFTSpanners.approved_ten','NativeWeighted.exists_native_paper_sqrt CorrectedLowCompetition.corrected_theorem10_lower_every_order')
check('Sampler.sampler_theorem13','Sampler.return_real Layers.represent Layers.two_budgets Sampler.clipped_polynomial Sampler.polynomial Sampler.prepare_spec Sampler.all_tapes Sampler.trace_spec Sampler.query_cost Tariff.table_bound Rows.testId_spec Sampler.budget_poly Sampler.dimensions Sampler.confidence Sampler.adaptive Sampler.fresh Sampler.choose_spec Sampler.vote_iff Sampler.decide_step Sampler.necessary CorrectedSampling.fault_avoidance Sampler.batch_bound CorrectedSampling.indicator_sample_tail Sampler.fair_bound Sampler.unpack_spec Sampler.select_ids Fair.toss_simulates Fair.rejection_bound Sampler.result Sampler.History.span Sampler.History.growth Sampler.gain Sampler.fresh_weight Sampler.cap Layers.charge Ports.prepare_spec Tariff.build_spec Tariff.project_spec Tariff.clip_spec Rows.clipped_spec Clip.lift')
check('Sharp.theorem13','Sampler.return_real Layers.represent Layers.two_budgets Sharp.clipped_polynomial Sharp.polynomial Exact.prepare_spec Sampler.all_tapes Sampler.trace_spec Sampler.query_cost Tariff.table_bound Rows.testId_spec Sampler.budget_poly Sampler.dimensions Sampler.confidence Sampler.adaptive Sampler.fresh Sampler.choose_spec Sampler.vote_iff Sampler.decide_step Sampler.necessary CorrectedSampling.fault_avoidance Sampler.batch_bound CorrectedSampling.indicator_sample_tail Sampler.fair_bound Sampler.unpack_spec Sampler.select_ids Fair.toss_simulates Fair.rejection_bound Sampler.result Sampler.History.span Sampler.History.growth Sampler.gain Sampler.fresh_weight Sampler.cap Layers.charge Exact.sharp_seed Exact.sharpen Exact.grid_bound Exact.integral Exact.gap Exact.seed_preserves Exact.pruned_spec Exact.reduce_spec Exact.makeRows_spec Exact.width_bound Exact.tiny_width Exact.bound Exact.all_components Exact.full_pack Pack.allocate_spec Pack.Meter.packed_spec Ports.lift_walk Ports.projected Tariff.project_spec Tariff.clip_spec Rows.clipped_spec Clip.lift')
check('Exact.vote_component','Sampler.vote_iff Exact.same_test Exact.localize')
check('Exact.tree_spans','Exact.localize')
check('Exact.allocated_price','Exact.fits_price Exact.bits_room Tariff.room')
check('Exact.active_accuracy','Exact.prepare_spec Exact.simultaneous Exact.every_test Sampler.fresh Sampler.batch_bound Sampler.fair_bound Sampler.execute Sampler.choose Sampler.unpack_spec')
check('Exact.simple_count','Sampler.reps Sampler.size')
check('Exact.one_fault','Sampler.rate Sampler.divisor Fair.toss Fair.width_eq')

check('Sampler.qualified_bound','Sampler.one_host Sampler.gain Sampler.cap')
check('Sampler.simultaneous','Sampler.suppressed Sampler.every')
check('Sampler.vote_range','Sampler.suppressed CorrectedSampling.fault_power_lower')
check('Sampler.log_schedule','Sampler.ideal_failure Sampler.adaptive Sampler.result')
check('Sampler.competition','Layers.two_budgets Sampler.quota Sampler.divisor')
for x,exclusions in [('Sharp.theorem13','Sampler.sampler_theorem13 Sampler.prepare Sampler.prepare_spec Ports.prepare_spec Tariff.build_spec Layers.multigraph_theorem13 Layers.polynomial_job Layers.job Rows.loop Layers.run Layers.sound Layers.light Tariff.measuredJob Tariff.measured_theorem13'),('Sampler.sampler_theorem13','Layers.multigraph_theorem13 Layers.polynomial_job Layers.job Rows.loop Layers.run Layers.sound Layers.light Tariff.measuredJob Tariff.measured_theorem13'),('LightEFTSpanners.approved_ten','CorrectedLowCompetition.theorem10_all_epsilon')]:
    proof=bfs([resolve(x)])
    for y in exclusions.split():assert resolve(y) not in proof,(x,y)
    paths[resolve(x)]['excluded']=exclusions.split()
check('Tariff.measured_theorem13','Layers.multigraph_theorem13 Tariff.measuredJob_spec Tariff.measuredActive_spec Tariff.initial_bound Tariff.order_spec Tariff.sort_spec Tariff.project_spec Tariff.pull_spec Tariff.key_count Tariff.build_spec Tariff.dedup_spec Tariff.row_spec Tariff.lookup_spec Tariff.loop_spec Tariff.pass_spec Tariff.table_bound Tariff.table_spec Tariff.entry_spec Tariff.sweep_spec')
check('Tariff.measured_polynomial','Layers.polynomial_clipped_job Tariff.measuredClip_spec Tariff.clip_bound Tariff.clip_spec Tariff.tally_spec Tariff.measuredJob_spec')
check('Tariff.prices_fit','Ports.price_bits Tariff.workspace Raw.Binary.width_polynomial')
check('Tariff.clip_space','Meter.input')
check('Tariff.filter_spec','Tariff.adjScan_spec Layers.keysOf')
check('Tariff.mergeRun_spec','Tariff.mergeRun')
check('Layers.multigraph_theorem13','Layers.polynomial_job Layers.represent Layers.transfer Raw.Binary.girth_antitone CorrectedIntro.extremal_envelope Layers.two_budgets')
check('Layers.polynomial_clipped_job','Rows.clipped_spec Clip.drop_min Clip.swap Clip.lift Layers.polynomial_job')
check('Layers.polynomial_job','Rows.full_cost Rows.sorted_spec Rows.loop_spec Rows.testId_spec Raw.Binary.short_spec Rows.project_walk Rows.lift_walk Layers.load Layers.sound Layers.light Layers.component_charge NativeWeighted.native_component_extremal NativeWeighted.exists_native_seed_prune Ports.encode_spec Ports.prepare_spec Ports.up_preserves Ports.projected Ports.width_bound Meter.extra_poly Meter.front_poly SeedMatrix.Meter.machine_spec Pack.produce_spec')
with (root/'claims.tsv').open() as t:
    rows=list(csv.reader(t,delimiter='\t'))[1:]
assert len(rows)==40 and {r[0] for r in rows}=={str(i) for i in range(1,38)}|{'A1','A2','A3'}
refs=0
for row in rows:
    assert len(row)==7
    for item in row[6].split(" | "):
        if not item:continue
        owner,name=item.split(" -> ")
        assert name in roots and G[name][0]==owner,(row[0],owner,name)
        refs+=1
(folder/'paths.json').write_text(json.dumps(paths,indent=2)+'\n')
print('Checked',len(rows),'claim entries,',refs,'declaration references and',
      sum(len(d['dependencies']) for d in paths.values()),'selected paths')
print(info)
