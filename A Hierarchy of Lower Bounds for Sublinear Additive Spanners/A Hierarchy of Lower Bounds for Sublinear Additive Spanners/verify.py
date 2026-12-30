import os,pathlib,subprocess,time,resource,re,hashlib,concurrent.futures,tempfile,sys
from pathlib import Path
assert __debug__
if sys.argv[1:] not in ([],['--joint'],['--ci']):
 raise SystemExit('usage: verify.py [--joint | --ci]')
combined=len(sys.argv)>1
os.chdir(Path(__file__).resolve().parent)
start=time.monotonic()
env=os.environ.copy()
out=Path(tempfile.mkdtemp()).resolve()
env.pop("LEAN_PATH",None)
project=Path('..').resolve()
if '--ci' in sys.argv:
 for signature in ['lake-manifest.json','lean-toolchain']:
  assert (project/signature).read_bytes()==(project.parent/signature).read_bytes()
 project=project.parent
path=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=project,env=env,text=True)
env['LEAN_PATH']=os.pathsep.join([str(out)]+[str(Path(project,v).resolve()) for v in path.strip().split(os.pathsep) if v and Path(project,v).resolve()!=Path(project,'.lake/build/lib/lean').resolve()])
assert not list(out.rglob('*.olean'))
env['LEAN_NUM_THREADS']='2'
(out/'Hierarchy').mkdir()
def run(*a):
 t=time.monotonic()
 p=subprocess.run(a,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 print(' '.join(map(str,a)).replace(str(out),'BUILD'),round(time.monotonic()-t,2),p.returncode,p.stdout,flush=True)
 p.check_returncode()
 return p.stdout
assert run('lean','--githash').strip()=='293d5d0c0c3f3dded4688b3ccd6a33939ac5102b'
checker=Path(subprocess.check_output(['lean','--print-prefix'],env=env,text=True).strip())/'bin'/'leanchecker'
assert checker.is_file()
flags=['lean','-DwarningAsError=true','-DautoImplicit=false']
files={str(p.with_suffix('')).replace('/','.'):p for p in Path('.').rglob('*.lean') if p.name not in ('AuditRC.lean', 'AuditSupplement.lean', 'AuditPlateau.lean', 'AuditOriginal.lean', 'AuditProduct.lean','AuditPorts.lean','AuditUnequal.lean','AuditFamily46.lean','AuditTower.lean','AuditCylinder.lean','AuditBiclique.lean','AuditRestricted.lean','AuditScale53.lean','AuditGirth56.lean','AuditOrders58.lean','AuditCritical59.lean','AuditLoss22.lean','AuditCounts27.lean','AuditDistance.lean','AuditWeights.lean','AuditPreview30.lean','AuditRounded.lean','AuditDiameter.lean','AuditSpheres.lean','AuditCover.lean')}
assert len(files)==333
deps={}
for m,p in files.items():
 src=p.read_text()
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|elab|macro)\b|\b(?:exact|by)\?',src),p
 deps[m]={v for v in re.findall(r'^import\s+([\w.]+)',src,re.M) if v in files}
 print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
def compile(m):
 p=files[m]
 run(*flags,'-o',out/p.with_suffix('.olean'),p)
with concurrent.futures.ThreadPoolExecutor(3) as pool:
 done=set();r={}
 while len(done)<len(files):
  for m in sorted(set(files)-done-r.keys()):
   if deps[m]<=done:r[m]=pool.submit(compile,m)
  assert r,'cycle'
  finished,_=concurrent.futures.wait(list(r.values()),return_when=concurrent.futures.FIRST_COMPLETED)
  for m in list(r):
   if r[m] in finished:r.pop(m).result();done.add(m)
print('STRICT PASS',len(done),round(time.monotonic()-start,2),flush=True)
assert 'Recursive audit passed' in run(*flags,'AuditRC.lean')
if not combined:assert 'replaying HierarchyRC with --fresh' in run(checker,'--fresh','-v','HierarchyRC')
assert 'Recursive audit passed' in run(*flags,'AuditSupplement.lean')
if not combined:assert 'replaying Terminals56 with --fresh' in run(checker,'--fresh','-v','Terminals56')
assert 'Recursive audit passed' in run(*flags,'AuditPlateau.lean')
if not combined:assert 'replaying Plateau36 with --fresh' in run(checker,'--fresh','-v','Plateau36')
assert 'Recursive audit passed' in run(*flags,'AuditOriginal.lean')
if not combined:assert 'replaying Original46 with --fresh' in run(checker,'--fresh','-v','Original46')
assert 'Recursive audit passed' in run(*flags,'AuditProduct.lean')
if not combined:assert 'replaying ProductRC with --fresh' in run(checker,'--fresh','-v','ProductRC')
assert 'Recursive audit passed' in run(*flags,'AuditPorts.lean')
if not combined:assert 'replaying PortPad with --fresh' in run(checker,'--fresh','-v','PortPad')
assert 'Recursive audit passed' in run(*flags,'AuditUnequal.lean')
if not combined:assert 'replaying UnequalFit with --fresh' in run(checker,'--fresh','-v','UnequalFit')
assert 'Recursive audit passed' in run(*flags,'AuditFamily46.lean')
if not combined:assert 'replaying Full46 with --fresh' in run(checker,'--fresh','-v','Full46')
assert 'Recursive audit passed' in run(*flags,'AuditTower.lean')
if not combined:assert 'replaying Excursion with --fresh' in run(checker,'--fresh','-v','Excursion')
assert 'Recursive audit passed' in run(*flags,'AuditCylinder.lean')
if not combined:assert 'replaying Full62 with --fresh' in run(checker,'--fresh','-v','Full62')
assert 'Recursive audit passed' in run(*flags,'AuditBiclique.lean')
if not combined:assert 'replaying Odd2 with --fresh' in run(checker,'--fresh','-v','Odd2')
assert 'Recursive audit passed' in run(*flags,'AuditRestricted.lean')
if not combined:assert 'replaying Tower5 with --fresh' in run(checker,'--fresh','-v','Tower5')
assert 'Recursive audit passed for 75 declarations' in run(*flags,'AuditScale53.lean')
if not combined:assert 'replaying Main53 with --fresh' in run(checker,'--fresh','-v','Main53')
assert 'Recursive audit passed for 95 declarations' in run(*flags,'AuditGirth56.lean')
if not combined:assert 'replaying Finish56 with --fresh' in run(checker,'--fresh','-v','Finish56')
assert 'Recursive audit passed for 203 declarations' in run(*flags,'AuditOrders58.lean')
if not combined:assert 'replaying Order58 with --fresh' in run(checker,'--fresh','-v','Order58')
assert 'Recursive audit passed for 53 declarations' in run(*flags,'AuditCritical59.lean')
if not combined:assert 'replaying Marked59 with --fresh' in run(checker,'--fresh','-v','Marked59')
assert 'Recursive audit passed for 69 declarations' in run(*flags,'AuditLoss22.lean')
if not combined:assert 'replaying Separation22 with --fresh' in run(checker,'--fresh','-v','Separation22')
assert 'Recursive audit passed for 72 declarations' in run(*flags,'AuditCounts27.lean')
if not combined:assert 'replaying Round21 with --fresh' in run(checker,'--fresh','-v','Round21')
assert 'Recursive audit passed for 48 declarations' in run(*flags,'AuditDistance.lean')
if not combined:assert 'replaying Prescribed with --fresh' in run(checker,'--fresh','-v','Prescribed')
assert 'Recursive audit passed for 98 declarations' in run(*flags,'AuditWeights.lean')
if not combined:assert 'replaying Quant211 with --fresh' in run(checker,'--fresh','-v','Quant211')
assert 'Recursive audit passed for 161 declarations' in run(*flags,'AuditPreview30.lean')
if not combined:assert 'replaying Truncate30 with --fresh' in run(checker,'--fresh','-v','Truncate30')
assert 'Recursive audit passed for 47 declarations' in run(*flags,'AuditRounded.lean')
if not combined:assert 'replaying MixedSteiner with --fresh' in run(checker,'--fresh','-v','MixedSteiner')
assert 'Recursive audit passed for 121 declarations' in run(*flags,'AuditDiameter.lean')
if not combined:assert 'replaying Remark29 with --fresh' in run(checker,'--fresh','-v','Remark29')
assert 'Recursive audit passed for 17 declarations' in run(*flags,'AuditSpheres.lean')
if not combined:assert 'replaying Spheres54 with --fresh' in run(checker,'--fresh','-v','Spheres54')
assert 'Recursive audit passed for 2 declarations' in run(*flags,'AuditCover.lean')
if not combined:assert 'replaying Cover57 with --fresh' in run(checker,'--fresh','-v','Cover57')
joint=out/'Whole.lean'
joint.write_text('import HierarchyRC\nimport Terminals56\nimport Plateau36\nimport Original46\nimport ProductRC\nimport PortPad\nimport UnequalFit\nimport Full46\nimport Excursion\nimport Full62\nimport Odd2\nimport Tower5\nimport Main53\nimport Finish56\nimport Order58\nimport Marked59\nimport Separation22\nimport Round21\nimport Prescribed\nimport Quant211\nimport Truncate30\nimport MixedSteiner\nimport Remark29\nimport Spheres54\nimport Cover57\nimport Lean.Util.CollectAxioms\nopen Lean in\nrun_cmd do\n  let env ← getEnv\n  let modules := env.allImportedModuleNames\n  let project : Array Name := #[`Visits23,`Copies27,`Census27,`Dot21,`Double21,`Vertices27,`Density27,`Round21,`Tips2,`TailGirth,`BudgetTips,`DistanceTips,`Prescribed,`LogChoice,`LogOrder,`LogSize,`Rate211,`Darts211,`Code211,`Decode211,`Steiner211,`Quant211,`Cross44,`Visit44,`Attend44,`Own44,`Balance30,`Draw30,`Window30,`Local30,`Stretch30,`Assemble30,`Truncate30,`Dummies27,`Pad27,`RoundSize,`AllOrders27,`Uniform27,`SparseIntro,`EdgesIntro,`MixedSteiner,`Drift29,`Switch29,`Far29,`Light29,`Stars29,`Midpoints29,`Remark29,`Growing29,`Spheres54,`Cover57,`Accuracy211,`Accuracy36,`Actual56,`Alphabet,`Amplify,`Balance13,`Balanced31,`Base513,`Base57,`Basin,`Both,`Bounds13,`Build13,`Cap,`CapBuy,`CapLong,`CapProfile,`Cells43,`Chain515,`Charge31,`Child59,`Clock58,`Coins,`Colors56,`Common36,`Contract61,`Coordinate62,`Corridor58,`Cost31,`Cover56,`Cut56,`Detour43,`Digits,`Disjoint59,`Endpoints35,`Envelope36,`Equiv59,`Exact35,`Exact62,`Excursion,`Extend22,`Failure,`Finish56,`First36,`Full31,`Full46,`Full62,`Gap45,`Geodesic43,`Geometric36,`Grow53,`Height,`Hierarchy,`Hierarchy.Asymmetric,`Hierarchy.Basic,`Hierarchy.Bernoulli,`Hierarchy.Box,`Hierarchy.Buying,`Hierarchy.Charge,`Hierarchy.Clock,`Hierarchy.Clusters,`Hierarchy.Construct,`Hierarchy.Core,`Hierarchy.Corrections,`Hierarchy.Counts,`Hierarchy.Directed,`Hierarchy.EmuBuild,`Hierarchy.EmuPaths,`Hierarchy.EmuRatio,`Hierarchy.Emulator,`Hierarchy.Epsilon,`Hierarchy.Expansion,`Hierarchy.Extend,`Hierarchy.Family,`Hierarchy.Fidelity,`Hierarchy.Forest,`Hierarchy.Frame,`Hierarchy.FullBudget,`Hierarchy.FullLocal,`Hierarchy.FullScale,`Hierarchy.Geometry,`Hierarchy.GirthPremise,`Hierarchy.Global,`Hierarchy.Hesse,`Hierarchy.HighBase,`Hierarchy.HighCount,`Hierarchy.HighEmulator,`Hierarchy.HighFamily,`Hierarchy.HighOracle,`Hierarchy.HighScale,`Hierarchy.HighSchedule,`Hierarchy.HighSpanner,`Hierarchy.HighTheorem,`Hierarchy.HopBase,`Hierarchy.HopBuild,`Hierarchy.HopCross,`Hierarchy.HopFamily,`Hierarchy.HopLayer,`Hierarchy.HopMetric,`Hierarchy.HopPack,`Hierarchy.HopPad,`Hierarchy.HopScore,`Hierarchy.HopStage,`Hierarchy.HopTheorem,`Hierarchy.Intervals,`Hierarchy.Line,`Hierarchy.LongDistance,`Hierarchy.LongEnds,`Hierarchy.LongRate,`Hierarchy.LongTheorem,`Hierarchy.Margin,`Hierarchy.Mixed,`Hierarchy.MixedUpper,`Hierarchy.NoSmall,`Hierarchy.Packing,`Hierarchy.Padding,`Hierarchy.Paint,`Hierarchy.Paper,`Hierarchy.Peel,`Hierarchy.PowerRatio,`Hierarchy.Product,`Hierarchy.ProductGirth,`Hierarchy.PromotionBuild,`Hierarchy.PromotionChain,`Hierarchy.PromotionCost,`Hierarchy.Prune,`Hierarchy.RandomSpanner,`Hierarchy.Recurrence,`Hierarchy.Reserve,`Hierarchy.Rising,`Hierarchy.Sampling,`Hierarchy.Scale,`Hierarchy.Schedule,`Hierarchy.SharpDistance,`Hierarchy.SharpLocal,`Hierarchy.SharpRate,`Hierarchy.SharpTheorem,`Hierarchy.Shortcut,`Hierarchy.ShortcutCounts,`Hierarchy.Size,`Hierarchy.Stage,`Hierarchy.Stretch,`Hierarchy.StrictBalls,`Hierarchy.StrictValue,`Hierarchy.Sublinear,`Hierarchy.Thin,`Hierarchy.ThinBox,`Hierarchy.Track,`Hierarchy.TwoEnds,`Hierarchy.TwoRegimes,`Hierarchy.UpperTheorem,`Hierarchy.WireGirth,`Hierarchy.Wiring,`HierarchyRC,`Higher36,`Host5,`Improved36,`Independent13,`Information,`Inside58,`Invoice,`Iteration,`Join56,`Joint35,`Label59,`Lanes,`Law31,`Ledger,`Lift43,`Lift58,`Limit2,`Limit53,`Loop56,`Main53,`Marked59,`Masks59,`Minimum56,`Mixed,`Mixed13,`ModCounts,`ModLimit,`Modular21,`Monotone515,`Odd2,`Order2,`Order58,`Orders53,`Original43,`Original46,`OriginalHop,`Owner44,`Packing,`Paired36,`Path58,`Periodic61,`Plateau36,`PortBox,`PortCells,`PortChain,`PortCopy,`PortCount,`PortEmbedding,`PortLeaf,`PortLift,`PortPad,`PortPaths,`PortProduct,`PortProjection,`PortQueries,`PortRail,`PortReverse,`PortTable,`PortTrade,`PortTravel,`Ports,`Position58,`Prefix31,`Preserve5,`Price36,`Private57,`Private59,`Probes36,`ProductRC,`Rail45,`Random515,`RandomLanes,`Rates31,`Rates515,`Remark514,`Removed,`Repeat,`Restricted5,`Retained22,`Review36,`Reweight,`Scale22,`Scales53,`Schedule31,`Select56,`Selective,`Separation22,`Sequence41,`Shortcuts61,`Sides56,`Simultaneous36,`Skeleton,`Slots53,`Source2,`Sparse36,`Stage13,`Stage59,`Stages36,`Stair22,`Stamp58,`Starts,`Stitch31,`Strict31,`Strip,`Substitution43,`Sweep36,`Switch,`System13,`Terminals56,`Through,`Toll,`Tower5,`Traverse,`Two36,`UnequalFit,`UnequalGraph,`UnequalPath,`UnequalPorts,`Uniform36,`Unique41,`Unweighted,`Variable36,`Volume,`Walk13,`Whole36,`Wide,`WireGap,`WireLength]\n  let mut count : Nat := 0\n  let mut found : NameSet := {}\n  for (name, _) in env.constants.toList do\n    let some idx := env.getModuleIdxFor? name | continue\n    let some m := modules[idx.toNat]? | continue\n    unless project.contains m do continue\n    count := count + 1\n    found := found.insert m\n    for a in ← Lean.collectAxioms name do\n      unless #[`propext,`Classical.choice,`Quot.sound].contains a do\n        throwError "Unapproved {a} in {name}"\n  for m in project do\n    unless modules.contains m do throwError "Missing import {m}"\n  unless count == 6563 do throwError "Expected 6563, found {count}"\n  logInfo m!"All together {count} declarations in {found.toList.length} nonempty modules"\n')
assert 'All together 6563 declarations in 330 nonempty modules' in run(*flags,
 '--root='+str(out),'-o',out/'Whole.olean',joint)
if combined:
 assert 'replaying Whole with --fresh' in run(checker,'--fresh','-v','Whole')
s=resource.getrusage(resource.RUSAGE_CHILDREN)
print('PASS wall=%.2f cpu=%.2f peakRSS=%d KiB'%(time.monotonic()-start,s.ru_utime+s.ru_stime,s.ru_maxrss))
