import Lean.Util.FoldConsts
import Approved
import DynamicSpanners.Snapshots
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut checked : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := modules[idx.toNat]? | continue
    unless (m == `DynamicSpanners.Metric || m == `DynamicSpanners.Prefix || m == `DynamicSpanners.Residual || m == `DynamicSpanners.Cluster || m == `DynamicSpanners.Partial || m == `DynamicSpanners.Groups || m == `DynamicSpanners.Refresh || m == `DynamicSpanners.Cascade || m == `DynamicSpanners.Sampling || m == `DynamicSpanners.Stream || m == `DynamicSpanners.Three || m == `DynamicSpanners.Results || m == `DynamicSpanners.Threshold || m == `DynamicSpanners.Buffered.Queue || m == `DynamicSpanners.Locality || m == `DynamicSpanners.Buffered.Shared || m == `DynamicSpanners.Buffered.Copies || m == `RegroupRows || m == `RegroupChain || m == `RegroupLayout || m == `RegroupDelta || m == `RegroupScale || m == `RegroupSampling || m == `RegroupService || m == `Regroup || m == `HandoffSlot || m == `HandoffLine || m == `HandoffMaster || m == `HandoffPool || m == `HandoffScript || m == `HandoffIndex || m == `HandoffWorker || m == `HandoffDispatch || m == `HandoffClock || m == `HandoffReplay || m == `HandoffCursor || m == `HandoffEngine || m == `HandoffSystem || m == `Handoff || m == `BanksRows || m == `BanksIndex || m == `BanksService || m == `BanksProbe || m == `DynamicSpanners.PrefixOps || m == `BanksMaster || m == `DynamicSpanners.Buffered.Patch || m == `DynamicSpanners.Buffered.Service || m == `DynamicSpanners.Phase || m == `DynamicSpanners.Buffered.Rotation || m == `BanksTransfer || m == `BanksCost || m == `BanksMachine || m == `BanksView || m == `BanksChance || m == `BanksQueue || m == `BanksScale || m == `Banks || m == `DynamicSpanners.Records || m == `DynamicSpanners.PairIndex || m == `DynamicSpanners.Edits.Moving || m == `DynamicSpanners.Edits.Five || m == `DynamicSpanners.Edits.Lift || m == `DynamicSpanners.Edits.Output || m == `DynamicSpanners.Edits.Ledger || m == `DynamicSpanners.Edits.Account || m == `EventRows || m == `EventRoute || m == `EventBatch || m == `EventDrive || m == `EventIndex || m == `EventCache || m == `EventBudget || m == `EventSpanners || m == `DynamicSpanners.Spokes || m == `SharpIncidence || m == `SharpGroups || m == `SharpDense || m == `SharpBalance || m == `SharpExcess || m == `SharpClaims || m == `SharpThreshold || m == `SharpSpanners || m == `SharpScan || m == `checks.Printed || m == `SharpWidth || m == `SharpFinal || m == `DynamicSpanners.Obstruction || m == `RestoreQuota || m == `RestoreResidual || m == `RestoreWindows || m == `RestoreWitness || m == `RestoreColors || m == `RestoreLocal || m == `RestoreRun || m == `RestoreBill || m == `RestoreChance || m == `RestoreScale || m == `Restore || m == `AlignThree || m == `AlignTable || m == `AlignBill || m == `AlignChance || m == `AlignScale || m == `AlignBalance || m == `AlignDirect || m == `AlignPairs || m == `AlignAppendix || m == `AlignBurst || m == `Align || m == `DegreeRows || m == `DegreePay || m == `DegreeView || m == `DegreeCoverage || m == `DegreeBudget || m == `DegreeSuccess || m == `DegreeEpoch || m == `Approved || m == `DynamicSpanners.Bernoulli || m == `DynamicSpanners.Hitting || m == `DynamicSpanners.Snapshots) do continue
    if !checked.contains m then checked := checked.push m
    count := count + 1
    for ax in (← Lean.collectAxioms n) do
      unless allowed.contains ax do throwError "bad dependency {ax} in {n}"
  unless count > 0 && checked.size == 118 && !checked.contains `Approved && modules.contains `Approved && !checked.contains `Align && modules.contains `Align do throwError "no declarations"
  logInfo m!"Checked {count} declarations in {checked}, allowed {allowed}"

/- Direct dependency traversal, independent of the collectAxioms extension cache. -/
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending : List Name := []
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := modules[idx.toNat]? | continue
    if (m == `DynamicSpanners.Metric || m == `DynamicSpanners.Prefix || m == `DynamicSpanners.Residual || m == `DynamicSpanners.Cluster || m == `DynamicSpanners.Partial || m == `DynamicSpanners.Groups || m == `DynamicSpanners.Refresh || m == `DynamicSpanners.Cascade || m == `DynamicSpanners.Sampling || m == `DynamicSpanners.Stream || m == `DynamicSpanners.Three || m == `DynamicSpanners.Results || m == `DynamicSpanners.Threshold || m == `DynamicSpanners.Buffered.Queue || m == `DynamicSpanners.Locality || m == `DynamicSpanners.Buffered.Shared || m == `DynamicSpanners.Buffered.Copies || m == `RegroupRows || m == `RegroupChain || m == `RegroupLayout || m == `RegroupDelta || m == `RegroupScale || m == `RegroupSampling || m == `RegroupService || m == `Regroup || m == `HandoffSlot || m == `HandoffLine || m == `HandoffMaster || m == `HandoffPool || m == `HandoffScript || m == `HandoffIndex || m == `HandoffWorker || m == `HandoffDispatch || m == `HandoffClock || m == `HandoffReplay || m == `HandoffCursor || m == `HandoffEngine || m == `HandoffSystem || m == `Handoff || m == `BanksRows || m == `BanksIndex || m == `BanksService || m == `BanksProbe || m == `DynamicSpanners.PrefixOps || m == `BanksMaster || m == `DynamicSpanners.Buffered.Patch || m == `DynamicSpanners.Buffered.Service || m == `DynamicSpanners.Phase || m == `DynamicSpanners.Buffered.Rotation || m == `BanksTransfer || m == `BanksCost || m == `BanksMachine || m == `BanksView || m == `BanksChance || m == `BanksQueue || m == `BanksScale || m == `Banks || m == `DynamicSpanners.Records || m == `DynamicSpanners.PairIndex || m == `DynamicSpanners.Edits.Moving || m == `DynamicSpanners.Edits.Five || m == `DynamicSpanners.Edits.Lift || m == `DynamicSpanners.Edits.Output || m == `DynamicSpanners.Edits.Ledger || m == `DynamicSpanners.Edits.Account || m == `EventRows || m == `EventRoute || m == `EventBatch || m == `EventDrive || m == `EventIndex || m == `EventCache || m == `EventBudget || m == `EventSpanners || m == `DynamicSpanners.Spokes || m == `SharpIncidence || m == `SharpGroups || m == `SharpDense || m == `SharpBalance || m == `SharpExcess || m == `SharpClaims || m == `SharpThreshold || m == `SharpSpanners || m == `SharpScan || m == `checks.Printed || m == `SharpWidth || m == `SharpFinal || m == `DynamicSpanners.Obstruction || m == `RestoreQuota || m == `RestoreResidual || m == `RestoreWindows || m == `RestoreWitness || m == `RestoreColors || m == `RestoreLocal || m == `RestoreRun || m == `RestoreBill || m == `RestoreChance || m == `RestoreScale || m == `Restore || m == `AlignThree || m == `AlignTable || m == `AlignBill || m == `AlignChance || m == `AlignScale || m == `AlignBalance || m == `AlignDirect || m == `AlignPairs || m == `AlignAppendix || m == `AlignBurst || m == `Align || m == `DegreeRows || m == `DegreePay || m == `DegreeView || m == `DegreeCoverage || m == `DegreeBudget || m == `DegreeSuccess || m == `DegreeEpoch || m == `Approved || m == `DynamicSpanners.Bernoulli || m == `DynamicSpanners.Hitting || m == `DynamicSpanners.Snapshots) then
      if ci.isUnsafe || ci.isPartial then
        unless !ci.isUnsafe && ci.isPartial && name.toString.endsWith "._unsafe_rec" do
          throwError "unrecognized non-kernel declaration {name} {ci.isUnsafe} {ci.isPartial} {name.toString.endsWith "._unsafe_rec"}"
        logInfo m!"auxiliary {name}"
      else pending := name :: pending
  let roots := pending.length
  if roots == 0 then throwError "no roots"
  let mut checked : NameSet := {}
  let mut foundational : NameSet := {}
  let mut count : Nat := 0
  repeat
    let n :: rest := pending | break
    pending := rest
    if checked.contains n then continue
    checked := checked.insert n
    count := count + 1
    let some c := env.checked.get.find? n | throwError "missing constant {n}"
    if c.isUnsafe || c.isPartial then throwError "unreplayed dependency {n}"
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "unexpected assumption {n}"
      foundational := foundational.insert n
    pending := c.getUsedConstantsAsSet.toList ++ pending
  logInfo m!"Direct closure: {roots} roots, {count} visited, foundations {foundational.toList}"

#print axioms DynamicSpanners.Align.free
#print axioms DynamicSpanners.Align.least
#print axioms DynamicSpanners.Align.agrees
#print axioms DynamicSpanners.Align.rewrite_ok
#print axioms DynamicSpanners.Align.runMap_eq
#print axioms DynamicSpanners.Align.read_pair
#print axioms DynamicSpanners.Align.payMap
#print axioms DynamicSpanners.Align.lemma31
#print axioms DynamicSpanners.Align.Burst.burst
#print axioms DynamicSpanners.Align.three
#print axioms DynamicSpanners.Align.bound
#print axioms DynamicSpanners.Align.post_ok
#print axioms DynamicSpanners.Align.still
#print axioms DynamicSpanners.Align.patch3_ok
#print axioms DynamicSpanners.Align.index3_ok
#print axioms DynamicSpanners.Align.reply_eq
#print axioms DynamicSpanners.Align.charged3
#print axioms DynamicSpanners.Align.step
#print axioms DynamicSpanners.Align.point3
#print axioms DynamicSpanners.Align.observed
#print axioms DynamicSpanners.Align.lemma41
#print axioms DynamicSpanners.Align.printed41
#print axioms DynamicSpanners.Align.finish3
#print axioms DynamicSpanners.Align.radius_ok
#print axioms DynamicSpanners.Align.size41
#print axioms DynamicSpanners.Align.short3
#print axioms DynamicSpanners.Align.size45
#print axioms DynamicSpanners.Align.short5
#print axioms DynamicSpanners.Align.direct42
#print axioms DynamicSpanners.Align.direct45
#print axioms DynamicSpanners.Restore.lemma43
#print axioms DynamicSpanners.Restore.lemma36
#print axioms DynamicSpanners.Events.theorem42
#print axioms DynamicSpanners.Regroup.Link.Cycle.grouped44
#print axioms DynamicSpanners.Regroup.Link.Cycle.grouped45
#print axioms DynamicSpanners.matching_obstruction
#print axioms DynamicSpanners.Sharp.failure43
#print axioms DynamicSpanners.Sharp.failure44
#print axioms DynamicSpanners.Sharp.Last.failure45
#check @DynamicSpanners.Align.lemma31
#check @DynamicSpanners.Align.Burst.burst
#check @DynamicSpanners.Align.Pass
#check @DynamicSpanners.Align.limit3
#check @DynamicSpanners.Align.lemma41
#check @DynamicSpanners.Align.printed41
#check @DynamicSpanners.Align.direct42
#check @DynamicSpanners.Restore.lemma43
#check @DynamicSpanners.Align.direct45
#check @DynamicSpanners.Events.theorem42
#check @DynamicSpanners.Regroup.Link.Cycle.grouped44
#check @DynamicSpanners.Regroup.Link.Cycle.grouped45
#print axioms DynamicSpanners.Density.pay_step
#check @DynamicSpanners.Density.pay_step
#print axioms DynamicSpanners.Density.reserve_ok
#check @DynamicSpanners.Density.reserve_ok
#print axioms DynamicSpanners.Density.both
#check @DynamicSpanners.Density.both
#print axioms DynamicSpanners.Density.size_ok
#check @DynamicSpanners.Density.size_ok
#print axioms DynamicSpanners.Density.local_cost
#check @DynamicSpanners.Density.local_cost
#print axioms DynamicSpanners.Density.simultaneous
#check @DynamicSpanners.Density.simultaneous
#print axioms DynamicSpanners.Density.suffix_step
#check @DynamicSpanners.Density.suffix_step
#print axioms DynamicSpanners.Density.drain_suffix
#check @DynamicSpanners.Density.drain_suffix
#print axioms DynamicSpanners.Bernoulli.lemma23
#check @DynamicSpanners.Bernoulli.lemma23
#print axioms DynamicSpanners.Bernoulli.snapshots
#check @DynamicSpanners.Bernoulli.snapshots
