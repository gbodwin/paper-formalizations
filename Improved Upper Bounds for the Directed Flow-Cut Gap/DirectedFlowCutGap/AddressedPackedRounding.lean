import DirectedFlowCutGap.AddressedPackedDispatch
import DirectedFlowCutGap.AddressedPackedMask
import DirectedFlowCutGap.GuardedFuelFreeRounding

/-! The existing hard rounding entry now prepares, runs, and reads its mask
through the addressed heap. The comparison preserves the mask and unread
tape, including rejection of a short random tape. -/
namespace DirectedFlowCutGap.AddressedPackedRounding

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Represents ExtentWithin)
open RetainedGridState (PairFlags Flags)
open RawGraphControllerProgram (program instructionBound)
open AddressedCachedRunBudget (physicalLimit paidLimit)
open AddressedPackedStateImport (load loadedRecords loadedExtent importBudget)
open AddressedPackedDispatch (executeLoaded extentAfter)
open PhysicalIntegerRounding (boundaryWords fromWord Result)
open PhysicalCoverAccess (Read)

private theorem loaded {n L H B : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    {made : Machine 26704 × ℕ} (ran : load packed = some made) :
    Represents made.1 packed ∧ ExtentWithin made.1 (loadedExtent packed.heap.length) := by
  obtain ⟨actual,checked,related,extent,_,_⟩ := AddressedPackedStateImport.load_spec packed data.bounded data.quiet
  have same := Option.some.inj (checked.symm.trans ran)
  subst made
  exact ⟨related,extent⟩

private def decoded {n : ℕ} (started : ℕ) (result : Option (Machine 26704) × ℕ) :
    Read (Flags n × Bits) :=
  match result.1 with
  | none => (none,started+result.2+8)
  | some last =>
      let found := AddressedPackedMask.read n last
      (found.1,started+result.2+found.2+8)

def runPrepared {n L H B : ℕ} {adj : PairFlags n} {trials : Bits} (packed : BitState 26704)
    (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed) (positive : 0<L) :
    Read (Flags n × Bits) :=
  match ran : load packed with
  | none => (none,8)
  | some built =>
    let evidence := loaded data ran
    decoded built.2 (executeLoaded data positive built.1 evidence.1 evidence.2)

def budget (n H B cells steps : ℕ) : ℕ :=
  let P := loadedRecords cells B
  let E := loadedExtent cells
  let physical := physicalLimit H B P E steps
  let extent := extentAfter H E steps
  importBudget cells B+(paidLimit 26704 H B P E steps+8*(steps+1)+8)+
    AddressedPackedMask.budget n physical extent (B+steps)+8

private def referenceRead {n : ℕ} (legacy : Option (BitState 26704 × ℕ)) : Option (Flags n × Bits) :=
  legacy.bind fun out =>
    ((PhysicalCoverAccess.readWord out.1.heap out.1.registers.d).1).map fun bits => (fromWord n bits,out.1.source)

private theorem reference_mask {n L H B : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    (positive : 0<L) {logical : BitState 26704} {paid : ℕ}
    (actual : GuardedReferenceExecution.execute program (instructionBound n L H trials+1) packed 0 = some (logical,paid)) :
    ∃ bits, PhysicalCoverReader.readWord (eraseState logical).heap (eraseState logical).registers.d = some bits ∧
      bits.length = n := by
  let E := CandidateEnumeration.make n L
  have correct := RawGraphControllerProgram.guarded_cut positive E.nodes.enumeration E.network.enumeration
    packed data.bounded data.entry data.quiet data.dense data.graph data.trials
  split at correct
  · have impossible := (correct _ _).symm.trans actual
    cases impossible
  · obtain ⟨out,fee,ran,mask,_,_,_,_,_⟩ := correct
    have same : out = logical := congrArg Prod.fst (Option.some.inj (ran.symm.trans actual))
    subst logical
    exact ⟨_,mask,Vector.length_toList⟩

attribute [local irreducible] RawGraphControllerProgram.program RawGraphControllerProgram.instructionBound
  AddressedPackedStateImport.importBudget AddressedPackedStateImport.loadedRecords AddressedPackedStateImport.loadedExtent in
set_option maxHeartbeats 1250000 in
theorem prepared_spec {n L H B : ℕ} {adj : PairFlags n} {trials : Bits} (packed : BitState 26704)
    (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed) (positive : 0<L) :
    let fuel := instructionBound n L H trials
    let legacy := GuardedReferenceExecution.execute program (fuel+1) packed 0
    (runPrepared packed data positive).1 = referenceRead legacy ∧
      (runPrepared packed data positive).2 ≤ budget n H B packed.heap.length fuel := by
  dsimp only
  let fuel := instructionBound n L H trials
  let legacy := GuardedReferenceExecution.execute program (fuel+1) packed 0
  let P := loadedRecords packed.heap.length B
  let E := loadedExtent packed.heap.length
  let W := importBudget packed.heap.length B
  obtain ⟨built,ran,related,extent,space,prepPaid⟩ :=
    AddressedPackedStateImport.load_spec packed data.bounded data.quiet
  let evidence := loaded data ran
  let execution := executeLoaded data positive built.1 evidence.1 evidence.2
  obtain ⟨last,logical,represented,bounded,projected,same,stateFee,physical,pointer⟩ :=
    AddressedPackedDispatch.executeLoaded_spec data positive built.1 evidence.1 evidence.2
  have executed : runPrepared packed data positive = decoded built.2 execution := by
    unfold runPrepared
    split
    · rename_i h
      rw [ran] at h
      cases h
    · rename_i actual h
      have equal := Option.some.inj (h.symm.trans ran)
      subst actual
      rfl
  have fee : execution.2 ≤ paidLimit 26704 H B P E fuel+8*(fuel+1)+8 := by
    have raised : paidLimit 26704 H B built.1.physical.records E fuel ≤ paidLimit 26704 H B P E fuel :=
      AddressedCachedRunBudget.paidLimit_mono le_rfl le_rfl space le_rfl le_rfl
    exact stateFee.trans (Nat.add_le_add_right (Nat.add_le_add_right raised _) _)
  change execution.1 = (if legacy.isSome then some last else none) at projected
  change legacy.map Prod.fst = (if execution.1.isSome then some logical else none) at same
  rw [executed]
  change (decoded built.2 execution).1 = referenceRead legacy ∧
    (decoded built.2 execution).2 ≤ budget n H B packed.heap.length fuel
  cases prior : legacy with
  | none =>
    have absent : execution.1 = none := by simpa only [prior,Option.isSome_none,Bool.false_eq_true,ite_false] using projected
    simp only [decoded,absent,referenceRead,Option.bind_none,true_and]
    unfold budget
    exact Nat.add_le_add_right ((Nat.add_le_add prepPaid fee).trans (Nat.le_add_right _ _)) 8
  | some previous =>
    obtain ⟨out,paid⟩ := previous
    have found : execution.1 = some last := by
      simpa only [prior,Option.isSome_some,ite_true] using projected
    have equals : out = logical := by
      rw [prior,found] at same
      exact Option.some.inj same
    subst out
    obtain ⟨bits,mask,length⟩ := reference_mask data positive prior
    have after : last.physical.records ≤ physicalLimit H B P E fuel :=
      physical.trans (AddressedCachedRunBudget.physicalLimit_mono le_rfl le_rfl space le_rfl le_rfl)
    obtain ⟨output,maskFee⟩ := AddressedPackedMask.read_spec represented bounded pointer after mask length
    have stored := (PhysicalCoverAccess.readWord_value logical.heap logical.registers.d).trans mask
    constructor
    · simp only [decoded,found,output,referenceRead,Option.bind_some,stored,Option.map_some]
    · simp only [decoded,found]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prepPaid fee) maskFee) 8

def hard {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (positive : 0<L) (tape : Bits) : Read (Flags n × Bits) :=
  let words := boundaryWords n L T
  let packed := RawGraphInputStore.prepare (GraphRelaxationRefinement.matrix adj)
    words.dimension words.level words.trials tape
  let answer := runPrepared packed.1 (GuardedFuelFreeRounding.packed_input adj L T tape) positive
  (answer.1,words.paid+packed.2+answer.2+8)

private theorem reference_projection (n : ℕ) (sourceFee controlFee : ℕ)
    (legacy : Option (BitState 26704 × ℕ)) :
    referenceRead (n:=n) legacy =
      (legacy.bind (fun (out,paid) => do
        let seen := PhysicalCoverAccess.readWord out.heap out.registers.d
        let bits ← seen.1
        pure (⟨fromWord n bits,out.source,sourceFee+paid+seen.2+controlFee+
          PhysicalIntegerRounding.maskCopyCharge n bits.length⟩ : Result n))).map
      Result.observe := by
  cases legacy with
  | none => rfl
  | some out =>
    obtain ⟨state,paid⟩ := out
    simp only [referenceRead,Option.bind_some]
    let seen := PhysicalCoverAccess.readWord state.heap state.registers.d
    change seen.1.map (fun bits => (fromWord n bits,state.source)) = (seen.1.bind (fun bits =>
      some (⟨fromWord n bits,state.source,sourceFee+paid+seen.2+controlFee+
        PhysicalIntegerRounding.maskCopyCharge n bits.length⟩ : Result n))).map Result.observe
    cases seen.1 <;> rfl

attribute [local irreducible] RawGraphControllerProgram.program RawGraphControllerProgram.instructionBound
  GuardedReferenceExecution.execute RawGraphInputStore.prepare PhysicalCoverAccess.readWord
  GuardedFuelFreeRounding.hard PhysicalIntegerRounding.hardRun in
set_option maxHeartbeats 1000000 in
theorem hard_value {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (positive : 0<L) (tape : Bits) :
    (hard T adj L positive tape).1 = (GuardedFuelFreeRounding.hard T adj L positive tape).1.map Result.observe := by
  let words := boundaryWords n L T
  let packed := RawGraphInputStore.prepare (GraphRelaxationRefinement.matrix adj)
    words.dimension words.level words.trials tape
  let data := GuardedFuelFreeRounding.packed_input adj L T tape
  let fuel := instructionBound n L (OriginalGraphCostEnvelope.preparedCells n L T+1) T.bits
  let reference := GuardedReferenceExecution.execute program (fuel+1) packed.1 0
  have cap : RawGraphInputStore.cells (GraphRelaxationRefinement.matrix adj) words.dimension words.level words.trials =
      OriginalGraphCostEnvelope.preparedCells n L T := by
    simp only [words,PhysicalIntegerRounding.boundary_dimension,PhysicalIntegerRounding.boundary_level,
      PhysicalIntegerRounding.boundary_trials]
    exact OriginalGraphCostEnvelope.preparedCells_eq adj L T
  have result : (runPrepared packed.1 data positive).1 = referenceRead reference :=
    (prepared_spec packed.1 data positive).1
  let formerFuel := instructionBound n L (RawGraphInputStore.cells (GraphRelaxationRefinement.matrix adj)
    words.dimension words.level words.trials+1) words.trials
  let prior := GuardedReferenceExecution.execute program (formerFuel+1) packed.1 0
  have sameFuel : formerFuel = fuel := by
    unfold formerFuel fuel
    rw [cap,show words.trials = T.bits from PhysicalIntegerRounding.boundary_trials n L T]
  have sameProgram : prior = reference := by unfold prior reference; rw [sameFuel]
  have oldView : (PhysicalIntegerRounding.hardRun T adj L tape).map Result.observe = referenceRead prior := by
    rw [PhysicalIntegerRounding.hardRun_reference]
    exact (reference_projection n packed.2 words.paid prior).symm
  change (runPrepared packed.1 data positive).1 = _
  rw [result,GuardedFuelFreeRounding.hard_value,oldView,sameProgram]

end DirectedFlowCutGap.AddressedPackedRounding
