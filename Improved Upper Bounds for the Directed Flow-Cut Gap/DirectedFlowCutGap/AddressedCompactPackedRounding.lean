import DirectedFlowCutGap.AddressedCompactPackedDispatch
import DirectedFlowCutGap.AddressedCompactPackedMask
import DirectedFlowCutGap.AddressedPackedRounding

/-! Run the original graph hard round on the compact addressed heap. The
return value and unread literal tape agree with the earlier addressed run. -/
namespace DirectedFlowCutGap.AddressedCompactPackedRounding

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine)
open AddressedCompactController (Represents)
open RetainedGridState (PairFlags Flags)
open RawGraphControllerProgram (program instructionBound)
open AddressedCompactPackedImport (load loadedRecords loadedExtent startupRecords importBudget)
open AddressedCompactPackedDispatch (executeLoaded)
open AddressedCompactResourcePolynomial (runLimit recordLimit lookupWork runLimit_mono_args recordLimit_mono_args)
open AddressedPackedRounding (referenceRead reference_mask)
open PhysicalIntegerRounding (boundaryWords)
open PhysicalCoverAccess (Read)

private theorem dense_input {n L H B : ℕ} {adj : PairFlags n} {trials : Bits} {packed : BitState 26704}
    (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed) : value packed.next=packed.heap.length := by
  simpa only [eraseState,State.map,List.length_map] using data.dense

private theorem loaded {n L H B : ℕ} {adj : PairFlags n} {trials : Bits}
    {packed : BitState 26704} (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed)
    {actual : Machine 26704 × ℕ} (ran : load packed=some actual) : Represents actual.1 packed := by
  obtain ⟨built,observed,related,_⟩ := AddressedCompactPackedImport.load_spec packed data.bounded data.quiet (dense_input data)
  exact Option.some.inj (observed.symm.trans ran) ▸ related

private def decoded {n : ℕ} (started : ℕ) (result : Option (Machine 26704) × ℕ) : Read (Flags n × Bits) :=
  match result.1 with
  | none => (none,started+result.2+8)
  | some last =>
    let seen := AddressedCompactPackedMask.read n last
    (seen.1,started+result.2+seen.2+8)

def runPrepared {n L H B : ℕ} {adj : PairFlags n} {trials : Bits} (packed : BitState 26704)
    (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed) (positive : 0<L) : Read (Flags n × Bits) :=
  match ran : load packed with
  | none => (none,8)
  | some built => decoded built.2 (executeLoaded data positive built.1 (loaded data ran))

def preparedBudget {R : Type*} [Semiring R] (startup records n H B cells steps : R) : R :=
  let stored := recordLimit records 0 0 1 B cells
  let extent := 3*(cells+1)
  let physical := recordLimit stored 0 extent H B steps
  importBudget startup records cells B+(runLimit 26704 stored 0 extent H B steps+8*(steps+1)+8)+
    AddressedCompactPackedMask.budget n (H+steps) (B+steps) (lookupWork physical 0 (B+steps)+4)+8

def startupCost : ℕ := (AddressedCompactExecution.start (0 : Fin 1) []).2

attribute [local irreducible] RawGraphControllerProgram.program RawGraphControllerProgram.instructionBound
  AddressedCompactPackedImport.importBudget AddressedCompactPackedImport.loadedRecords
  AddressedCompactPackedImport.loadedExtent runLimit recordLimit lookupWork in
set_option maxHeartbeats 1200000 in
theorem prepared_spec {n L H B : ℕ} {adj : PairFlags n} {trials : Bits} (packed : BitState 26704)
    (data : RawGraphControllerLaw.Input (L:=L) adj trials H B packed) (positive : 0<L) :
    let steps := instructionBound n L H trials
    let legacy := GuardedReferenceExecution.execute program (steps+1) packed 0
    (runPrepared packed data positive).1=referenceRead legacy ∧
      (runPrepared packed data positive).2 ≤ preparedBudget startupCost startupRecords n H B packed.heap.length steps := by
  dsimp only
  let steps := instructionBound n L H trials
  let legacy := GuardedReferenceExecution.execute program (steps+1) packed 0
  let P := loadedRecords packed.heap.length B
  let E := loadedExtent packed.heap.length
  let entryFee := importBudget startupCost startupRecords packed.heap.length B
  let mainFee := runLimit 26704 P 0 E H B steps+8*(steps+1)+8
  let terminalRecords := recordLimit P 0 E H B steps
  let maskFee := AddressedCompactPackedMask.budget n (H+steps) (B+steps) (lookupWork terminalRecords 0 (B+steps)+4)
  obtain ⟨built,ran,_,zeroBase,extent,physical,preparation⟩ :=
    AddressedCompactPackedImport.load_spec packed data.bounded data.quiet (dense_input data)
  let evidence := loaded data ran
  let run := executeLoaded data positive built.1 evidence
  obtain ⟨last,logical,related,bounded,reached,same,cost,space,base⟩ :=
    AddressedCompactPackedDispatch.executeLoaded_spec data positive built.1 evidence extent zeroBase
  have executed : runPrepared packed data positive=decoded built.2 run := by
    unfold runPrepared
    split
    · rename_i failure
      rw [ran] at failure
      cases failure
    · rename_i actual found
      have equal := Option.some.inj (found.symm.trans ran)
      subst actual
      rfl
  have startPaid : built.2 ≤ entryFee := preparation
  have mainPaid : run.2 ≤ mainFee := by
    have wider : runLimit 26704 built.1.physical.records 0 E H B steps ≤ runLimit 26704 P 0 E H B steps :=
      runLimit_mono_args physical (Nat.le_refl 0) (Nat.le_refl E) (Nat.le_refl H) (Nat.le_refl B) (Nat.le_refl steps)
    exact cost.trans (Nat.add_le_add_right (Nat.add_le_add_right wider _) _)
  have finalRecords : last.physical.records ≤ terminalRecords := by
    exact space.trans (recordLimit_mono_args physical le_rfl le_rfl le_rfl le_rfl le_rfl)
  change run.1=(if legacy.isSome then some last else none) at reached
  change legacy.map Prod.fst=(if run.1.isSome then some logical else none) at same
  have fees : preparedBudget startupCost startupRecords n H B packed.heap.length steps=entryFee+mainFee+maskFee+8 := by
    unfold preparedBudget entryFee mainFee maskFee terminalRecords P E loadedRecords loadedExtent
    rfl
  rw [executed,show instructionBound n L H trials=steps from rfl,fees]
  change (decoded built.2 run).1=referenceRead legacy ∧
    (decoded built.2 run).2 ≤ entryFee+mainFee+maskFee+8
  cases prior : legacy with
  | none =>
    have stopped : run.1=none := by simpa only [prior,Option.isSome_none,Bool.false_eq_true,ite_false] using reached
    simp only [decoded,stopped,referenceRead,Option.bind_none,true_and]
    exact Nat.add_le_add_right ((Nat.add_le_add startPaid mainPaid).trans (Nat.le_add_right _ _)) 8
  | some previous =>
    obtain ⟨out,fee⟩ := previous
    have found : run.1=some last := by simpa only [prior,Option.isSome_some,ite_true] using reached
    have equal : out=logical := by rw [prior,found] at same; exact Option.some.inj same
    subst out
    obtain ⟨bits,mask,_⟩ := reference_mask data positive prior
    obtain ⟨answer,paid⟩ := AddressedCompactPackedMask.read_spec (n:=n) related bounded finalRecords base mask
    have expected := (PhysicalCoverAccess.readWord_value logical.heap logical.registers.d).trans mask
    constructor
    · simp only [decoded,found,answer,referenceRead,Option.bind_some,expected,Option.map_some]
    · simp only [decoded,found]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add startPaid mainPaid) paid) 8

def hard {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (positive : 0<L) (tape : Bits) : Read (Flags n × Bits) :=
  let words := boundaryWords n L T
  let packed := RawGraphInputStore.prepare (GraphRelaxationRefinement.matrix adj)
    words.dimension words.level words.trials tape
  let answer := runPrepared packed.1 (GuardedFuelFreeRounding.packed_input adj L T tape) positive
  (answer.1,words.paid+packed.2+answer.2+8)

attribute [local irreducible] RawGraphControllerProgram.program RawGraphControllerProgram.instructionBound
  GuardedReferenceExecution.execute RawGraphInputStore.prepare in
set_option maxHeartbeats 800000 in
theorem hard_value {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (positive : 0<L) (tape : Bits) :
    (hard T adj L positive tape).1=(AddressedPackedRounding.hard T adj L positive tape).1 := by
  let words := boundaryWords n L T
  let packed := RawGraphInputStore.prepare (GraphRelaxationRefinement.matrix adj)
    words.dimension words.level words.trials tape
  let data := GuardedFuelFreeRounding.packed_input adj L T tape
  change (runPrepared packed.1 data positive).1=(AddressedPackedRounding.runPrepared packed.1 data positive).1
  exact (prepared_spec packed.1 data positive).1.trans (AddressedPackedRounding.prepared_spec packed.1 data positive).1.symm

open Polynomial in
theorem preparedBudget_eval (startup records n H B cells steps : Polynomial ℕ) (x : ℕ) :
    (preparedBudget startup records n H B cells steps).eval x =
      preparedBudget (startup.eval x) (records.eval x) (n.eval x) (H.eval x) (B.eval x) (cells.eval x) (steps.eval x) := by
  simp only [preparedBudget,AddressedCompactPackedImport.importBudget_eval,
    AddressedCompactResourcePolynomial.recordLimit_eval,AddressedCompactResourcePolynomial.runLimit_eval,
    AddressedCompactResourcePolynomial.lookupWork_eval,AddressedCompactPackedMask.budget_eval,
    eval_add,eval_mul,eval_ofNat,eval_zero,eval_one]

end DirectedFlowCutGap.AddressedCompactPackedRounding
