import DirectedFlowCutGap.AddressedFractionalDispatch
import DirectedFlowCutGap.AddressedCachedTableRead
import DirectedFlowCutGap.BinaryCoverReadback
import DirectedFlowCutGap.AddressedSourcePolynomial

/-! Read the reached plan through actual addressed cell queries. The decoder
uses the same persistent final root for every query. The temporary physical
records produced by a query are private to that query. -/
namespace DirectedFlowCutGap.AddressedFractionalPlan

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Represents ExtentWithin)
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open AddressedCachedTableRead (queryWork)

private def cell {C : ℕ} (frame : Machine C) (address : Bits) : Read (Cell Bits) :=
  match AddressedCachedCellRead.read frame.physical .r1 frame.base address with
  | none => (none,4)
  | some found => (found.cell,found.operations+4)

private theorem cell_metered {C P B E : ℕ} {frame : Machine C} {logical : BitState C}
    (representation : Represents frame logical)
    (physical : frame.physical.records ≤ P) (extent : ExtentWithin frame E) (address : Bits) :
    (cell frame address).1 = (PhysicalCoverAccess.access logical.heap address).1 ∧
      (address.length ≤ B → (cell frame address).2 ≤ queryWork P E B) := by
  obtain ⟨typed,legacy,cache,valid,tree,_,same,layout,_,shape⟩ := representation.store
  obtain ⟨got,_,ran,result,_,_,_,_,_,_,_,paid⟩ :=
    AddressedCachedCellRead.read_spec frame.physical .r1 frame.base address typed legacy cache valid tree same layout
  simp only [cell,ran]
  refine ⟨?_,?_⟩
  · rw [PhysicalCoverAccess.access,lookup_value,shape,Array.getElem?_toList,result]
  · intro fits
    have records : frame.physical.heap.length ≤ P := by
      unfold State.records at physical
      omega
    have charge := AddressedCachedWorkBound.read_paid (C:=0) records extent.base fits
    unfold queryWork
    omega

def readPlan {C : ℕ} (n : ℕ) (frame : Machine C) : Read (Plan n) :=
  let size := DirectNaturalView.decode frame.next
  let plan := BinaryCoverReadback.readPlanWithLookup n (cell frame) size.1 frame.registers.d
  (plan.1,plan.2+size.2+8)

def terminalBudget {R : Type*} [Semiring R] (H B fee : R) : R :=
  BinaryCoverReadback.budgetAt H B fee+16*(B+1)^2+8

theorem readPlan_spec {C H P B E n : ℕ} {frame : Machine C} {logical : BitState C}
    (representation : Represents frame logical) (dense : value logical.next = logical.heap.length)
    (bounded : logical.Bounded H B) (physical : frame.physical.records ≤ P)
    (extent : ExtentWithin frame E) (nodes : n ≤ B) :
    (readPlan n frame).1 = (BinaryCoverReadback.readPlan n logical.heap logical.registers.d).1 ∧
      (readPlan n frame).2 ≤ terminalBudget H B (queryWork P E B) := by
  let size := DirectNaturalView.decode frame.next
  have numeric : size.1 = logical.heap.length := by
    simp only [size,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,representation.next,dense]
  have copied : size.2 ≤ 16*(B+1)^2 := by
    have width : frame.next.length ≤ B := by rw [representation.next]; exact bounded.2.1
    have paid := BinaryNaturalView.decode_paid frame.next
    unfold size
    rw [DirectNaturalView.decode_eq]
    exact paid.trans (by gcongr)
  have fields {addr a b : Bits} (seen : (cell frame addr).1 = some (.pair a b)) :
      a.length ≤ B ∧ b.length ≤ B := by
    have read := (cell_metered (B:=B) representation physical extent addr).1.symm.trans seen
    exact lookup_bounded bounded.2.2.1 read
  have root : frame.registers.d.length ≤ B := by
    rw [representation.registers]
    exact bounded.2.2.2.1.2.2.2
  have heapSize : logical.heap.length ≤ H := by
    have records := bounded.1
    unfold State.records at records
    omega
  refine ⟨?_,?_⟩
  · change (BinaryCoverReadback.readPlanWithLookup n (cell frame) size.1 frame.registers.d).1 = _
    rw [numeric,representation.registers]
    exact BinaryCoverReadback.readPlanWithLookup_value n (cell frame) logical.heap logical.registers.d
      (fun addr => (cell_metered (B:=B) representation physical extent addr).1)
  · have fee := BinaryCoverReadback.readPlanWithLookup_paid n (cell frame) (H:=size.1) nodes root
      (fun {addr} fits => (cell_metered representation physical extent addr).2 fits) fields
    change (BinaryCoverReadback.readPlanWithLookup n (cell frame) size.1 frame.registers.d).2 +
      size.2 + 8 ≤ terminalBudget H B (queryWork P E B)
    rw [numeric] at fee
    rw [numeric]
    have enlarged := fee.trans (BinaryCoverReadback.budgetAt_mono heapSize le_rfl le_rfl)
    exact Nat.add_le_add_right (Nat.add_le_add enlarged copied) 8

def run {n : ℕ} (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  let ran := AddressedFractionalDispatch.read D
  let plan := ran.1.map fun answer => readPlan n answer.state
  (plan.bind Prod.fst,ran.2+(plan.map Prod.snd).getD 0+8)

open AddressedFractionalDispatch (instructionLimit recordLimit finalExtent initialRecords overhead)
open AddressedCachedRunBudget (paidLimit)
open AddressedCachedBootstrap (start)
open PhysicalSourceDispatch (input)

set_option maxHeartbeats 800000 in
theorem run_spec {n : ℕ} (D : BinaryFractionalGuesses.Input n) :
    let length := (input D).length
    let fuel := instructionLimit length
    (run D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) ∧
      (run D).2 ≤ (start (0 : Fin 1) []).2+paidLimit 13384 1 0 initialRecords 8 fuel+
        overhead length fuel+terminalBudget (1+fuel) fuel (queryWork (recordLimit fuel) (finalExtent fuel) fuel)+8 := by
  dsimp only
  let length := (input D).length
  let fuel := instructionLimit length
  obtain ⟨actual,logical,ran,related,_,_,answer,dense,bounded,physical,extent,work⟩ :=
    AddressedFractionalDispatch.read_spec D
  have enough : n ≤ fuel := by
    unfold fuel instructionLimit
    rw [BinarySourceFuel.fuel_value]
    apply ((Nat.le_succ n).trans (BinarySourceSerialization.input_dimensions D)).trans
    exact (BinarySourceFuel.length_le _).trans (Nat.le_succ _)
  obtain ⟨same,metered⟩ := readPlan_spec related dense bounded physical extent enough
  have found := PhysicalCoverReader.readPlan_eq answer
  rw [BinaryCoverReadback.readPlan_value,PhysicalCoverAccess.readPlan_value] at same
  refine ⟨?_,?_⟩
  · simp only [run,ran,Option.map_some,Option.bind_some,same]
    exact found
  · simp only [run,ran,Option.map_some,Option.getD_some]
    exact Nat.add_le_add_right (Nat.add_le_add work metered) 8

open Polynomial in
theorem run_polynomial : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n),
    (run D).2 ≤ p.eval (input D).length := by
  let fuel := PhysicalSourceDispatch.instructionPolynomial+1
  let S := (start (0 : Fin 1) []).2
  obtain ⟨work,meter⟩ := AddressedSourcePolynomial.initialized_run_polynomial 13384 initialRecords fuel
  obtain ⟨query,queryEq⟩ := AddressedSourcePolynomial.terminal_query_polynomial initialRecords fuel
  refine ⟨C S+work+overhead X fuel+terminalBudget (1+fuel) fuel query+8,fun {n} D => ?_⟩
  let length := (input D).length
  let t := instructionLimit length
  have gas : fuel.eval length = t := by
    simp only [fuel,eval_add,eval_one,t,instructionLimit,BinarySourceFuel.fuel_value]
  have lookup := queryEq length
  change query.eval length = queryWork (recordLimit (fuel.eval length)) (finalExtent (fuel.eval length)) (fuel.eval length) at lookup
  have finish : (terminalBudget (1+fuel) fuel query).eval length =
      terminalBudget (1+t) t (queryWork (recordLimit t) (finalExtent t) t) := by
    simp only [terminalBudget,eval_add,eval_mul,eval_ofNat,eval_one,eval_pow,
      BinaryCoverReadback.budgetAt_eval,lookup,gas]
  have setup : (overhead X fuel).eval length = overhead length t := by
    simp only [overhead,eval_add,eval_ofNat,BinarySourceSerialization.budget_eval,BinarySourceFuel.budget_eval,eval_X,gas]
  change (run D).2 ≤ (C S+work+overhead X fuel+terminalBudget (1+fuel) fuel query+8).eval length
  rw [eval_add,eval_add,eval_add,eval_add,eval_C,meter,gas,setup,finish,eval_ofNat]
  exact (run_spec D).2

end DirectedFlowCutGap.AddressedFractionalPlan
