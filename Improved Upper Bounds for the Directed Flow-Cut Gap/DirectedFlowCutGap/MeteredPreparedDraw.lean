import DirectedFlowCutGap.MeteredSurplusSlots
import DirectedFlowCutGap.MeasuredFamilySampler

/-! Draw a shared slot from already prepared block lists, with a
binary lookup ledger and an allowance per finite union. -/
namespace DirectedFlowCutGap.MeteredPreparedDraw

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open BinaryRational (StoredBounded)
open UniformShortBlocks (atPadded)

private def unionAllowance (n : Nat) : Nat := 12*(n*n+1)^2+8

private def emit {n : Nat} (i : Fin (2*n)) : List (List (Finset (Edge n))) → Finset (Edge n) × Nat
  | [] => (∅,3)
  | row :: rest =>
    let here := MeteredSurplusSlots.slot row i
    let later := emit i rest
    (here.1 ∪ later.1,here.2+later.2+unionAllowance n)

private def emitBudget (n count : Nat) : Nat :=
  count*(MeteredSurplusSlots.lookupBudget (2*n) (2*n).size+4+unionAllowance n)+3

private theorem emit_spec {n : Nat} (i : Fin (2*n)) (rows : List (List (Finset (Edge n))))
    (short : ∀ row ∈ rows, row.length ≤ 2*n) :
    (∀ e, e ∈ (emit i rows).1 ↔ ∃ row ∈ rows, e ∈ atPadded row i) ∧
      (emit i rows).2 ≤ emitBudget n rows.length := by
  induction rows with
  | nil => simp [emit,emitBudget]
  | cons row rest ih =>
    have current := MeteredSurplusSlots.slot_spec row i (short row List.mem_cons_self)
    have later := ih (fun later found => short later (List.mem_cons_of_mem _ found))
    constructor
    · intro e
      simp only [emit, current.1, Finset.mem_union, later.1, List.mem_cons]
      constructor
      · rintro (here | ⟨next,within,there⟩)
        · exact ⟨row, Or.inl rfl, here⟩
        · exact ⟨next, Or.inr within, there⟩
      · rintro ⟨next,rfl | within,there⟩
        · exact Or.inl there
        · exact Or.inr ⟨next,within,there⟩
    · have paidHere := current.2
      have paidLater := later.2
      simp only [emit, emitBudget, List.length_cons, Nat.add_mul, Nat.one_mul] at paidLater ⊢
      omega

private def finish {n : Nat} (rows : List (List (Finset (Edge n)))) :
    Option ((Option (Fin (2*n)) × Nat) × EncodedSolverBits.Tape) → Draw n × Nat
  | none => (none,4)
  | some ((none,fee),rest) => (some ((none,fee),rest),4)
  | some ((some i,fee),rest) =>
    let out := emit i rows
    (some ((some out.1,fee),rest), out.2+8)

private theorem finish_value {n : Nat} (rows : List (List (Finset (Edge n))))
    (chosen : Option ((Option (Fin (2*n)) × Nat) × EncodedSolverBits.Tape)) :
    (finish rows chosen).1 = chosen.map (fun ((i,fee),rest) => ((i.map (fun slot => (emit slot rows).1),fee),rest)) := by
  cases chosen with
  | none => rfl
  | some result => obtain ⟨⟨i,fee⟩,rest⟩ := result; cases i <;> rfl

private theorem finish_paid {n : Nat} (rows : List (List (Finset (Edge n))))
    (chosen : Option ((Option (Fin (2*n)) × Nat) × EncodedSolverBits.Tape))
    (short : ∀ row ∈ rows, row.length ≤ 2*n) (count : rows.length ≤ n) :
    (finish rows chosen).2 ≤ emitBudget n n + 8 := by
  cases chosen with
  | none => simp [finish]
  | some result =>
    obtain ⟨⟨i,fee⟩,rest⟩ := result
    cases i with
    | none => simp [finish]
    | some i =>
      have paid := (emit_spec i rows short).2
      have larger : emitBudget n rows.length ≤ emitBudget n n := by unfold emitBudget; gcongr
      exact Nat.add_le_add_right (paid.trans larger) 8

private theorem sampled {A : Type} {N : Nat} (item : Fin N → A) (trials : Nat) (tape : Bits) :
    (MeasuredFamilySampler.draw (List.finRange N) trials tape).1.map
      (fun ((i,fee),rest) => ((i.map item,fee),rest)) =
      EncodedSolverBits.run (BinaryFamilySampler.choose (List.ofFn item) trials) tape := by
  have slots : (List.finRange N).map item = List.ofFn item := by
    change (List.ofFn fun i : Fin N => i).map item = List.ofFn item
    simp only [List.map_ofFn, Function.comp_def]
  rw [← slots, BinaryFamilySampler.choose_map, EncodedSolverBits.run_map, MeasuredFamilySampler.draw_eq]


def run {n : Nat} (prep : Option (List (List (Finset (Edge n)))) × Nat)
    (trials : Nat) (tape : Bits) : Option (Draw n) × Nat :=
  match prep.1 with
  | none => (none,prep.2+4)
  | some rows =>
    let chosen := MeasuredFamilySampler.draw (List.finRange (2*n)) trials tape
    let out := finish rows chosen.1
    (some out.1,prep.2+chosen.2+out.2+4)

def budget (n trials : Nat) : Nat :=
  BinaryFamilySampler.budget (2*n) trials + BinaryFamilySampler.listCharge (2*n) + emitBudget n n + 12

theorem run_spec {n : Nat} (prep : Option (List (List (Finset (Edge n)))) × Nat)
    (trials : Nat) (tape : Bits) (passes : Bool) (rows : List (List (Finset (Edge n))))
    (make : Fin (2*n) → Finset (Edge n)) (value : prep.1 = if passes then some rows else none)
    (verified : passes = true → rows.length ≤ n ∧ (∀ row ∈ rows, row.length ≤ 2*n) ∧
      ∀ i e, e ∈ make i ↔ ∃ row ∈ rows, e ∈ atPadded row i) :
    (run prep trials tape).1 =
      (if passes then some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt make trials) tape) else none) ∧
    (run prep trials tape).2 ≤ prep.2 + budget n trials := by
  let chosen := MeasuredFamilySampler.draw (List.finRange (2*n)) trials tape
  have paid : chosen.2 ≤ BinaryFamilySampler.budget (2*n) trials + BinaryFamilySampler.listCharge (2*n) := by
    simpa only [chosen,List.length_finRange] using MeasuredFamilySampler.draw_paid (List.finRange (2*n)) trials tape
  unfold run
  rw [value]
  unfold budget
  cases h : passes with
  | false => simp only [Bool.false_eq_true,ite_false,true_and]; omega
  | true =>
    simp only [ite_true]
    obtain ⟨number,short,covers⟩ := verified h
    have finished := finish_paid rows chosen.1 short number
    have realized : (fun i => (emit i rows).1) = make := by
      funext i
      ext e
      exact ((emit_spec i rows short).1 e).trans (covers i e).symm
    change (some (finish rows chosen.1).1 = some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt make trials) tape)) ∧ _
    refine ⟨?_, by dsimp only [chosen] at paid finished; omega⟩
    apply congrArg some
    rw [finish_value, realized, BinaryFamilySampler.chooseAt_eq]
    exact sampled make trials tape

end DirectedFlowCutGap.MeteredPreparedDraw
