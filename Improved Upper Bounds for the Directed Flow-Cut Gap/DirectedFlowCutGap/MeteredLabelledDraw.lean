import DirectedFlowCutGap.MeteredLabelledPreparation
import DirectedFlowCutGap.MeteredSurplusSlots
import DirectedFlowCutGap.MeasuredFamilySampler

/-! Sample one index and read one local cut from each retained list. This
ledger includes the binary lookup and a stated allowance per finite union. -/
namespace DirectedFlowCutGap.MeteredLabelledDraw

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open BinaryRational (StoredBounded)
open UniformShortBlocks (atPadded)
open MeteredLabelledPreparation (lists)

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

private theorem short_lists {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (checked : LabelledSurplusDraw.check A w label = true) :
    ∀ row ∈ lists A w label, row.length ≤ 2*n := by
  intro row found
  obtain ⟨owner,observed,rfl⟩ := List.mem_map.mp found
  let S := LabelledSurplusDraw.block A label owner
  let B := RefinedSurplusBlocks.restrict A S
  have active := (UsedSurplusLabels.ordered_mem label owner).mp observed
  obtain ⟨vertex, _, _⟩ := Finset.mem_image.mp active
  have positive : 0 < n := vertex.isLt.pos
  rw [UsedSurplusLabels.check_eq, Bool.and_eq_true] at checked
  have accepted : RationalEdgeDecomposition.originalTotal B w < 1 ∨ SurplusExcessWire.Accepted B w :=
    of_decide_eq_true (List.all_eq_true.mp checked.2 owner observed)
  change (RefinedSurplusBlocks.localCuts A w S).length ≤ 2*n
  unfold RefinedSurplusBlocks.localCuts
  change (if RationalEdgeDecomposition.originalTotal B w < 1 then [∅] else
    NormalizedSurplusQuota.cuts B w).length ≤ 2*n
  by_cases below : RationalEdgeDecomposition.originalTotal B w < 1
  · simp only [ite_eq_left below, List.length_singleton]
    omega
  · rw [ite_eq_right below]
    exact (SurplusExcessWire.family_spec B w (accepted.resolve_left below)).2.1

private theorem emit_eq {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (checked : LabelledSurplusDraw.check A w label = true) :
    (fun i => (emit i (lists A w label)).1) = LabelledSurplusDraw.build A w label := by
  funext i
  rw [← UsedSurplusLabels.build_eq A w label i]
  ext e
  rw [(emit_spec i _ (short_lists A w label checked)).1]
  simp only [lists, List.mem_map, UsedSurplusLabels.build, Finset.mem_biUnion]
  constructor
  · rintro ⟨row,⟨owner,selected,rfl⟩,inside⟩
    exact ⟨owner,(UsedSurplusLabels.ordered_mem label owner).mp selected,inside⟩
  · rintro ⟨owner,selected,inside⟩
    exact ⟨_,⟨owner,(UsedSurplusLabels.ordered_mem label owner).mpr selected,rfl⟩,inside⟩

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

def draw {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) : Option (Draw n) × Nat :=
  let prep := MeteredLabelledPreparation.run A w label
  match prep.1 with
  | none => (none,prep.2+4)
  | some rows =>
    let chosen := MeasuredFamilySampler.draw (List.finRange (2*n)) trials tape
    let out := finish rows chosen.1
    (some out.1,prep.2+chosen.2+out.2+4)

def budget (n k width trials : Nat) : Nat :=
  MeteredLabelledPreparation.budget n k width + BinaryFamilySampler.budget (2*n) trials +
    BinaryFamilySampler.listCharge (2*n) + emitBudget n n + 12

theorem draw_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (draw A w label trials tape).1 = LabelledSurplusDraw.draw A w label trials tape ∧
      (draw A w label trials tape).2 ≤ budget n k width trials := by
  let prep := MeteredLabelledPreparation.run A w label
  let chosen := MeasuredFamilySampler.draw (List.finRange (2*n)) trials tape
  have prepGood := MeteredLabelledPreparation.run_spec A w label positive size fits
  have prepValue : prep.1 = (if LabelledSurplusDraw.check A w label then some (lists A w label) else none) := prepGood.1
  have prepPaid : prep.2 ≤ MeteredLabelledPreparation.budget n k width := prepGood.2
  have drawPaid : chosen.2 ≤ BinaryFamilySampler.budget (2*n) trials+BinaryFamilySampler.listCharge (2*n) := by
    simpa only [chosen,List.length_finRange] using MeasuredFamilySampler.draw_paid (List.finRange (2*n)) trials tape
  rw [LabelledSurplusDraw.draw_eq_choose]
  change ((match prep.1 with
    | none => (none,prep.2+4)
    | some rows => (some (finish rows chosen.1).1,prep.2+chosen.2+(finish rows chosen.1).2+4)).1 = _) ∧
    (match prep.1 with
    | none => (none,prep.2+4)
    | some rows => (some (finish rows chosen.1).1,prep.2+chosen.2+(finish rows chosen.1).2+4)).2 ≤ _
  rw [prepValue]
  unfold budget
  by_cases checked : LabelledSurplusDraw.check A w label = true
  · simp only [ite_eq_left checked]
    have count : (lists A w label).length ≤ n := by
      simpa only [lists,List.length_map] using UsedSurplusLabels.ordered_length label
    have finishBound := finish_paid (lists A w label) chosen.1 (short_lists A w label checked) count
    refine ⟨?_,by omega⟩
    apply congrArg some
    rw [finish_value, emit_eq A w label checked]
    exact sampled (LabelledSurplusDraw.build A w label) trials tape
  · simp only [ite_eq_right checked]
    exact ⟨trivial, by omega⟩

end DirectedFlowCutGap.MeteredLabelledDraw
