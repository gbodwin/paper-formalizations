import DirectedFlowCutGap.LabelledSurplusDraw

/-! Check the reached actual arc labels with recorded binary comparisons. -/
namespace DirectedFlowCutGap.MeteredLabels

open BinaryArithmetic (compare_spec)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)

private def compareLabel {k : Nat} (left right : Fin k) : Bool × Nat :=
  let a := BinaryNaturalView.encode left.val
  let b := BinaryNaturalView.encode right.val
  let compared := BinaryArithmetic.compare a.1 b.1
  (compared.equal, a.2 + b.2 + compared.steps + 4)

private def compareBudget (width : Nat) : Nat := 32*(width+1)^2 + 16*(width+1) + 4

private theorem compare_specification {k : Nat} (left right : Fin k) :
    (compareLabel left right).1 = decide (left = right) ∧
      (compareLabel left right).2 ≤ compareBudget k.size := by
  let a := BinaryNaturalView.encode left.val
  let b := BinaryNaturalView.encode right.val
  obtain ⟨_, identical, compared⟩ := compare_spec a.1 b.1
  have leftFit : left.val.size ≤ k.size := Nat.size_le_size left.isLt.le
  have rightFit : right.val.size ≤ k.size := Nat.size_le_size right.isLt.le
  have aFit : a.1.length ≤ k.size := by
    simpa only [a, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len] using leftFit
  have bFit : b.1.length ≤ k.size := by
    simpa only [b, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len] using rightFit
  have aPaid : a.2 ≤ 16*(k.size+1)^2 := (BinaryNaturalView.encode_paid _).trans (by gcongr)
  have bPaid : b.2 ≤ 16*(k.size+1)^2 := (BinaryNaturalView.encode_paid _).trans (by gcongr)
  have comparedPaid := compared.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (max_le aFit bFit) 1))
  constructor
  · apply Bool.eq_iff_iff.mpr
    change (BinaryArithmetic.compare a.1 b.1).equal = true ↔ decide (left = right) = true
    rw [identical, BinaryNaturalView.encode_value, BinaryNaturalView.encode_value, decide_eq_true_eq]
    exact Fin.val_inj
  · change a.2+b.2+(BinaryArithmetic.compare a.1 b.1).steps+4 ≤ compareBudget k.size
    unfold compareBudget
    omega

private def cell {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) (e : Edge n) : Bool × Nat :=
  if A[e.1.val][e.2.val] then
    let observed := compareLabel (label e.1) (label e.2)
    (observed.1, observed.2+6)
  else (true,4)

private theorem cell_spec {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) (e : Edge n) :
    (cell A label e).1 = (!A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) ∧
      (cell A label e).2 ≤ compareBudget k.size + 6 := by
  unfold cell
  cases h : A[e.1.val][e.2.val] with
  | false => simp
  | true => simpa [h] using compare_specification (label e.1) (label e.2)

private def scan {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) :
    List (Edge n) → Bool × Nat
  | [] => (true,3)
  | e :: es =>
    let here := cell A label e
    if here.1 then
      let later := scan A label es
      (later.1,here.2+later.2+4)
    else (false, here.2+4)

private theorem scan_spec {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k)
    (edges : List (Edge n)) :
    (scan A label edges).1 = edges.all (fun e => !A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) ∧
      (scan A label edges).2 ≤ edges.length*(compareBudget k.size+10)+3 := by
  induction edges with
  | nil => simp [scan]
  | cons e es ih =>
    have here := cell_spec A label e
    cases flag : (cell A label e).1 with
    | false =>
      simp only [scan, flag, Bool.false_eq_true, ite_false, List.all_cons, ← here.1, Bool.false_and, true_and]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    | true =>
      simp only [scan, flag, ite_true, List.all_cons, ← here.1, Bool.true_and, ih.1, true_and]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def run {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) : Bool × Nat :=
  let tests := scan A label (RetainedTapeInput.allPairs n)
  (tests.1, tests.2 + 8*n*n+8)

def budget (n k : Nat) : Nat := n*n*(compareBudget k.size+10) + 8*n*n+11

theorem run_spec {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) :
    (run A label).1 = ((RetainedTapeInput.allPairs n).all fun e =>
      !A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) ∧
    (run A label).2 ≤ budget n k := by
  have measured := scan_spec A label (RetainedTapeInput.allPairs n)
  have count : (RetainedTapeInput.allPairs n).length = n*n := by simp [RetainedTapeInput.allPairs]
  refine ⟨measured.1, ?_⟩
  have paid := measured.2
  rw [count] at paid
  change (scan A label (RetainedTapeInput.allPairs n)).2 + 8*n*n+8 ≤ budget n k
  unfold budget
  omega

end DirectedFlowCutGap.MeteredLabels
