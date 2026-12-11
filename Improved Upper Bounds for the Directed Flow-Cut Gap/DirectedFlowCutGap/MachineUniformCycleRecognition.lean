import DirectedFlowCutGap.UniformRationalCycleFactor
import DirectedFlowCutGap.MachineRationalCrossCompare
import DirectedFlowCutGap.BinaryVectorAccess
import DirectedFlowCutGap.RetainedTapeInput

/-! Validate the ordered uniform cycle with checked matrix accesses and
binary comparison of raw fractions. -/
namespace DirectedFlowCutGap.MachineUniformCycleRecognition

open BinaryArithmetic (value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded)
open RationalEdgeThresholds (Weights)

private def crossEqual (left right : Fraction) : Bool × ℕ :=
  let seen := MachineRationalCrossCompare.runWords left.num left.den right.num right.den
  (seen.1.1 && seen.1.2,seen.2+1)

private theorem crossEqual_value (left right : Fraction) :
    (crossEqual left right).1 = decide (value left.num*value right.den = value right.num*value left.den) := by
  obtain ⟨forward,backward,_⟩ := MachineRationalCrossCompare.runWords_spec
    left.num left.den right.num right.den (Nat.le_refl _)
  apply Bool.eq_iff_iff.mpr
  simp only [crossEqual,Bool.and_eq_true,forward,backward,decide_eq_true_eq]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

private theorem crossEqual_paid {width : ℕ} (left right : Fraction) (ls : StoredBounded left width)
    (rs : StoredBounded right width) : (crossEqual left right).2 ≤ MachineRationalCrossCompare.budget (4*width)+1 := by
  have fit : left.num.length+left.den.length+right.num.length+right.den.length ≤ 4*width := by
    obtain ⟨a,b⟩ := ls
    obtain ⟨c,d⟩ := rs
    omega
  exact Nat.add_le_add_right (MachineRationalCrossCompare.runWords_spec left.num left.den right.num right.den fit).2.2 1

private def cell {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) (sample : Fraction)
    (s t : Fin (n+1)) : Bool × ℕ :=
  let arc := BinaryVectorAccess.readMatrix A s t
  if t=s+1 then
    if arc.1 then
      let weight := BinaryVectorAccess.readMatrix w s t
      let same := crossEqual weight.1 sample
      (same.1,arc.2+weight.2+same.2+4)
    else (false,arc.2+3)
  else (!arc.1,arc.2+2)

private theorem cell_value {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) (sample : Fraction)
    (s t : Fin (n+1)) : (cell A w sample s t).1 =
      decide ((A[s.val][t.val] = true ↔ t=s+1) ∧
        (t=s+1 → value w[s.val][t.val].num*value sample.den = value sample.num*value w[s.val][t.val].den)) := by
  by_cases expected : t=s+1
  · subst t
    cases present : A[s.val][(s+1).val] <;> simp [cell,present,crossEqual_value]
  · cases present : A[s.val][t.val] <;> simp [cell,expected,present]

private def cellBudget (width : ℕ) : ℕ :=
  4*BinaryVectorAccess.budget width+MachineRationalCrossCompare.budget (4*width)+5

private theorem cell_paid {n width : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) (sample : Fraction)
    (s t : Fin (n+1)) (indexFits : (n+1).size ≤ width) (sampleFits : StoredBounded sample width)
    (weightFits : StoredBounded w[s.val][t.val] width) : (cell A w sample s t).2 ≤ cellBudget width := by
  have arc := BinaryVectorAccess.readMatrix_paid A s t indexFits indexFits
  have weight := BinaryVectorAccess.readMatrix_paid w s t indexFits indexFits
  have cross := crossEqual_paid (BinaryVectorAccess.readMatrix w s t).1 sample
    (by simpa only [BinaryVectorAccess.readMatrix_value] using weightFits) sampleFits
  simp only [cell,cellBudget]
  split
  · split <;> dsimp only <;> omega
  · dsimp only
    omega

private def scan {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) (sample : Fraction) :
    List (Fin (n+1) × Fin (n+1)) → Bool × ℕ
  | [] => (true,1)
  | (s,t)::tail =>
    let checked := cell A w sample s t
    if checked.1 then
      let reached := scan A w sample tail
      (reached.1,checked.2+reached.2+2)
    else (false,checked.2+2)

private theorem scan_value {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) (sample : Fraction)
    (edges : List (Fin (n+1) × Fin (n+1))) : (scan A w sample edges).1 =
      edges.all (fun e => (cell A w sample e.1 e.2).1) := by
  induction edges with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨s,t⟩ := e
    cases flag : (cell A w sample s t).1 <;> simp [scan,flag,ih]

private theorem scan_paid {n width : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) (sample : Fraction)
    (edges : List (Fin (n+1) × Fin (n+1))) (indexFits : (n+1).size ≤ width)
    (sampleFits : StoredBounded sample width) (weightsFit : ∀ s t : Fin (n+1), StoredBounded w[s.val][t.val] width) :
    (scan A w sample edges).2 ≤ edges.length*(cellBudget width+2)+1 := by
  induction edges with
  | nil => simp [scan]
  | cons e tail ih =>
    obtain ⟨s,t⟩ := e
    have paid := cell_paid A w sample s t indexFits sampleFits (weightsFit s t)
    simp only [scan,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

private def positive (sample : Fraction) : Bool × ℕ :=
  let checked := MachineNaturalCompare.runWords sample.num []
  (!checked.1,checked.2+1)

private theorem positive_value (sample : Fraction) : (positive sample).1 = decide (0 < value sample.num) := by
  apply Bool.eq_iff_iff.mpr
  simp only [positive,Bool.not_eq_true',decide_eq_true_eq]
  have compared := (MachineNaturalCompare.runWords_spec sample.num []).1
  have order : (MachineNaturalCompare.runWords sample.num []).1 = true ↔ value sample.num ≤ 0 := by
    rw [compared,(BinaryArithmetic.lessEqual_spec _ _).1]
    rfl
  cases result : (MachineNaturalCompare.runWords sample.num []).1 <;> simp_all
  omega

def certify : (n : ℕ) → Adjacency n → Weights n → Option Fraction × ℕ
  | 0,_,_ => (none,1)
  | n+1,A,w =>
    let first := BinaryVectorAccess.readMatrix w 0 1
    let active := positive first.1
    if active.1 then
      let checked := scan A w first.1 (RetainedTapeInput.allPairs (n+1))
      (if checked.1 then some first.1 else none,first.2+active.2+checked.2+3)
    else (none,first.2+active.2+2)

private theorem scan_equiv {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) (sample : Fraction) :
    (scan A w sample (RetainedTapeInput.allPairs (n+1))).1 =
      (List.finRange (n+1)).all (fun s => (List.finRange (n+1)).all fun t =>
        decide ((A[s.val][t.val] = true ↔ t=s+1) ∧
          (t=s+1 → value w[s.val][t.val].num*value sample.den = value sample.num*value w[s.val][t.val].den))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [scan_value,cell_value,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro checked s _ t _
    exact checked (s,t) (RetainedTapeInput.mem_allPairs _)
  · intro checked edge _
    exact checked edge.1 (List.mem_finRange _) edge.2 (List.mem_finRange _)

theorem certify_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (certify n A w).1 = UniformRationalCycleFactor.certificate n A w := by
  cases n with
  | zero => rfl
  | succ n =>
    let sample := w[(0 : Fin (n+1)).val][(1 : Fin (n+1)).val]
    let rows := (List.finRange (n+1)).all (fun s => (List.finRange (n+1)).all fun t =>
      decide ((A[s.val][t.val] = true ↔ t=s+1) ∧
        (t=s+1 → value w[s.val][t.val].num*value sample.den = value sample.num*value w[s.val][t.val].den)))
    have old : UniformRationalCycleFactor.certificate (n+1) A w =
        if decide (0 < value sample.num) && rows then some sample else none := rfl
    have join (a b : Bool) (v : Fraction) (yes no : ℕ) :
        (if a then ((if b then some v else none),yes) else (none,no)).1 =
          if a && b then some v else none := by cases a <;> rfl
    simp only [certify,BinaryVectorAccess.readMatrix_value,positive_value,scan_equiv,old]
    exact join _ _ _ _ _

def budget (n width : ℕ) : ℕ :=
  2*BinaryVectorAccess.budget width+MachineNaturalCompare.wordBudget width+n*n*(cellBudget width+2)+5

theorem certify_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (indexFits : n.size ≤ width)
    (weightsFit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (certify n A w).2 ≤ budget n width := by
  cases n with
  | zero => simp only [certify,budget]; omega
  | succ n =>
    let first := BinaryVectorAccess.readMatrix w 0 1
    have sampleFits : StoredBounded first.1 width := by
      simpa only [first,BinaryVectorAccess.readMatrix_value] using weightsFit 0 1
    have firstPaid : first.2 ≤ 2*BinaryVectorAccess.budget width :=
      BinaryVectorAccess.readMatrix_paid w 0 1 indexFits indexFits
    have tested := (MachineNaturalCompare.runWords_spec first.1.num []).2
    have wordFits : first.1.num.length+([] : List Bool).length ≤ width := by simpa using sampleFits.1
    have signPaid : (positive first.1).2 ≤ MachineNaturalCompare.wordBudget width+1 :=
      Nat.add_le_add_right (tested.trans (MachineNaturalCompare.wordBudget_mono wordFits)) 1
    have scanned := scan_paid A w first.1 (RetainedTapeInput.allPairs (n+1)) indexFits sampleFits weightsFit
    have edges : (RetainedTapeInput.allPairs (n+1)).length = (n+1)*(n+1) := by
      simp only [RetainedTapeInput.allPairs,List.length_ofFn]
    rw [edges] at scanned
    simp only [certify,budget]
    split
    · change first.2+(positive first.1).2+(scan A w first.1 (RetainedTapeInput.allPairs (n+1))).2+3 ≤ _
      omega
    · change first.2+(positive first.1).2+2 ≤ _
      omega

end DirectedFlowCutGap.MachineUniformCycleRecognition
