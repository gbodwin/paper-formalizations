import DirectedFlowCutGap.RationalTunableEdgeFamily
import DirectedFlowCutGap.RationalEdgeDecomposition
import DirectedFlowCutGap.BinaryFractionalRows
import DirectedFlowCutGap.BinaryFractionalWalkBounds
import DirectedFlowCutGap.BinaryRawRational

/-! Read and sum actual arc weights in binary, then scale the resulting
fraction using the chosen positive integer precision. -/
namespace DirectedFlowCutGap.MeasuredAdaptiveBudgetArithmetic

open scoped BigOperators NNRat
open BinaryFractionalWalkOracle (Adjacency adjacent decodeCost)
open RationalEdgeThresholds (Weights cost)
open RationalEdgeDecomposition (weightQ originalWeight originalTotal)
open BinaryRational (Fraction StoredBounded)
open RawNonnegativeRational (Code)

private def cell {n : Nat} (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n) : Fraction × Nat :=
  let edge := adjacent A e.1 e.2
  if edge.1 then
    let weight := cost w e
    (weight.1, edge.2 + weight.2 + 4)
  else (BinaryRational.zero, edge.2 + 4)

private def cells {n : Nat} (A : Adjacency n) (w : Weights n) : List (Fraction × Nat) :=
  List.ofFn fun i : Fin (n*n) => cell A w (finProdFinEquiv.symm i)

private def totalFraction {n : Nat} (A : Adjacency n) (w : Weights n) : Fraction × Nat :=
  let fields := cells A w
  let accumulated := BinaryFractionalRows.sum (fields.map Prod.fst)
  (accumulated.1, accumulated.2 + (fields.map Prod.snd).sum + 32*(n+1)^4+8)

def total {n : Nat} (A : Adjacency n) (w : Weights n) : Code × Nat :=
  let accumulated := totalFraction A w
  let decoded := BinaryRawRational.decode accumulated.1
  (decoded.1, accumulated.2 + decoded.2)

private theorem decoded_sum_value (xs : List Fraction) :
    (BinaryRational.decode (BinaryFractionalRows.sum xs).1).value =
      (xs.map (fun a => (BinaryRational.decode a).value)).sum := by
  induction xs with
  | nil => simp [BinaryFractionalRows.sum]
  | cons a as ih =>
    simp only [BinaryFractionalRows.sum, List.map_cons, List.sum_cons, BinaryRational.add_decode, Code.value_add]
    rw [ih]

private theorem cell_value {n : Nat} (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n) :
    (BinaryRational.decode (cell A w e).1).value = originalWeight A w e := by
  rcases e with ⟨u,v⟩
  by_cases arc : A[u.val][v.val] = true
  · have present : (adjacent A u v).1 = true := arc
    simp only [cell, present, ite_true, originalWeight, arc, weightQ, decodeCost]
  · have absent : ¬ (adjacent A u v).1 = true := arc
    simp only [cell, ite_eq_right absent, originalWeight, ite_eq_right arc,
      BinaryRational.decode_zero, Code.value_zero]

theorem total_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (total A w).1.value = originalTotal A w := by
  simp only [total, totalFraction, BinaryRawRational.decode_value, decoded_sum_value,
    Function.comp_def, cells, List.map_ofFn, List.sum_ofFn, cell_value, originalTotal]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)

private theorem cell_width {n B : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ u v : Fin n, StoredBounded w[u.val][v.val] B) (e : Fin n × Fin n) :
    StoredBounded (cell A w e).1 (B+1) := by
  rcases e with ⟨u,v⟩
  unfold cell
  dsimp only
  split
  · exact ⟨(fits u v).1.trans (Nat.le_succ B), (fits u v).2.trans (Nat.le_succ B)⟩
  · simp [BinaryRational.zero, StoredBounded]

private theorem cell_paid {n : Nat} (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n) :
    (cell A w e).2 ≤ 24 := by
  rcases e with ⟨u,v⟩
  simp only [cell, BinaryFractionalWalkBounds.adjacent_charge, cost]
  split <;> dsimp only <;> omega

private theorem list_width {n B : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ u v : Fin n, StoredBounded w[u.val][v.val] B) :
    ∀ x ∈ (cells A w).map Prod.fst, StoredBounded x (B+1) := by
  intro x found
  simp only [cells, List.map_ofFn, List.mem_ofFn] at found
  obtain ⟨i, same⟩ := found
  rw [← same]
  exact cell_width A w fits _

def totalWidth (n B : Nat) : Nat := n*n*(B+2)+1

def totalBudget (n B : Nat) : Nat :=
  BinaryFractionalRows.sumBound (n*n) (B+1) + 24*(n*n) + 32*(n+1)^4+8 + 40*(totalWidth n B+1)^2

private theorem total_fraction_width {n B : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ u v : Fin n, StoredBounded w[u.val][v.val] B) :
    StoredBounded (totalFraction A w).1 (totalWidth n B) := by
  have h := BinaryFractionalRows.sum_stored_bound ((cells A w).map Prod.fst) (B+1)
    (fun x there => BinaryFractionalRows.stored_raw_bound (list_width A w fits x there))
  simpa only [totalFraction, totalWidth, cells, List.length_map, List.length_ofFn, Nat.add_assoc] using h

theorem total_width {n B : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ u v : Fin n, StoredBounded w[u.val][v.val] B) : (total A w).1.Bounded (totalWidth n B) := by
  rw [total, BinaryRawRational.decode_value]
  exact BinaryFractionalRows.stored_raw_bound (total_fraction_width A w fits)

theorem total_paid {n B : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ u v : Fin n, StoredBounded w[u.val][v.val] B) : (total A w).2 ≤ totalBudget n B := by
  let fields := cells A w
  have size : fields.length = n*n := by simp [fields, cells]
  have scan := BinaryFractionalRows.sum_charge (fields.map Prod.fst) (B+1) (list_width A w fits)
  rw [List.length_map, size] at scan
  have visited (q : Nat) (member : q ∈ fields.map Prod.snd) : q ≤ 24 := by
    simp only [fields, cells, List.map_ofFn, List.mem_ofFn] at member
    obtain ⟨i, rfl⟩ := member
    exact cell_paid A w (finProdFinEquiv.symm i)
  have ledger : (fields.map Prod.snd).sum ≤ 24*(n*n) := by
    simpa only [List.length_map, size, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using
      List.sum_le_length_nsmul (fields.map Prod.snd) 24 visited
  have decoded := BinaryRawRational.decode_paid (total_fraction_width A w fits)
  change (BinaryFractionalRows.sum (fields.map Prod.fst)).2 + (fields.map Prod.snd).sum + 32*(n+1)^4+8 +
    (BinaryRawRational.decode (totalFraction A w).1).2 ≤ _
  unfold totalBudget
  omega

def scale (k : Nat) (W : Code) : Code × Nat :=
  let integer := Code.ofNat k
  let raised := BinaryRawRational.add integer Code.one
  let multiplier := BinaryRawRational.div raised.1 integer
  let scaled := BinaryRawRational.mul multiplier.1 W
  (scaled.1, raised.2 + multiplier.2 + scaled.2 + 8)

theorem scale_value (k : Nat) (W : Code) :
    (scale k W).1.value = RationalTunableEdgeFamily.scale k * W.value := by
  simp only [scale, BinaryRawRational.add_value, BinaryRawRational.div_value, BinaryRawRational.mul_value,
    Code.value_add, Code.value_div, Code.value_mul, Code.value_ofNat, Code.value_one, RationalTunableEdgeFamily.scale]

def scaleWidth (b kWidth : Nat) : Nat := 2*kWidth+1+b

private theorem raised_width {k kWidth : Nat} (kFit : (Code.ofNat k).Bounded kWidth) :
    (BinaryRawRational.add (Code.ofNat k) Code.one).1.Bounded (kWidth+1) := by
  rw [BinaryRawRational.add_value]
  simpa only [Nat.add_zero] using Code.bounded_add kFit Code.bounded_one

private theorem multiplier_width {k kWidth : Nat} (kFit : (Code.ofNat k).Bounded kWidth) :
    (BinaryRawRational.div (BinaryRawRational.add (Code.ofNat k) Code.one).1 (Code.ofNat k)).1.Bounded
      (2*kWidth+1) := by
  rw [BinaryRawRational.div_value]
  have h := Code.bounded_div (raised_width kFit) kFit
  convert h using 1
  omega

theorem scale_width {k b kWidth : Nat} {W : Code} (kFit : (Code.ofNat k).Bounded kWidth) (wFit : W.Bounded b) :
    (scale k W).1.Bounded (scaleWidth b kWidth) := by
  rw [scale, BinaryRawRational.mul_value]
  exact Code.bounded_mul (multiplier_width kFit) wFit

theorem scale_paid {k b kWidth : Nat} {W : Code} (kFit : (Code.ofNat k).Bounded kWidth) (wFit : W.Bounded b) :
    (scale k W).2 ≤ 3 * BinaryRawRational.budget (scaleWidth b kWidth) + 8 := by
  let width := scaleWidth b kWidth
  have kw : kWidth ≤ width := by unfold width scaleWidth; omega
  have rw : kWidth+1 ≤ width := by unfold width scaleWidth; omega
  have mw : 2*kWidth+1 ≤ width := by unfold width scaleWidth; omega
  have bw : b ≤ width := by unfold width scaleWidth; omega
  have k' := Code.bounded_mono kFit kw
  have a := BinaryRawRational.add_paid k' (Code.bounded_mono Code.bounded_one (Nat.zero_le width))
  have d := BinaryRawRational.div_paid (Code.bounded_mono (raised_width kFit) rw) k'
  have m := BinaryRawRational.mul_paid (Code.bounded_mono (multiplier_width kFit) mw) (Code.bounded_mono wFit bw)
  unfold scale
  dsimp only
  change _ ≤ 3 * BinaryRawRational.budget width + 8
  omega

end DirectedFlowCutGap.MeasuredAdaptiveBudgetArithmetic
