import DirectedFlowCutGap.CheckedPricePruning

/-! For stored fields of length at most B, a cutoff below the smallest
positive represented fraction isolates exactly the zero entries.
The cutoff itself uses a short explicit binary denominator. -/
namespace DirectedFlowCutGap.MeasuredZeroPricePlan

open scoped NNRat
open BinaryArithmetic (value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction decode StoredBounded)
open BinaryFractionalWalkBounds (stored_mono)
open BinaryFractionalRows (stored_raw_bound)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge allowedCorridorArcs)
open RationalOriginalEdgeFamily (floor light)
open StoredCorridorMaskedOracle (Setup prepare prepareFlagged prepareFlagged_eq
  prepareFlaggedBudget prepareFlagged_paid)
open CheckedPricePruning (zeros)
open RawNonnegativeRational (Code)

variable {n B : ℕ}

private theorem word (k : ℕ) : value (List.replicate k false ++ [true]) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,value,ih,pow_succ]
    simp [Nat.mul_comm]

def cutoff (B : ℕ) : Fraction :=
  ⟨[true],List.replicate (B+2) false ++ [true],by rw [word]; positivity⟩

theorem cutoff_value (B : ℕ) : (decode (cutoff B)).value = floor (2^B) 1 := by
  simp only [cutoff,decode,Code.value,word,show value [true] = 1 from rfl,Nat.cast_one,
    floor,Nat.cast_pow,Nat.cast_ofNat,mul_one,one_div]
  rw [pow_add,mul_comm]
  norm_num

theorem cutoff_fit (B : ℕ) : StoredBounded (cutoff B) (B+3) := by
  simp [StoredBounded,cutoff]

private theorem tiny_iff {q : Code} (fit : q.Bounded B) :
    q.value < floor (2^B) 1 ↔ q.value = 0 := by
  have unit : floor (2^B) 1 = 1 / (4*2^B : ℚ≥0) := by simp [floor]
  rw [unit]
  constructor
  · intro small
    by_contra nz
    have nonzero : 0 < q.num := Nat.pos_of_ne_zero (mt (Code.value_eq_zero q).mpr nz)
    have lower : (1 : ℚ≥0) ≤ q.num := by exact_mod_cast nonzero
    have den : (q.den : ℚ≥0) ≤ 2^B := by exact_mod_cast fit.2
    have pos : (0 : ℚ≥0) < q.den := by exact_mod_cast q.positive_den
    have upper : (q.den : ℚ≥0) ≤ 4*2^B :=
      den.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    have bound : 1/(4*2^B : ℚ≥0) ≤ (q.num : ℚ≥0)/q.den :=
      div_le_div₀ (by positivity) lower pos upper
    exact (not_lt_of_ge bound) small
  · intro zero
    rw [zero]
    positivity

theorem light_eq (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) :
    light A w 1 (2^B) = zeros A w := by
  ext e
  simp only [light,zeros,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold originalWeight
  split
  · exact tiny_iff (stored_raw_bound (fit e.1 e.2))
  · simp only [floor]
    simp

def plan (A : Adjacency n) (w : Weights n) (B : ℕ) : Setup n × ℕ :=
  let result := prepareFlagged A w (cutoff B)
  (result.1,result.2+4*(B+3)+3)

theorem plan_value (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) :
    (plan A w B).1 = (prepare A w (zeros A w)).1 := by
  simp only [plan,prepareFlagged_eq A w (cutoff B) 1 (2^B) (cutoff_value B),light_eq A w fit]

def bound (n B d r : ℕ) : ℕ := prepareFlaggedBudget n (B+3) d r+4*(B+3)+3

theorem plan_paid (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) :
    (plan A w B).2 ≤ bound n B (demands A w).length
      (allowedCorridorArcs A (demands A w) (zeros A w)).length := by
  have paid := prepareFlagged_paid A w (cutoff B) 1 (2^B) (cutoff_value B)
    (by omega : 1 ≤ B+3) (fun s t => stored_mono (fit s t) (by omega)) (cutoff_fit B)
  rw [light_eq A w fit] at paid
  exact Nat.add_le_add_right (Nat.add_le_add_right paid _) _

end DirectedFlowCutGap.MeasuredZeroPricePlan
