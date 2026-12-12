import DirectedFlowCutGap.JointPriceCertificate

/-! An unconditional marginal guarantee at the original budget. Its
additional multiplier is an observed rational-mass ceiling. -/
namespace DirectedFlowCutGap.ObservedPriceLoss
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortFamilyOriginalFactor (factor)
open ShortFamilySearch (run)
open ShortPriceMass (mass lower)
open ShortListPrices (freq)
open ShortListTrial (ban)
open ShortFamilyBenchmark (target)
open JointShortList (Law both)
open MeasuredRescaleWire (unpack)
variable {n : ℕ}

def penalty (A : Adjacency n) (w : Weights n) (T a : ℕ) : ℕ :=
  ⌈(a : ℚ≥0) * mass A w T a⌉₊

def overhead (A : Adjacency n) (w : Weights n) (T : ℕ) : ℕ :=
  1 + penalty A w T ((run A w T).level - 1)

theorem penalty_le (A : Adjacency n) (w : Weights n) (T a : ℕ) :
    penalty A w T a ≤ ⌈((ban (target A w a) T).card : ℚ≥0) / (T : ℚ≥0)⌉₊ := by
  apply Nat.ceil_mono
  rw [mass,Finset.mul_sum]
  calc
    _ ≤ ∑ _e ∈ ban (target A w a) T, (T : ℚ≥0)⁻¹ :=
      Finset.sum_le_sum fun e he => (show target A w a e < _ from (Finset.mem_filter.mp he).2).le
    _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]

theorem integer_lower {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (size : n ≤ T) (pos : 0 < T) (below : a < (run A w T).level) :
    a+1 ≤ (1 + penalty A w T a) * factor A w := by
  have h := lower size pos below
  rw [div_lt_iff₀ (by positivity)] at h
  have round : (a : ℝ) * (mass A w T a : ℝ) ≤ (penalty A w T a : ℝ) := by
    have q := NNRat.cast_le (K:=ℝ) |>.mpr (Nat.le_ceil ((a : ℚ≥0)*mass A w T a))
    simpa only [NNRat.cast_mul,NNRat.cast_natCast,penalty] using q
  have result := h.trans_le (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) round) (Nat.cast_nonneg _))
  rw [mul_comm] at result
  exact_mod_cast result

theorem level (A : Adjacency n) (w : Weights n) {T : ℕ} (size : n ≤ T) (pos : 0 < T) :
    (run A w T).level ≤ overhead A w T * factor A w := by
  unfold overhead
  cases h : (run A w T).level with
  | zero => exact Nat.zero_le _
  | succ a => exact integer_lower size pos (show a < (run A w T).level by omega)

theorem uniform (A : Adjacency n) (w : Weights n) {T : ℕ} (size : n ≤ T) (pos : 0 < T)
    (e : Edge n) :
    freq (run A w T).value e ≤ 4 * (overhead A w T : ℝ) * (factor A w : ℝ) *
      (originalWeight A w e : ℝ) := by
  refine ((ShortFamilySearch.guaranteed A w size pos).2.1.2.2.2 e).trans ?_
  rw [target,NNRat.cast_mul,NNRat.cast_natCast,← mul_assoc, mul_assoc (4 : ℝ) (overhead A w T : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (NNRat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast level A w size pos) (by norm_num)

theorem joint (pos : 0 < n) (A : Adjacency n) (w : Weights n) :
    Law A w (4*(overhead A w (2*n) : ℝ)*(factor A w : ℝ)) := by
  apply (both pos A w).2.2.mono
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    exact_mod_cast level A w (T:=2*n) (by omega) (by omega)) (by norm_num)

theorem fair {source : BinaryArithmetic.Bits} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,A,w⟩) (e : Edge n) :
    BinaryJointDraw.deletion source e ≤ 8*(overhead A w (2*n) : ℝ)*(factor A w : ℝ)*
      (originalWeight A w e : ℝ) := by
  simp only [BinaryJointDraw.deletion,BinaryJointDraw.draw_eq]
  have law : Law A w (8*((overhead A w (2*n) : ℝ)*factor A w / 2)) :=
    (joint e.1.pos A w).mono (le_of_eq (by ring))
  exact (JointShortDraw.transfer parsed law e).trans_eq (by ring)

end DirectedFlowCutGap.ObservedPriceLoss
