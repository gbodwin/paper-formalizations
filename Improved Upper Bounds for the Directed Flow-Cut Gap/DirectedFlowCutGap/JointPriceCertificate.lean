import DirectedFlowCutGap.ComputedPriceLower

/-! The same joint list and finite-tape draw can use the stronger lower
bound. All comparisons with the original budget are explicit. -/
namespace DirectedFlowCutGap.JointPriceCertificate
open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight)
open ShortFamilyOriginalFactor (factor)
open ShortPriceMass (mass)
open ShortFamilySearch (run)
open ComputedPriceLower (certified valid automatic)
open JointShortList (Law both original_of_level)
open JointShortCertificate (check check_iff)
open MeasuredRescaleWire (unpack)
variable {n : ℕ}

def passes (A : Adjacency n) (w : Weights n) : Bool :=
  check A w (JointShortList.run A w) (certified A w (2*n))

theorem sound (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (ok : passes A w = true) : Law A w (8*(factor A w : ℝ)) := by
  apply ((check_iff pos A w (certified A w (2*n))).mp ok).mono
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (valid A w (by omega) (by omega))) (by norm_num)

theorem previous (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (ok : check A w (JointShortList.run A w) (RationalGuardedLargeBudgetEdgeFamily.certifiedLower A w) = true) :
    passes A w = true := by
  apply (check_iff pos A w (certified A w (2*n))).mpr
  apply ((check_iff pos A w _).mp ok).mono
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left ..)) (by norm_num)

theorem of_tail (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (small : let k := (run A w (2*n)).level - 1
             (k : ℚ≥0) * mass A w (2*n) k ≤ 1) : passes A w = true := by
  have h : ((run A w (2*n)).level : ℝ) ≤ 2 * (certified A w (2*n) : ℝ) := by
    exact_mod_cast automatic (A:=A) (w:=w) (T:=2*n) small
  apply (check_iff pos A w (certified A w (2*n))).mpr
  exact (both pos A w).2.2.mono (by linarith)

theorem of_original_tail (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (small : (2*(factor A w : ℝ)) * (mass A w (2*n) (2*factor A w) : ℝ) ≤ 1) :
    Law A w (8*(factor A w : ℝ)) := by
  apply original_of_level pos
  apply ShortPriceMass.level_bound (by omega) (by omega)
  push_cast
  have charged := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) (factor A w))
  linarith

theorem obstruction (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (miss : passes A w = false) :
    let k := (run A w (2*n)).level - 1
    1 < (k : ℚ≥0) * mass A w (2*n) k ∧
    ∀ a < (run A w (2*n)).level,
      (a : ℝ)/(1+(a : ℝ)*(mass A w (2*n) a : ℝ)) < (factor A w : ℝ) := by
  refine ⟨lt_of_not_ge (fun h => ?_),fun a ha => ShortPriceMass.lower (by omega) (by omega) ha⟩
  have yes := of_tail pos (A:=A) (w:=w) h
  rw [miss] at yes
  contradiction

theorem fair {source : BinaryArithmetic.Bits} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,A,w⟩) (ok : passes A w = true) (e : Edge n) :
    BinaryJointDraw.deletion source e ≤ 16*(factor A w : ℝ)*(originalWeight A w e : ℝ) := by
  simp only [BinaryJointDraw.deletion,BinaryJointDraw.draw_eq]
  exact JointShortDraw.transfer parsed (sound e.1.pos ok) e

end DirectedFlowCutGap.JointPriceCertificate
