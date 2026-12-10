import DirectedFlowCutGap.BinaryRationalNormalize
import DirectedFlowCutGap.RationalOriginalEdgeFamily

/-! Derive stored field widths for the rational parameters of both
fallback histories from the exact factor and the graph dimension. -/
namespace DirectedFlowCutGap.MeasuredFallbackParameterWidths

open scoped NNRat
open BinaryRational (Fraction StoredBounded)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge arcSet)
open RawNonnegativeRational (Code)

def word (x : ℚ≥0) : Fraction := (BinaryRawRational.encode (Code.ofNNRat x)).1

private theorem nat_code_fit (k : Nat) : (Code.ofNat k).Bounded k :=
  ⟨k.lt_two_pow_self.le,Nat.one_le_two_pow⟩

private theorem word_fit {x : ℚ≥0} {code : Code} {B : Nat} (value : code.value=x) (fit : code.Bounded B) :
    StoredBounded (word x) (B+1) := by
  have normal := BinaryRationalNormalize.normalize_width fit
  rw [BinaryRationalNormalize.normalize_value,value] at normal
  exact BinaryRawRational.encode_width normal

theorem nat_fit (k : Nat) : StoredBounded (word (k : ℚ≥0)) (k+1) :=
  word_fit (Code.value_ofNat k) (nat_code_fit k)

theorem inverse_fit (k : Nat) : StoredBounded (word ((k : ℚ≥0)⁻¹)) (k+1) := by
  let raw := Code.one.div (Code.ofNat k)
  have value : raw.value=(k : ℚ≥0)⁻¹ := by
    simp only [raw,Code.value_div,Code.value_one,Code.value_ofNat,one_div]
  have one : Code.one.Bounded 0 := ⟨le_rfl,le_rfl⟩
  have rawFit : raw.Bounded k := by simpa only [Nat.zero_add] using Code.bounded_div one (nat_code_fit k)
  exact word_fit value rawFit

theorem floor_fit (k factor : Nat) :
    StoredBounded (word (RationalOriginalEdgeFamily.floor k (factor : ℚ≥0))) (4*factor*k+1) := by
  simpa only [RationalOriginalEdgeFamily.floor,Nat.cast_mul,Nat.cast_ofNat] using inverse_fit (4*factor*k)

theorem rate_fit (factor : Nat) : StoredBounded (word (2*(factor : ℚ≥0))) (2*factor+1) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using nat_fit (2*factor)

theorem step_fit (k : Nat) : StoredBounded (word (RationalOriginalEdgeFamily.scale k)) (2*k+1) := by
  simpa only [RationalOriginalEdgeFamily.scale,Nat.cast_mul,Nat.cast_ofNat] using inverse_fit (2*k)

theorem scale_le {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0) ≤ n*n+n+1 := by
  have arcs : (arcSet A).card ≤ n*n := by
    simpa only [Edge,Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ (arcSet A)
  unfold RationalOriginalEdgeFamily.chooseScale
  split
  · omega
  · exact max_le (by omega) (by omega)

def width (n : Nat) : Nat := 4*(n+1)*(n*n+n+1)+4

theorem original {n factor : Nat} (A : Adjacency n) (w : Weights n) (factor_le : factor ≤ n) :
    let α : ℚ≥0 := factor
    let k := RationalOriginalEdgeFamily.chooseScale A w α
    StoredBounded (word α) (width n) ∧
    StoredBounded (word (RationalOriginalEdgeFamily.floor n α)) (width n) ∧
    StoredBounded (word (RationalOriginalEdgeFamily.floor k α)) (width n) ∧
    StoredBounded (word (2*α)) (width n) ∧
    StoredBounded (word (RationalOriginalEdgeFamily.scale k)) (width n) := by
  let k := RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)
  let cap := n*n+n+1
  have k_le : k ≤ cap := scale_le A w factor
  have n_le : n ≤ cap := by dsimp [cap]; omega
  have alpha_le : factor ≤ n+1 := factor_le.trans (Nat.le_succ n)
  have whole (s : Nat) (le : s ≤ cap) : 4*factor*s+1 ≤ width n :=
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 4 alpha_le) le) 1).trans (Nat.add_le_add_left (by decide) _)
  have linear (s : Nat) (le : s ≤ cap) : 2*s+1 ≤ width n := by
    have h : 2*s ≤ (4*(n+1))*cap := Nat.mul_le_mul (by omega) le
    exact (Nat.add_le_add_right h 1).trans (Nat.add_le_add_left (by decide) _)
  exact ⟨BinaryFractionalWalkBounds.stored_mono (nat_fit factor) ((by omega : factor+1 ≤ 2*factor+1).trans
      (linear factor (factor_le.trans n_le))),
    BinaryFractionalWalkBounds.stored_mono (floor_fit n factor) (whole n n_le),
    BinaryFractionalWalkBounds.stored_mono (floor_fit k factor) (whole k k_le),
    BinaryFractionalWalkBounds.stored_mono (rate_fit factor) (linear factor (factor_le.trans n_le)),
    BinaryFractionalWalkBounds.stored_mono (step_fit k) (linear k k_le)⟩

theorem processed {n factor : Nat} (factor_le : factor ≤ n) :
    StoredBounded (word ((n : ℚ≥0)⁻¹)) (2*n+1) ∧
    StoredBounded (word (factor : ℚ≥0)) (2*n+1) ∧
    StoredBounded (word ((2*(n : ℚ≥0))⁻¹)) (2*n+1) := by
  refine ⟨BinaryFractionalWalkBounds.stored_mono (inverse_fit n) (by omega),
    BinaryFractionalWalkBounds.stored_mono (nat_fit factor) (by omega),?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using inverse_fit (2*n)

end DirectedFlowCutGap.MeasuredFallbackParameterWidths
