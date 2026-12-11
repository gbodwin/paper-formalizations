import DirectedFlowCutGap.RationalHorizonSourceBudget

/-! Bound the two fallback histories' actual horizons with the existing
literal source polynomial. -/
namespace DirectedFlowCutGap.MeasuredFallbackHorizonBound

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge arcSet)
open RationalWeakFamily (edgeRounds edgeMagnitude)
open RationalHorizonSourceBudget (budget horizon_le_source_budget_at_scale)

theorem processed {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    edgeRounds n (originalTotal A w) ≤ budget source.length := by
  by_cases zero : n=0
  · subst n
    simp [edgeRounds,budget]
  have positive : 0 < n := Nat.pos_of_ne_zero zero
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have scale : n ≤ source.length*source.length := (Nat.le_mul_of_pos_right n positive).trans (Nat.mul_le_mul dim dim)
  have mass : originalTotal A w ≤ 2*(n : ℚ≥0)*originalTotal A w+(n : ℚ≥0)^2 := by
    have one : (1 : ℚ≥0) ≤ (n : ℚ≥0) := by exact_mod_cast positive
    calc
      _ = 1*originalTotal A w := (one_mul _).symm
      _ ≤ (2*(n : ℚ≥0))*originalTotal A w := mul_le_mul_of_nonneg_right
        (one.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) zero_le
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have compared : edgeRounds n (originalTotal A w) ≤ RationalOriginalEdgeFamily.horizon A w (n : ℚ≥0) n := by
    have magnitude : edgeMagnitude n (originalTotal A w) ≤
        edgeMagnitude n (2*(n : ℚ≥0)*originalTotal A w+(n : ℚ≥0)^2) := by
      unfold edgeMagnitude
      gcongr
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.ceil_mono magnitude))) 1
  exact compared.trans (horizon_le_source_budget_at_scale decoded le_rfl scale)

theorem scale_le {n length factor : Nat} (A : Adjacency n) (w : Weights n)
    (dim : n ≤ length) (factorSmall : factor ≤ n) :
    RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0) ≤ length*length := by
  by_cases zero : n=0
  · subst n
    have factorZero : factor=0 := Nat.eq_zero_of_le_zero factorSmall
    subst factor
    simp [RationalOriginalEdgeFamily.chooseScale,RationalOriginalEdgeFamily.lightMass]
  have positive : 0 < n := Nat.pos_of_ne_zero zero
  have scale : n ≤ length*length := (Nat.le_mul_of_pos_right n positive).trans (Nat.mul_le_mul dim dim)
  have cap : (arcSet A).card ≤ length*length := by
    refine (Finset.card_le_univ (arcSet A)).trans ?_
    simpa only [Edge,Fintype.card_prod,Fintype.card_fin] using Nat.mul_le_mul dim dim
  unfold RationalOriginalEdgeFamily.chooseScale
  split
  · exact scale
  · exact max_le (positive.trans_le scale) cap

theorem original {source : Bits} {n factor : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (factorSmall : factor ≤ n) :
    RationalOriginalEdgeFamily.horizon A w (factor : ℚ≥0)
      (RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0)) ≤ budget source.length :=
  horizon_le_source_budget_at_scale decoded factorSmall
    (scale_le A w (MeasuredRescaleWire.unpack_fields decoded).1 factorSmall)

end DirectedFlowCutGap.MeasuredFallbackHorizonBound
