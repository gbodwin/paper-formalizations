import DirectedFlowCutGap.RationalHorizonEdgeWire

/-! The positive-arc fallback caps the number of rounds by a polynomial
in the length of the literal threshold frame, independent of its adaptive
numerical precision. -/
namespace DirectedFlowCutGap.RationalHorizonSourceBudget

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalOriginalEdgeFamily (horizon)
open RationalPositiveArcEdgeFamily (count)
open RationalWeakFamily (History edgeRounds edgeMagnitude)
open RawNonnegativeRational (Code)
open MeasuredAdaptiveBudgetArithmetic (total totalWidth)
open ExactFlowCutGap (efg)

private theorem natural_fits (n : Nat) : (Code.ofNat n).Bounded n :=
  ⟨n.lt_two_pow_self.le, Nat.one_le_two_pow⟩

private theorem two_fits : (Code.ofNat 2).Bounded 1 :=
  ⟨by decide, by decide⟩

private theorem edgeRounds_width (m B : Nat) (W : Code) (fits : W.Bounded B) :
    edgeRounds m W.value ≤ 2 * m * (m + (1 + B + m + 1) + 2) + 1 := by
  let doubled := (Code.ofNat 2).mul W
  let shifted := doubled.add (Code.ofNat m)
  let magnitude := (Code.ofNat m).mul shifted
  have doubledFit : doubled.Bounded (1 + B) := Code.bounded_mul two_fits fits
  have shiftedFit : shifted.Bounded (1 + B + m + 1) := Code.bounded_add doubledFit (natural_fits m)
  have magFit : magnitude.Bounded (m + (1 + B + m + 1)) := Code.bounded_mul (natural_fits m) shiftedFit
  have magValue : magnitude.value = edgeMagnitude m W.value := by
    simp [magnitude, shifted, doubled, edgeMagnitude]
  have ceilingSize : magnitude.ceil.size ≤ m + (1 + B + m + 1) + 2 := by
    have small : magnitude.ceil ≤ 2 ^ (m + (1 + B + m + 1) + 1) := by
      unfold Code.ceil
      exact ((Nat.div_le_self ..).trans (Nat.sub_le ..)).trans (Code.ceiling_intermediate magFit)
    exact (Nat.size_le_size small).trans_eq Nat.size_pow
  rw [RationalWeakFamily.edgeRounds, ← magValue, ← Code.ceil_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ceilingSize) 1

private theorem count_bound {n : Nat} (vertices : 0 < n) (A : Adjacency n) (w : Weights n) :
    count A w ≤ n*n := by
  unfold count
  refine max_le (Nat.mul_pos vertices vertices) ?_
  exact (Finset.card_le_univ _).trans_eq (by simp [Edge])

private def massWidth (n fit : Nat) : Nat := 1 + n + fit + (n + n) + 1

def budget (length : Nat) : Nat :=
  let arcs := length * length
  2 * arcs * (arcs + (1 + massWidth length (totalWidth length length) + arcs + 1) + 2) + 1

noncomputable def sourcePolynomial : Polynomial Nat :=
  let L : Polynomial Nat := Polynomial.X
  let arcs := L*L
  let total := arcs*(L+2)+1
  let mass := 1+L+total+(L+L)+1
  2*arcs*(arcs+(1+mass+arcs+1)+2)+1

theorem sourcePolynomial_eval (length : Nat) :
    sourcePolynomial.eval length = budget length := by
  simp only [sourcePolynomial, budget, massWidth, totalWidth, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]

/-- The source envelope applies to any proved factor and candidate scale in the displayed ranges. -/
theorem horizon_le_source_budget_at_scale {source : Bits} {n α scale : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (factorSmall : α ≤ n) (arcs : scale ≤ source.length * source.length) :
    horizon A w (α : ℚ≥0) scale ≤ budget source.length := by
  let mass := (total A w).1
  let L := source.length
  let B := totalWidth n L
  let enlarged := ((Code.ofNat 2).mul (Code.ofNat α)).mul mass |>.add ((Code.ofNat n).mul (Code.ofNat n))
  have factorFit : (Code.ofNat α).Bounded n := Code.bounded_mono (natural_fits α) factorSmall
  obtain ⟨dim, fields⟩ := MeasuredRescaleWire.unpack_fields decoded
  have massFit : mass.Bounded B := MeasuredAdaptiveBudgetArithmetic.total_width A w fields
  have fits : enlarged.Bounded (massWidth n B) :=
    Code.bounded_add (Code.bounded_mul (Code.bounded_mul two_fits factorFit) massFit)
      (Code.bounded_mul (natural_fits n) (natural_fits n))
  have enlargedValue : enlarged.value = 2 * (α : ℚ≥0) * originalTotal A w + (n : ℚ≥0)^2 := by
    simp [enlarged, mass, MeasuredAdaptiveBudgetArithmetic.total_value, pow_two]
  rw [horizon, ← enlargedValue]
  refine (edgeRounds_width scale (massWidth n B) enlarged fits).trans ?_
  have widths : massWidth n B ≤ massWidth L (totalWidth L L) := by
    unfold massWidth B totalWidth
    gcongr
  unfold budget
  dsimp only
  gcongr

theorem horizon_le_source_budget {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    horizon A w (α : ℚ≥0) (count A w) ≤ budget source.length := by
  have dimension := (MeasuredRescaleWire.unpack_fields decoded).1
  exact horizon_le_source_budget_at_scale decoded
    ((ExactFlowCutGap.efg_le_path_length _ _).trans (Nat.sub_le _ _))
    ((count_bound vertices A w).trans (Nat.mul_le_mul dimension dimension))

theorem prepare_length_bound {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    ∃ H : History (Edge n), RationalHorizonEdgeWire.prepare source = some ⟨n, H⟩ ∧
      0 < H.cuts.length ∧ H.cuts.length ≤ budget source.length := by
  obtain ⟨H, prepared, positive, size, _, _⟩ := RationalHorizonEdgeWire.prepare_spec vertices decoded
  refine ⟨H, prepared, positive, size.trans ?_⟩
  exact (min_le_right _ _).trans (horizon_le_source_budget vertices decoded)

end DirectedFlowCutGap.RationalHorizonSourceBudget
