import DirectedFlowCutGap.WeakDecompositionDyadicProfile
import DirectedFlowCutGap.RationalLargeBudgetEdgeFamilyDyadic
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

/-! Check the dyadic hypothesis on the decoded original weight before
running the short-family sampler on the literal tape. -/
namespace DirectedFlowCutGap.RationalStableDyadicEdgeWire

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalLargeBudgetEdgeFamily (family)
open ExactFlowCutGap

def qualifies (n : Nat) (W : ℚ≥0) : Bool := decide (0 < n) && rationalDyadicStable n W

theorem qualifies_spec {n : Nat} {W : ℚ≥0} (accepted : qualifies n W = true) :
    0 < n ∧ ∃ i : Nat, (2 : ℝ≥0)^i ≤ (W : ℝ≥0) ∧ (W : ℝ≥0) ≤ (2 : ℝ≥0)^(i + 1) ∧
      efg n ((2 : ℝ≥0)^(i + 2)) ≤ 2 * efg n ((2 : ℝ≥0)^i) := by
  simp only [qualifies, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨positive, band⟩ := accepted
  obtain ⟨one, outside⟩ := (rationalDyadicStable_eq n W).mp band
  obtain ⟨lower, upper⟩ := dyadicBand_bounds one
  have compare := not_lt.mp (fun grows => outside ((mem_exceptionalDyadicBands n _).mpr grows))
  exact ⟨positive, _, lower, upper.le, compare⟩

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n, A, w⟩ =>
    if qualifies n (originalTotal A w) then some ⟨n, RationalLargeBudgetEdgeFamilyTape.draw A w trials tape⟩
    else none

theorem draw_unpacked {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) (trials : Nat) (tape : Bits) :
    draw source trials tape = if qualifies n (originalTotal A w) then
      some ⟨n, RationalLargeBudgetEdgeFamilyTape.draw A w trials tape⟩ else none := by
  simp only [draw, decoded, Option.bind_some]

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (trials : Nat) (tape : Bits) : draw source trials tape = none := by
  simp only [draw, invalid, Option.bind_none]

theorem family_spec {n : Nat} (A : Adjacency n) (w : Weights n)
    (accepted : qualifies n (originalTotal A w) = true) :
    let cuts := (family A w).cuts
    0 < cuts.length ∧ cuts.length ≤ RationalWeakFamily.edgeRounds n (originalTotal A w) ∧
      (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨positive, i, lower, upper, stable⟩ := qualifies_spec accepted
  rw [RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast] at lower upper
  exact RationalLargeBudgetEdgeFamily.family_in_stable_dyadic_band positive A w i lower upper stable

theorem draw_used {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (accepted : qualifies n (originalTotal A w) = true) (trials : Nat) (tape : Bits)
    (enough : trials * FairBitWords.width (family A w).cuts.length ≤ tape.length) :
    ∃ cut paid used, draw source trials tape = some ⟨n, some ((cut, paid), (tape.drop used, used))⟩ ∧
      used ≤ trials * FairBitWords.width (family A w).cuts.length := by
  obtain ⟨cut, paid, used, result, bounded⟩ := RationalLargeBudgetEdgeFamilyTape.draw_used A w trials tape enough
  exact ⟨cut, paid, used, by rw [draw_unpacked decoded, ite_eq_left accepted, result], bounded⟩

theorem draw_valid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (accepted : qualifies n (originalTotal A w) = true)
    {trials paid used : Nat} {tape rest : Bits} {cut : Finset (Edge n)}
    (result : draw source trials tape = some ⟨n, some ((some cut, paid), (rest, used))⟩) : Good A w cut := by
  have observed := result
  rw [draw_unpacked decoded, ite_eq_left accepted] at observed
  have exactDraw : RationalLargeBudgetEdgeFamilyTape.draw A w trials tape = some ((some cut, paid), (rest, used)) :=
    eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj observed)).2
  exact RationalLargeBudgetEdgeFamilyTape.draw_valid (qualifies_spec accepted).1 A w exactDraw

theorem draw_law {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (accepted : qualifies n (originalTotal A w) = true) (trials : Nat) :
    let cuts := (family A w).cuts
    let q := trials * FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have visible (tape : Bits) : cutOutput n (draw source trials tape) =
      ((RationalLargeBudgetEdgeFamilyTape.draw A w trials tape).map fun out => out.1.1).join := by
    simp [draw_unpacked decoded, accepted, cutOutput]
  simp only [visible]
  exact RationalLargeBudgetEdgeFamilyTape.draw_law_from_marginal A w trials _ (family_spec A w accepted).2.2.2

end DirectedFlowCutGap.RationalStableDyadicEdgeWire
