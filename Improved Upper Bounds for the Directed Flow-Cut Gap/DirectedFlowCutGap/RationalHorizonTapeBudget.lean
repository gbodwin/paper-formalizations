import DirectedFlowCutGap.RationalHorizonSourceBudget

/-! Bound the precision used by the chosen tuned branch, and the number
of fair bits needed by the literal draw. -/
namespace DirectedFlowCutGap.RationalHorizonTapeBudget

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalOriginalEdgeFamily (horizon)
open RationalPositiveArcEdgeFamily (count)
open RationalWeakFamily (History edgeRounds edgeMagnitude)
open UniversalEdgeBudgetProfile (build choosePrecision)
open ExactFlowCutGap (efg)
open RationalHorizonSourceBudget (budget)

private theorem rounds_cover_argument (m : Nat) (W : ℚ≥0) : m ≤ edgeRounds m W := by
  by_cases zero : m = 0
  · simp [zero]
  · have mp : 0 < m := Nat.pos_of_ne_zero zero
    have magnitude : 0 < edgeMagnitude m W := by
      unfold edgeMagnitude
      positivity
    have ceil : 0 < ⌈edgeMagnitude m W⌉₊ := Nat.ceil_pos.mpr magnitude
    have width : 1 ≤ (⌈edgeMagnitude m W⌉₊).size :=
      (Nat.size_le_size (show 1 ≤ ⌈edgeMagnitude m W⌉₊ from ceil))
    have lower := Nat.mul_le_mul_left (2*m) width
    simp only [Nat.mul_one] at lower
    unfold edgeRounds
    omega

theorem precision_le_when_tuned {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    let W := originalTotal A w
    let k := choosePrecision (build n) W
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    edgeRounds (n*k) W ≤ horizon A w (α : ℚ≥0) (count A w) → k ≤ budget source.length := by
  dsimp only
  intro shorter
  let k := choosePrecision (build n) (originalTotal A w)
  calc
    k ≤ n*k := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right k vertices)
    _ ≤ edgeRounds (n*k) (originalTotal A w) := rounds_cover_argument _ _
    _ ≤ _ := shorter.trans (RationalHorizonSourceBudget.horizon_le_source_budget vertices decoded)

theorem draw_bit_bound {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    ∃ H : History (Edge n), RationalHorizonEdgeWire.prepare source = some ⟨n, H⟩ ∧
      ∀ (trials : Nat) (tape : Bits),
        trials * FairBitWords.width H.cuts.length ≤ tape.length →
        ∃ cut paid used,
          RationalHorizonEdgeWire.draw source trials tape = some ⟨n, some ((cut, paid), (tape.drop used, used))⟩ ∧
            used ≤ trials * (budget source.length + 1) := by
  obtain ⟨H, prepared, _, length⟩ := RationalHorizonSourceBudget.prepare_length_bound vertices decoded
  refine ⟨H, prepared, fun trials tape enough => ?_⟩
  obtain ⟨cut, paid, used, result, consumed⟩ := RationalHorizonEdgeWire.draw_used prepared trials tape enough
  refine ⟨cut, paid, used, result, consumed.trans (Nat.mul_le_mul_left trials ?_)⟩
  unfold FairBitWords.width
  exact Nat.add_le_add_right ((Nat.log2_le_self _).trans length) 1

end DirectedFlowCutGap.RationalHorizonTapeBudget
