import DirectedFlowCutGap.StreamResidualWire

/-! Transfer the exact optional wire result for every tape, hence also
validity for sufficient tapes and the original-total fair marginal. -/
namespace DirectedFlowCutGap.StreamResidualLaw
open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open StreamResidualWire (draw draw_eq)
open ForwardFactorDraw (bitsNeeded)
open FiniteAmplification (probability)
open ExactFlowCutGap (efg)

theorem unchanged (source tape : Bits) :
    (draw source tape).1 = (BinaryResidualDraw.draw source tape).1 :=
  (draw_eq source tape).trans (EmittedResidualLaw.unchanged source tape)

theorem malformed {source : Bits} (bad : unpack source = none) (tape : Bits) :
    (draw source tape).1 = none ∧ bitsNeeded source = 0 := by
  rw [draw_eq]
  exact EmittedResidualLaw.malformed bad tape

theorem draw_enough {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (consumed : ℕ), (draw source tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  rw [draw_eq]
  exact EmittedResidualLaw.draw_enough parsed tape enough

theorem fair_marginal {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (e : Edge n) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape).1))
        (fun out => out.elim False (fun X => e ∈ X)) ≤ 80*(f : ℝ)*(weights w e : ℝ) := by
  simp only [draw_eq]
  exact EmittedResidualLaw.fair_marginal parsed e

open Polynomial
open PrunedSourceBudget (perTree exponent)
open PrunedSearchSupport (support)

theorem draw_bound : ∃ q : Polynomial ℕ, ∀ source tape,
    (draw source tape).2 ≤ q.eval source.length+2^(exponent source)*perTree.eval source.length := by
  obtain ⟨p,cover⟩ := StreamFamilyPolynomial.polynomial
  obtain ⟨q,prev⟩ := EmittedResidualLaw.draw_bound
  refine ⟨q+StoredResidualCost.extra p,fun source tape => ?_⟩
  rw [eval_add]
  have fee := (StreamResidualWire.draw_spec cover source tape).2
  have cap := prev source tape
  omega

theorem draw_support : ∃ q : Polynomial ℕ, ∀ {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n},
    unpack source = some ⟨n,(A,w)⟩ → ∀ tape,
    (draw source tape).2 ≤ q.eval source.length+2^((support A w).card+1)*perTree.eval source.length := by
  obtain ⟨q,bound⟩ := draw_bound
  exact ⟨q,fun {_ _ _ _} parsed tape => (bound _ tape).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (PrunedSourceBudget.support_bound parsed))) _)⟩

theorem draw_log (k : ℕ) : ∃ q : Polynomial ℕ, ∀ {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n},
    unpack source = some ⟨n,(A,w)⟩ →
    (support A w).card ≤ k*(source.length+1).log2 → ∀ tape, (draw source tape).2 ≤ q.eval source.length := by
  obtain ⟨p,cover⟩ := StreamFamilyPolynomial.polynomial
  obtain ⟨q,prev⟩ := EmittedResidualLaw.draw_log k
  refine ⟨q+StoredResidualCost.extra p,fun {source n A w} parsed few tape => ?_⟩
  rw [eval_add]
  exact (StreamResidualWire.draw_spec cover source tape).2.trans (Nat.add_le_add_right (prev parsed few tape) _)

end DirectedFlowCutGap.StreamResidualLaw
