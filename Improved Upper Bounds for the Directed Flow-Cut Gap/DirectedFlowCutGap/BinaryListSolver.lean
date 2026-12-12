import DirectedFlowCutGap.BinaryResidualDraw

/-! Endpoints for the graph solver with explicit binary list access.
The budget here is a recorded-work bound for the instrumented routines. -/
namespace DirectedFlowCutGap.BinaryListSolver
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open FiniteAmplification (probability)
open ExactFlowCutGap (efg)
open ForwardFactorDraw (bitsNeeded)
open BinaryResidualDraw (draw draw_eq refine_draw)

theorem malformed {source : Bits} (bad : unpack source = none) (tape : Bits) :
    (draw source tape).1 = none ∧ bitsNeeded source = 0 := by
  rw [draw_eq]
  exact ForwardFactorDraw.malformed bad tape

theorem draw_enough {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (consumed : ℕ), (draw source tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  rw [draw_eq]
  exact ForwardFactorDraw.draw_enough parsed tape enough

theorem fair_marginal {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (e : Edge n) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape).1))
        (fun out => out.elim False (fun X => e ∈ X)) ≤ 80*(f : ℝ)*(weights w e : ℝ) := by
  simp only [draw_eq]
  exact ForwardFactorDraw.fair_marginal parsed e

open PrunedSourceBudget (base perTree exponent)
open PrunedSearchSupport (support)
open RowPreparationBound (overhead)
open MeasuredRoundTrial (polynomial)
open DeferredLiftDraw (extra)

theorem draw_bound (source tape : Bits) :
    (draw source tape).2 ≤ 5*((base+overhead+polynomial+extra+ForwardFactorBudget.polynomial).eval
      source.length + 2^(exponent source)*perTree.eval source.length) :=
  (refine_draw source tape).2.trans (Nat.mul_le_mul_left 5 (ForwardFactorDraw.draw_bound source tape))

theorem draw_support {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) :
    (draw source tape).2 ≤ 5*((base+overhead+polynomial+extra+ForwardFactorBudget.polynomial).eval
      source.length + 2^((support A w).card+1)*perTree.eval source.length) :=
  (refine_draw source tape).2.trans (Nat.mul_le_mul_left 5 (ForwardFactorDraw.draw_support parsed tape))

theorem draw_log {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (k : ℕ)
    (few : (support A w).card ≤ k*(source.length+1).log2) :
    (draw source tape).2 ≤ 5*
      (base+MeasuredLogSearch.treeCap k*perTree+overhead+polynomial+extra+ForwardFactorBudget.polynomial).eval source.length :=
  (refine_draw source tape).2.trans (Nat.mul_le_mul_left 5 (ForwardFactorDraw.draw_log parsed tape k few))

end DirectedFlowCutGap.BinaryListSolver
