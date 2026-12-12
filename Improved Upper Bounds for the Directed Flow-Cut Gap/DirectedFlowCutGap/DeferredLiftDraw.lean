import DirectedFlowCutGap.DeferredLiftScan

/-! Pick a residual family member with the original fair-tape procedure.
Only the chosen entry is merged with the paid mask and serialized. -/
namespace DirectedFlowCutGap.DeferredLiftDraw

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open DeferredLiftScan (solve solve_spec recover cap cap_eval)
open DeferredLiftTrial (materialize)
open SelectedResidualDraw (drawCuts draw_spec)
open SelectedResidualMask (budget budget_mono budget_eval)
open FiniteAmplification (probability)
open ExactFlowCutGap (efg)

def bitsNeeded (source : Bits) : ℕ :=
  match (solve source).1 with
  | none => 0
  | some ⟨_,_,_,L⟩ => DefaultFamilySampler.tapeBudget L.length

def draw (source tape : Bits) : Option Bits × ℕ :=
  let built := solve source
  match built.1 with
  | none => (none,built.2+1)
  | some ⟨_,_,paid,L⟩ =>
    let out := drawCuts paid L tape
    (out.1,built.2+out.2+1)

theorem bits_eq (source : Bits) : bitsNeeded source = MeasuredRoundDraw.bitsNeeded source := by
  simp only [bitsNeeded,MeasuredRoundDraw.bitsNeeded,← (solve_spec source).1]
  cases (solve source).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,a,paid,L⟩ := result
    simp only [Option.map_some,recover,materialize,List.length_map]

theorem draw_specification (source tape : Bits) :
    (draw source tape).1 = (MeasuredRoundDraw.draw source tape).1 ∧
    (draw source tape).2 ≤ (MeasuredRoundDraw.draw source tape).2+
      (cap source.length+budget source.length) := by
  obtain ⟨same,cost,dim⟩ := solve_spec source
  simp only [draw,MeasuredRoundDraw.draw,← same]
  cases hit : (solve source).1 with
  | none =>
    dsimp only [Option.map_none]
    exact ⟨rfl,by omega⟩
  | some result =>
    obtain ⟨n,a,paid,L⟩ := result
    have inside : n ≤ source.length := dim _ hit
    obtain ⟨value,bound⟩ := draw_spec paid L tape
    have more := budget_mono inside
    dsimp only [Option.map_some,recover,materialize]
    refine ⟨value,?_⟩
    change (solve source).2+(drawCuts paid L tape).2+1 ≤
      (MeasuredRoundScan.solve source).2+
        (AddressedRationalCycleWire.drawCuts (L.map (SelectedResidualDraw.lift paid)) tape).2+1+_
    omega

theorem draw_eq (source tape : Bits) :
    (draw source tape).1 = (MeasuredRoundDraw.draw source tape).1 :=
  (draw_specification source tape).1

theorem malformed {source : Bits} (bad : unpack source = none) (tape : Bits) :
    (draw source tape).1 = none ∧ bitsNeeded source = 0 := by
  rw [draw_eq,bits_eq]
  exact MeasuredRoundDraw.malformed bad tape

theorem draw_enough {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (consumed : ℕ), (draw source tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  rw [bits_eq] at enough
  rw [draw_eq,bits_eq]
  exact MeasuredRoundDraw.draw_enough parsed tape enough

theorem fair_marginal {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (e : Edge n) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape).1))
        (fun out => out.elim False (fun X => e ∈ X)) ≤ 80*(f : ℝ)*(weights w e : ℝ) := by
  simp only [bits_eq,draw_eq]
  exact MeasuredRoundDraw.fair_marginal parsed e

open Polynomial in
noncomputable def extra : Polynomial ℕ := cap X + budget X

theorem extra_eval (x : ℕ) : extra.eval x = cap x + budget x := by
  simp only [extra,Polynomial.eval_add,cap_eval,budget_eval,Polynomial.eval_X]

open PrunedSourceBudget (base perTree exponent)
open PrunedSearchSupport (support)
open RowPreparationBound (overhead)
open MeasuredRoundTrial (polynomial)

theorem draw_bound (source tape : Bits) :
    (draw source tape).2 ≤ (base+overhead+polynomial+extra).eval source.length +
      2^(exponent source)*perTree.eval source.length := by
  rw [Polynomial.eval_add,extra_eval]
  have paid := MeasuredRoundDraw.draw_bound source tape
  have more := (draw_specification source tape).2
  omega

theorem draw_support {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) :
    (draw source tape).2 ≤ (base+overhead+polynomial+extra).eval source.length +
      2^((support A w).card+1)*perTree.eval source.length :=
  (draw_bound source tape).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (PrunedSourceBudget.support_bound parsed))) _)

theorem draw_log {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (k : ℕ)
    (few : (support A w).card ≤ k*(source.length+1).log2) :
    (draw source tape).2 ≤
      (base+MeasuredLogSearch.treeCap k*perTree+overhead+polynomial+extra).eval source.length := by
  rw [Polynomial.eval_add,extra_eval]
  exact (draw_specification source tape).2.trans
    (Nat.add_le_add_right (MeasuredRoundDraw.draw_log parsed tape k few) _)

end DirectedFlowCutGap.DeferredLiftDraw
