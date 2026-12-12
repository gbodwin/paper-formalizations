import DirectedFlowCutGap.MeasuredRoundScan

/-! Preserve the full optional output on every source and tape while
paying for the binary preparation of each reached trial. -/
namespace DirectedFlowCutGap.MeasuredRoundDraw

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open MeasuredRoundScan (solve solve_eq added added_paid)
open RowPreparationBound (overhead)
open MeasuredRoundTrial (polynomial)
open AddressedRationalCycleWire (drawCuts)
open FiniteAmplification (probability)
open ExactFlowCutGap (efg)

def bitsNeeded (source : Bits) : ℕ :=
  match (solve source).1 with
  | none => 0
  | some ⟨_,_,L⟩ => DefaultFamilySampler.tapeBudget L.length

def draw (source tape : Bits) : Option Bits × ℕ :=
  let built := solve source
  match built.1 with
  | none => (none,built.2+1)
  | some ⟨_,_,L⟩ =>
    let out := drawCuts L tape
    (out.1,built.2+out.2+1)

theorem bits_eq (source : Bits) : bitsNeeded source = RowPreparedDraw.bitsNeeded source := by
  simp only [bitsNeeded,solve_eq,RowPreparedDraw.bitsNeeded]
  cases (RowPreparedScan.solve source).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,a,L⟩ := result
    rfl

theorem draw_eq (source tape : Bits) :
    (draw source tape).1 = (RowPreparedDraw.draw source tape).1 := by
  simp only [draw,solve_eq,RowPreparedDraw.draw]
  cases (RowPreparedScan.solve source).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,a,L⟩ := result
    rfl

theorem malformed {source : Bits} (bad : unpack source = none) (tape : Bits) :
    (draw source tape).1 = none ∧ bitsNeeded source = 0 := by
  rw [draw_eq,bits_eq]
  exact RowPreparedDraw.malformed bad tape

theorem draw_enough {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (consumed : ℕ), (draw source tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  rw [bits_eq] at enough
  rw [draw_eq,bits_eq]
  exact RowPreparedDraw.draw_enough parsed tape enough

theorem fair_marginal {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (e : Edge n) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape).1))
        (fun out => out.elim False (fun X => e ∈ X)) ≤ 80*(f : ℝ)*(weights w e : ℝ) := by
  simp only [bits_eq,draw_eq]
  exact RowPreparedDraw.fair_marginal parsed e

theorem draw_charge (source tape : Bits) :
    (draw source tape).2 = (RowPreparedDraw.draw source tape).2 + added source := by
  simp only [draw,solve_eq,RowPreparedDraw.draw]
  cases (RowPreparedScan.solve source).1 with
  | none => dsimp only; omega
  | some result =>
    obtain ⟨n,a,L⟩ := result
    dsimp only
    omega

open PrunedSourceBudget (base perTree exponent)
open PrunedSearchSupport (support)

theorem draw_bound (source tape : Bits) :
    (draw source tape).2 ≤ (base+overhead+polynomial).eval source.length +
      2^(exponent source)*perTree.eval source.length := by
  rw [draw_charge,Polynomial.eval_add]
  have paid := RowPreparedDraw.draw_bound source tape
  have more := added_paid source
  omega

theorem draw_support {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) :
    (draw source tape).2 ≤ (base+overhead+polynomial).eval source.length +
      2^((support A w).card+1)*perTree.eval source.length :=
  (draw_bound source tape).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (PrunedSourceBudget.support_bound parsed))) _)

theorem draw_log {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (k : ℕ)
    (few : (support A w).card ≤ k*(source.length+1).log2) :
    (draw source tape).2 ≤ (base+MeasuredLogSearch.treeCap k*perTree+overhead+polynomial).eval source.length := by
  rw [draw_charge,Polynomial.eval_add]
  exact Nat.add_le_add (RowPreparedDraw.draw_log parsed tape k few) (added_paid source)

end DirectedFlowCutGap.MeasuredRoundDraw
