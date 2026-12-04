import DirectedFlowCutGap.StoredPreparedCutDraw

namespace DirectedFlowCutGap.StoredCorridorMaskedDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)
open EncodedSolverBits (Tape)
open RationalDemandLightFamily (MaskedPreparedCutResult tryAutoMaskedPreparedCuts
  tryAutoMaskedPreparedCuts_refines tryAutoStoredPreparedCuts)
open StoredPreparedCutDraw (Draw)

def drawCut {n : ℕ} (result : MaskedPreparedCutResult n) (trials : ℕ) (tape : Bits) : Draw n :=
  result.cuts.bind fun cuts => EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape

theorem drawCut_refines {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor trials : ℕ) (tape : Bits) :
    drawCut (tryAutoMaskedPreparedCuts A w k factor) trials tape =
      StoredPreparedCutDraw.drawCut (tryAutoStoredPreparedCuts A w k factor) trials tape := by
  simp only [drawCut, StoredPreparedCutDraw.drawCut, (tryAutoMaskedPreparedCuts_refines A w k factor).1]

def drawOnSource (k factor trials : ℕ) (source tape : Bits) :
    (Option (Σ n, MaskedPreparedCutResult n × Draw n)) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, A, w⟩ =>
    let result := tryAutoMaskedPreparedCuts A w k factor
    ⟨n, result, drawCut result trials tape⟩), parsed.2)

theorem drawOnSource_decoded {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (k factor trials : ℕ) (tape : Bits) :
    let result := tryAutoMaskedPreparedCuts A w k factor
    (drawOnSource k factor trials source tape).1 = some ⟨n, result,
      StoredPreparedCutDraw.drawCut (tryAutoStoredPreparedCuts A w k factor) trials tape⟩ := by
  simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, drawCut_refines]

theorem drawOnSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (k factor trials : ℕ) (tape : Bits) : (drawOnSource k factor trials source tape).1 = none := by
  simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none]

theorem drawCut_used {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {cuts : List (Finset (Edge n))} (accepted : (tryAutoMaskedPreparedCuts A w k factor).cuts = some cuts)
    (trials : ℕ) (tape : Bits) (enough : trials * FairBitWords.width cuts.length ≤ tape.length) :
    ∃ cut paid used, drawCut (tryAutoMaskedPreparedCuts A w k factor) trials tape =
      some ((cut, paid), (tape.drop used, used)) ∧ used ≤ trials * FairBitWords.width cuts.length := by
  rw [drawCut_refines]
  rw [(tryAutoMaskedPreparedCuts_refines A w k factor).1] at accepted
  exact StoredPreparedCutDraw.drawCut_used _ accepted trials tape enough

theorem drawCut_valid {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (accepted : (tryAutoMaskedPreparedCuts A w k factor).cuts = some cuts)
    (trials : ℕ) (tape : Bits) {cut : Finset (Edge n)} {paid used : ℕ} {rest : Bits}
    (drawn : drawCut (tryAutoMaskedPreparedCuts A w k factor) trials tape = some ((some cut, paid), (rest, used))) :
    Good A w cut := by
  rw [(tryAutoMaskedPreparedCuts_refines A w k factor).1] at accepted
  rw [drawCut_refines] at drawn
  exact StoredPreparedCutDraw.drawCut_valid A w k factor exactFactor accepted trials tape drawn

theorem drawCut_law {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (accepted : (tryAutoMaskedPreparedCuts A w k factor).cuts = some cuts)
    (trials : ℕ) :
    let q := trials * FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape =>
      ((drawCut (tryAutoMaskedPreparedCuts A w k factor) trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  rw [(tryAutoMaskedPreparedCuts_refines A w k factor).1] at accepted
  simpa only [drawCut_refines] using StoredPreparedCutDraw.drawCut_law A w k factor exactFactor accepted trials

theorem drawCut_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    {cuts : List (Finset (Edge n))} (accepted : (tryAutoMaskedPreparedCuts A w k factor).cuts = some cuts)
    (trials : ℕ) (tape : Bits) {outcome : Option (Finset (Edge n))} {paid : ℕ} {remaining : Tape}
    (drawn : drawCut (tryAutoMaskedPreparedCuts A w k factor) trials tape = some ((outcome, paid), remaining)) :
    paid ≤ BinaryFamilySampler.budget cuts.length trials + BinaryFamilySampler.listCharge cuts.length := by
  rw [(tryAutoMaskedPreparedCuts_refines A w k factor).1] at accepted
  rw [drawCut_refines] at drawn
  exact StoredPreparedCutDraw.drawCut_paid _ accepted trials tape drawn

theorem drawOnSource_parse_paid (k factor trials : ℕ) (source tape : Bits) :
    (drawOnSource k factor trials source tape).2 ≤
      MeasuredRescaleWire.unpackBudget (((drawOnSource k factor trials source tape).1.map Sigma.fst).getD 0)
        source.length := by
  have raw := MeasuredRescaleWire.unpackPaid_paid source
  unfold drawOnSource
  dsimp only
  generalize (MeasuredRescaleWire.unpackPaid source).1 = decoded at raw ⊢
  cases decoded with
  | none => exact raw
  | some frame =>
    obtain ⟨dimension, adjacency, weights⟩ := frame
    exact raw

end DirectedFlowCutGap.StoredCorridorMaskedDraw
