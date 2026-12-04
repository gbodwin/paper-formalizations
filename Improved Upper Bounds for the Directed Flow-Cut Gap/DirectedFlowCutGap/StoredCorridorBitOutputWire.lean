import DirectedFlowCutGap.StoredCorridorFlaggedWire

namespace DirectedFlowCutGap.StoredCorridorBitOutputWire

open scoped NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)
open RationalDemandLightFamily (tryAutoFlaggedBitDraw tryAutoFlaggedBitDraw_refines
  tryAutoFlaggedBitDraw_write_paid tryAutoFlaggedDraw tryAutoFlaggedDraw_refines
  tryAutoMaskedPreparedCuts FlaggedBitDrawResult tryAutoFlaggedBitDrawWithWork
  tryAutoFlaggedBitDrawWithWork_refines tryAutoFlaggedBitDrawWithWork_paid)
open StoredCorridorMaskBitDraw (Output observe)

theorem drawCut_refines {n : ℕ} (A : Adjacency n) (w : Weights n)
    (k factor trials : ℕ) (tape : Bits) :
    (tryAutoFlaggedBitDraw A w k factor trials tape).map (observe n) =
      StoredCorridorMaskedDraw.drawCut (tryAutoMaskedPreparedCuts A w k factor) trials tape := by
  rw [tryAutoFlaggedBitDraw_refines, tryAutoFlaggedDraw_refines, StoredCorridorMaskedDraw.drawCut]

/-- Parse the source and write the reached mask directly as literal bits. -/
def drawOnSource (k factor trials : ℕ) (source tape : Bits) :
    (Option (Σ _ : ℕ, Option Output)) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, adjacency, weights⟩ =>
    ⟨n, tryAutoFlaggedBitDraw adjacency weights k factor trials tape⟩), parsed.2)

theorem drawOnSource_refines (k factor trials : ℕ) (source tape : Bits) :
    let output := drawOnSource k factor trials source tape
    (output.1.map (fun ⟨n, drawn⟩ => ⟨n, drawn.map (observe n)⟩), output.2) =
      StoredCorridorFlaggedWire.drawOnSource k factor trials source tape := by
  unfold drawOnSource StoredCorridorFlaggedWire.drawOnSource StoredCorridorFlaggedWire.drawOnSourceWithWork
  dsimp only
  cases (MeasuredRescaleWire.unpackPaid source).1 with
  | none => rfl
  | some frame =>
    obtain ⟨n, adjacency, weights⟩ := frame
    simp only [Option.map_some, tryAutoFlaggedBitDraw_refines, tryAutoFlaggedDraw]

theorem drawOnSource_write_paid (k factor trials : ℕ) (source tape : Bits)
    {n : ℕ} {result : Output}
    (drawn : (drawOnSource k factor trials source tape).1 = some ⟨n, some result⟩) :
    result.writeUnits ≤ MeasuredCorridorMaskOutput.budget n := by
  unfold drawOnSource at drawn
  dsimp only at drawn
  cases parsed : (MeasuredRescaleWire.unpackPaid source).1 with
  | none => simp [parsed] at drawn
  | some frame =>
    obtain ⟨dimension, adjacency, weights⟩ := frame
    simp only [parsed, Option.map_some, Option.some.injEq] at drawn
    have size : dimension = n := congrArg Sigma.fst drawn
    have chosen : tryAutoFlaggedBitDraw adjacency weights k factor trials tape = some result :=
      congrArg (fun out : Σ _ : ℕ, Option Output => out.2) drawn
    rw [← size]
    exact tryAutoFlaggedBitDraw_write_paid adjacency weights k factor trials tape chosen

theorem drawOnSource_parse_paid (k factor trials : ℕ) (source tape : Bits) :
    (drawOnSource k factor trials source tape).2 ≤
      MeasuredRescaleWire.unpackBudget
        (((drawOnSource k factor trials source tape).1.map Sigma.fst).getD 0) source.length := by
  have paid := MeasuredRescaleWire.unpackPaid_paid source
  unfold drawOnSource
  dsimp only
  generalize (MeasuredRescaleWire.unpackPaid source).1 = decoded at paid ⊢
  cases decoded with
  | none => exact paid
  | some frame =>
    obtain ⟨dimension, adjacency, weights⟩ := frame
    exact paid

theorem drawOnSource_valid {n : ℕ} {A : Adjacency n} {w : Weights n}
    {source : Bits} (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩)
    (k factor trials : ℕ) (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    (tape : Bits) {result : Output}
    (drawn : (drawOnSource k factor trials source tape).1 = some ⟨n, some result⟩)
    {cut : Finset (Edge n)} (returned : (observe n result).1.1 = some cut) : Good A w cut := by
  have chosen : tryAutoFlaggedBitDraw A w k factor trials tape = some result := by
    simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some,
      Option.some.injEq] at drawn
    exact congrArg (fun out : Σ _ : ℕ, Option Output => out.2) drawn
  have observed := congrArg (Option.map (observe n)) chosen
  rw [drawCut_refines] at observed
  have resultValue : observe n result = ((some cut, result.sampleUnits), result.remaining) :=
    Prod.ext (Prod.ext returned rfl) rfl
  rw [Option.map_some, resultValue] at observed
  cases accepted : (tryAutoMaskedPreparedCuts A w k factor).cuts with
  | none => simp [StoredCorridorMaskedDraw.drawCut, accepted] at observed
  | some _ =>
    exact StoredCorridorMaskedDraw.drawCut_valid A w k factor exactFactor accepted trials tape observed

theorem drawCut_law {n : ℕ} (A : Adjacency n) (w : Weights n) (k factor : ℕ)
    (exactFactor : factor = efg n (totalEdgeWeight (graph A) (weights w)))
    {cuts : List (Finset (Edge n))} (accepted : (tryAutoMaskedPreparedCuts A w k factor).cuts = some cuts)
    (trials : ℕ) :
    let q := trials * FairBitWords.width cuts.length
    let distribution := (EncodedSolverBits.fairTape q).map (fun tape =>
      let observed := (tryAutoFlaggedBitDraw A w k factor trials tape).map (observe n)
      (observed.map (fun r => r.1.1)).join)
    distribution none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability distribution (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  simpa only [drawCut_refines] using
    StoredCorridorMaskedDraw.drawCut_law A w k factor exactFactor accepted trials


/-- Return the same literal draw and keep the reached work on a depleted tape. -/
def drawOnSourceWithWork (k factor trials : ℕ) (source tape : Bits) :
    (Option (Σ _ : ℕ, FlaggedBitDrawResult)) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, adjacency, weights⟩ =>
    ⟨n, tryAutoFlaggedBitDrawWithWork adjacency weights k factor trials tape⟩), parsed.2)

theorem drawOnSourceWithWork_refines (k factor trials : ℕ) (source tape : Bits) :
    let measured := drawOnSourceWithWork k factor trials source tape
    (measured.1.map (fun ⟨n, output⟩ => ⟨n, output.drawn⟩), measured.2) =
      drawOnSource k factor trials source tape := by
  unfold drawOnSourceWithWork drawOnSource
  dsimp only
  cases (MeasuredRescaleWire.unpackPaid source).1 with
  | none => rfl
  | some frame =>
    obtain ⟨n, adjacency, weights⟩ := frame
    simp only [Option.map_some, tryAutoFlaggedBitDrawWithWork_refines]

theorem drawOnSourceWithWork_sampler_paid (k factor trials : ℕ) (source tape : Bits)
    {n : ℕ} {result : FlaggedBitDrawResult}
    (parsed : (drawOnSourceWithWork k factor trials source tape).1 = some ⟨n, result⟩) :
    result.samplerUnits ≤ MeasuredFamilySampler.tapeBudget result.familySize trials.size tape.length := by
  unfold drawOnSourceWithWork at parsed
  dsimp only at parsed
  cases decoded : (MeasuredRescaleWire.unpackPaid source).1 with
  | none => simp [decoded] at parsed
  | some frame =>
    obtain ⟨dimension, adjacency, weights⟩ := frame
    simp only [decoded, Option.map_some, Option.some.injEq] at parsed
    have matched : tryAutoFlaggedBitDrawWithWork adjacency weights k factor trials tape = result :=
      congrArg (fun out : Σ _ : ℕ, FlaggedBitDrawResult => out.2) parsed
    rw [← matched]
    exact tryAutoFlaggedBitDrawWithWork_paid adjacency weights k factor trials tape

end DirectedFlowCutGap.StoredCorridorBitOutputWire
