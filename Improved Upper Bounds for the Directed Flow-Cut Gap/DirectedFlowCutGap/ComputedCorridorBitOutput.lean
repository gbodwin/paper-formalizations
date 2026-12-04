import DirectedFlowCutGap.StoredCorridorBitOutputWire
import DirectedFlowCutGap.RationalOriginalEdgeSampler

namespace DirectedFlowCutGap.ComputedCorridorBitOutput

open scoped NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)
open StoredCorridorCutMask (Mask toCut)
open RationalDemandLightFamily (FlaggedBitDrawResult tryAutoMaskedPreparedCuts tryAutoMaskedPreparedCuts_sound
  tryAutoFlaggedBitDrawWithWork tryAutoFlaggedBitDrawWithWork_refines tryAutoFlaggedBitDrawWithWork_familySize)
open StoredCorridorMaskBitDraw (observe encodeCut encodeCut_value)

def factorFor {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  RationalUniversalEdgeFactor.compute n (originalTotal A w)

theorem factorFor_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    factorFor A w = efg n (totalEdgeWeight (graph A) (weights w)) := by
  rw [factorFor, RationalUniversalEdgeFactor.compute_eq, RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]

/-! The fallback keeps the original validity and marginal guarantee, with
its own horizon. The general exact factor is computed by finite search. -/
def family {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) : List (Finset (Edge n)) :=
  match (tryAutoMaskedPreparedCuts A w k (factorFor A w)).cuts with
  | some cuts => cuts
  | none => RationalOriginalEdgeSampler.cuts A w

theorem family_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ) :
    let chosen := family A w k
    0 < chosen.length ∧ (∀ X ∈ chosen, Good A w X) ∧
      ∀ e, (chosen.countP (fun X => decide (e ∈ X)) : ℝ) / (chosen.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factorFor A w : ℝ) := by
  simp only [family]
  split
  · rename_i chosen accepted
    obtain ⟨positive, _, valid, marginal⟩ :=
      tryAutoMaskedPreparedCuts_sound A w k (factorFor A w) (factorFor_exact A w) accepted
    exact ⟨positive, valid, marginal⟩
  · obtain ⟨positive, valid, marginal⟩ := RationalOriginalEdgeSampler.cuts_spec A w
    refine ⟨positive, valid, fun e => (marginal e).trans ?_⟩
    rw [factorFor_exact]
    gcongr
    norm_num

private def guardedDraw {n : ℕ} (A : Adjacency n) (w : Weights n) (k trials : ℕ) (tape : Bits) :
    FlaggedBitDrawResult :=
  let factor := if 0 < n ∧ n ≤ k then factorFor A w else 0
  tryAutoFlaggedBitDrawWithWork A w k factor trials tape

private theorem guardedDraw_refines {n : ℕ} (A : Adjacency n) (w : Weights n) (k trials : ℕ) (tape : Bits) :
    guardedDraw A w k trials tape = tryAutoFlaggedBitDrawWithWork A w k (factorFor A w) trials tape := by
  unfold guardedDraw
  split
  · rfl
  · rename_i refused
    exact (RationalDemandLightFamily.tryAutoFlaggedBitDrawWithWork_static A w (factorFor A w) trials tape refused).symm

/-- Run the flagged draw with the exact computed original factor. Only an
empty prepared family selects the fallback. Tape depletion preserves the
chosen branch and its reached sampling charge. -/
def drawOnGraph {n : ℕ} (A : Adjacency n) (w : Weights n) (k trials : ℕ) (tape : Bits) :
    FlaggedBitDrawResult :=
  let guarded := guardedDraw A w k trials tape
  if guarded.familySize = 0 then
    let cuts := RationalOriginalEdgeSampler.cuts A w
    let sampled := StoredCorridorMaskBitDraw.drawMappedWithWork encodeCut cuts trials tape
    { guarded with drawn := sampled.1, samplerUnits := sampled.2, familySize := cuts.length }
  else guarded

theorem drawOnGraph_accepted {n : ℕ} (A : Adjacency n) (w : Weights n) (k trials : ℕ)
    (tape : Bits) {cuts : List (Finset (Edge n))}
    (accepted : (tryAutoMaskedPreparedCuts A w k (factorFor A w)).cuts = some cuts) :
    drawOnGraph A w k trials tape = tryAutoFlaggedBitDrawWithWork A w k (factorFor A w) trials tape ∧
      cuts.length ≤ RationalOriginalEdgeFamily.horizon A w (factorFor A w) k := by
  obtain ⟨positive, bounded, _, _⟩ :=
    tryAutoMaskedPreparedCuts_sound A w k (factorFor A w) (factorFor_exact A w) accepted
  have exactSize : (tryAutoFlaggedBitDrawWithWork A w k (factorFor A w) trials tape).familySize = cuts.length := by
    simpa only [accepted, Option.map_some, Option.getD_some] using
      tryAutoFlaggedBitDrawWithWork_familySize A w k (factorFor A w) trials tape
  have nonzero : (tryAutoFlaggedBitDrawWithWork A w k (factorFor A w) trials tape).familySize ≠ 0 := by
    rw [exactSize]
    exact positive.ne'
  exact ⟨by simp only [drawOnGraph, guardedDraw_refines, ite_eq_right nonzero], bounded⟩

theorem drawOnGraph_refines {n : ℕ} (A : Adjacency n) (w : Weights n) (k trials : ℕ) (tape : Bits) :
    (drawOnGraph A w k trials tape).drawn.map (observe n) =
      EncodedSolverBits.run (BinaryFamilySampler.choose (family A w k) trials) tape := by
  have size := tryAutoFlaggedBitDrawWithWork_familySize A w k (factorFor A w) trials tape
  cases accepted : (tryAutoMaskedPreparedCuts A w k (factorFor A w)).cuts with
  | none =>
    have empty : (tryAutoFlaggedBitDrawWithWork A w k (factorFor A w) trials tape).familySize = 0 := by
      simpa only [accepted, Option.map_none, Option.getD_none] using size
    simp only [drawOnGraph, guardedDraw_refines, family, ite_eq_left empty, accepted, StoredCorridorMaskBitDraw.drawMappedWithWork_eq,
      StoredCorridorMaskBitDraw.drawWithWork_refines,
      StoredCorridorMaskBitDraw.draw_refines, StoredCorridorMaskedSelected.drawMasks_refines]
    simp [List.map_map, Function.comp_def, encodeCut_value]
  | some cuts =>
    simp only [(drawOnGraph_accepted A w k trials tape accepted).1, family, accepted,
      tryAutoFlaggedBitDrawWithWork_refines,
      StoredCorridorBitOutputWire.drawCut_refines, StoredCorridorMaskedDraw.drawCut, Option.bind_some]

theorem drawOnGraph_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (k trials : ℕ) (tape : Bits) :
    let result := drawOnGraph A w k trials tape
    result.samplerUnits ≤ MeasuredFamilySampler.tapeBudget result.familySize trials.size tape.length ∧
      ∀ output ∈ result.drawn, output.writeUnits ≤ MeasuredCorridorMaskOutput.budget n := by
  let guarded := tryAutoFlaggedBitDrawWithWork A w k (factorFor A w) trials tape
  dsimp only
  by_cases empty : guarded.familySize = 0
  · let cuts := RationalOriginalEdgeSampler.cuts A w
    let replayed := StoredCorridorMaskBitDraw.drawMappedWithWork encodeCut cuts trials tape
    have classified : drawOnGraph A w k trials tape = { guarded with
        drawn := replayed.1
        samplerUnits := replayed.2
        familySize := cuts.length } := by
      unfold drawOnGraph
      rw [guardedDraw_refines]
      change (if guarded.familySize = 0 then _ else guarded) = _
      rw [ite_eq_left empty]
    rw [classified]
    have same := StoredCorridorMaskBitDraw.drawMappedWithWork_eq encodeCut cuts trials tape
    change replayed = _ at same
    rw [same]
    refine ⟨by simpa only [List.length_map] using
      StoredCorridorMaskBitDraw.drawWithWork_paid (cuts.map encodeCut) trials tape, fun output completed => ?_⟩
    exact StoredCorridorMaskBitDraw.draw_write_paid (cuts.map encodeCut) trials tape
      ((StoredCorridorMaskBitDraw.drawWithWork_refines (cuts.map encodeCut) trials tape).symm.trans completed)
  · have unchanged : drawOnGraph A w k trials tape = guarded := by
      unfold drawOnGraph
      rw [guardedDraw_refines]
      change (if guarded.familySize = 0 then _ else guarded) = guarded
      rw [ite_eq_right empty]
    rw [unchanged]
    refine ⟨RationalDemandLightFamily.tryAutoFlaggedBitDrawWithWork_paid A w k (factorFor A w) trials tape,
      fun output completed => ?_⟩
    exact RationalDemandLightFamily.tryAutoFlaggedBitDraw_write_paid A w k (factorFor A w) trials tape
      ((tryAutoFlaggedBitDrawWithWork_refines A w k (factorFor A w) trials tape).symm.trans completed)

def drawOnSource (k trials : ℕ) (source tape : Bits) :
    Option (Σ _ : ℕ, FlaggedBitDrawResult) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, A, w⟩ => ⟨n, drawOnGraph A w k trials tape⟩), parsed.2)

theorem drawOnSource_parse_paid (k trials : ℕ) (source tape : Bits) :
    (drawOnSource k trials source tape).2 ≤
      MeasuredRescaleWire.unpackBudget
        (((drawOnSource k trials source tape).1.map Sigma.fst).getD 0) source.length := by
  have paid := MeasuredRescaleWire.unpackPaid_paid source
  unfold drawOnSource
  dsimp only
  generalize (MeasuredRescaleWire.unpackPaid source).1 = decoded at paid ⊢
  cases decoded with
  | none => exact paid
  | some frame =>
    obtain ⟨dimension, adjacency, weights⟩ := frame
    exact paid

theorem drawOnSource_decoded {n : ℕ} {A : Adjacency n} {w : Weights n} {source : Bits}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (k trials : ℕ) (tape : Bits) :
    (drawOnSource k trials source tape).1 = some ⟨n, drawOnGraph A w k trials tape⟩ := by
  simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]

theorem drawOnSource_used {n : ℕ} {A : Adjacency n} {w : Weights n} {source : Bits}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (k trials : ℕ) (tape : Bits)
    (enough : trials * FairBitWords.width (family A w k).length ≤ tape.length) :
    ∃ result output used, (drawOnSource k trials source tape).1 = some ⟨n, result⟩ ∧
      result.drawn = some output ∧ output.remaining = (tape.drop used, used) ∧
      used ≤ trials * FairBitWords.width (family A w k).length := by
  obtain ⟨cut, fee, used, played, bounded⟩ := BinaryFamilySampler.choose_used (family A w k) trials tape enough
  have refined := (drawOnGraph_refines A w k trials tape).trans played
  cases completed : (drawOnGraph A w k trials tape).drawn with
  | none => simp [completed] at refined
  | some output =>
    rw [completed, Option.map_some, Option.some.injEq] at refined
    refine ⟨drawOnGraph A w k trials tape, output, used, drawOnSource_decoded decoded k trials tape,
      completed, ?_, bounded⟩
    exact congrArg Prod.snd refined

theorem drawOnSource_valid {n : ℕ} {A : Adjacency n} {w : Weights n} {source : Bits}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩)
    (k trials : ℕ) (tape : Bits) {result : FlaggedBitDrawResult}
    (drawn : (drawOnSource k trials source tape).1 = some ⟨n, result⟩)
    {output : StoredCorridorMaskBitDraw.Output} (completed : result.drawn = some output)
    {cut : Finset (Edge n)} (returned : (observe n output).1.1 = some cut) : Good A w cut := by
  have same : drawOnGraph A w k trials tape = result := by
    exact congrArg (fun out : Σ _ : ℕ, FlaggedBitDrawResult => out.2)
      (Option.some.inj ((drawOnSource_decoded decoded k trials tape).symm.trans drawn))
  have draw := drawOnGraph_refines A w k trials tape
  rw [same, completed, Option.map_some] at draw
  have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (family A w k) trials) draw.symm
  have included : cut ∈ (observe n output).1.1 := by simp [returned]
  exact (family_spec A w k).2.1 cut ((BinaryFamilySampler.choose_supported (family A w k) trials reached).1 cut included)

theorem draw_law {n : ℕ} (A : Adjacency n) (w : Weights n) (k trials : ℕ) :
    let chosen := family A w k
    let q := trials * FairBitWords.width chosen.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape =>
      let observed := (drawOnGraph A w k trials tape).drawn.map (observe n)
      (observed.map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law chosen.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (factorFor A w : ℝ) := by
  let chosen := family A w k
  let q := trials * FairBitWords.width chosen.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape =>
    let observed := (drawOnGraph A w k trials tape).drawn.map (observe n)
    (observed.map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within chosen trials)
      (BinaryFamilySampler.choose_binary chosen trials))
  have same : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose chosen trials)).map Prod.fst := by
    simpa only [p, q, PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, Option.join_some,
      drawOnGraph_refines, chosen] using law
  rw [same]
  obtain ⟨nonempty, _, marginals⟩ := family_spec A w k
  refine ⟨BinaryFamilySampler.choose_failure chosen nonempty trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal chosen nonempty trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (chosen.countP (fun X => decide (e ∈ X)) : ℝ) / (chosen.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginals e)

end DirectedFlowCutGap.ComputedCorridorBitOutput
