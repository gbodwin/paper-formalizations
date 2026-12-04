import DirectedFlowCutGap.StoredCorridorBitOutputWire
import DirectedFlowCutGap.MeasuredCorridorFamilyCertificate

namespace DirectedFlowCutGap.CertifiedCorridorBitOutput

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskBitDraw (Output observe encodeCut encodeCut_value)

/-- Try the masked candidate at a proved lower factor and return the
reached certificate fee. Static refusal avoids preparation and checking. -/
def tryMasks {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ) : Option (List (Mask n)) × ℕ :=
  if 0 < n ∧ n ≤ k ∧ 0 < slots then
    let factor := RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)
    match RationalDemandLightFamily.tryAutoFlaggedMasks A w k factor with
    | none => (none, 0)
    | some masks =>
      let certified := MeasuredCorridorFamilyCertificate.check A w factor slots masks
      (if certified.1 then some masks else none, certified.2)
  else (none, 0)

theorem tryMasks_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ) {masks : List (Mask n)}
    (accepted : (tryMasks A w k slots).1 = some masks) :
    let cuts := masks.map toCut
    0 < cuts.length ∧ cuts.length ≤ slots ∧ (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  unfold tryMasks at accepted
  split at accepted
  · dsimp only at accepted
    split at accepted
    · simp at accepted
    · rename_i candidate found
      split at accepted
      · rename_i checked
        cases accepted
        exact MeasuredCorridorFamilyCertificate.check_original A w slots masks checked
      · simp at accepted
  · simp at accepted

theorem tryMasks_certificate_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ)
    {width : ℕ} (positive : 1 ≤ width) (countFits : slots.size ≤ width)
    (allowanceFits : (16 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) * slots).size ≤ width)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (tryMasks A w k slots).2 ≤
      MeasuredCorridorFamilyCertificate.budget n slots (RationalEdgeThresholds.demands A w).length width := by
  let factor := RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)
  unfold tryMasks
  split
  · dsimp only
    split
    · exact Nat.zero_le _
    · rename_i masks found
      change (MeasuredCorridorFamilyCertificate.check A w factor slots masks).2 ≤ _
      by_cases sizes : 0 < masks.length ∧ masks.length ≤ slots
      · have countWidth := (Nat.size_le_size sizes.2).trans countFits
        have bill : 16 * factor * masks.length ≤ 16 * factor * slots :=
          Nat.mul_le_mul_left (16 * factor) sizes.2
        have allowanceWidth := (Nat.size_le_size bill).trans (show (16 * factor * slots).size ≤ width from allowanceFits)
        have paid := MeasuredCorridorFamilyCertificate.check_paid A w factor slots masks positive countWidth allowanceWidth fit
        apply paid.trans
        unfold MeasuredCorridorFamilyCertificate.budget StoredCorridorMarginalCount.budget
        gcongr <;> exact sizes.2
      · simp only [MeasuredCorridorFamilyCertificate.check, ite_eq_right sizes, MeasuredCorridorFamilyCertificate.budget]
        omega
  · exact Nat.zero_le _

def family {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ) : List (Finset (Edge n)) :=
  match (tryMasks A w k slots).1 with
  | some masks => masks.map toCut
  | none => RationalOriginalEdgeSampler.cuts A w

theorem family_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ) :
    let chosen := family A w k slots
    0 < chosen.length ∧ (∀ X ∈ chosen, Good A w X) ∧
      ∀ e, (chosen.countP (fun X => decide (e ∈ X)) : ℝ) / (chosen.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  unfold family
  cases selected : (tryMasks A w k slots).1 with
  | none =>
    obtain ⟨positive, valid, marginal⟩ := RationalOriginalEdgeSampler.cuts_spec A w
    refine ⟨positive, valid, fun e => (marginal e).trans ?_⟩
    gcongr
    norm_num
  | some masks =>
    obtain ⟨positive, _, valid, marginal⟩ := tryMasks_sound A w k slots selected
    exact ⟨positive, valid, marginal⟩

/-- Check the masks, then draw once. The fallback encodes only its selected cut.
The sampler and certificate charges are retained even when the tape runs out. -/
def drawOnGraph {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits) :
    (Option Output × ℕ) × ℕ :=
  let candidate := tryMasks A w k slots
  let sampled := match candidate.1 with
    | some masks => StoredCorridorMaskBitDraw.drawWithWork masks trials tape
    | none => StoredCorridorMaskBitDraw.drawMappedWithWork encodeCut (RationalOriginalEdgeSampler.cuts A w) trials tape
  (sampled, candidate.2)

theorem drawOnGraph_refines {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits) :
    (drawOnGraph A w k slots trials tape).1.1.map (observe n) =
      EncodedSolverBits.run (BinaryFamilySampler.choose (family A w k slots) trials) tape := by
  cases selected : (tryMasks A w k slots).1 with
  | none =>
    simp only [drawOnGraph, family, selected, StoredCorridorMaskBitDraw.drawMappedWithWork_eq,
      StoredCorridorMaskBitDraw.drawWithWork_refines, StoredCorridorMaskBitDraw.draw_refines,
      StoredCorridorMaskedSelected.drawMasks_refines]
    simp [List.map_map, Function.comp_def, encodeCut_value]
  | some masks =>
    simp only [drawOnGraph, family, selected, StoredCorridorMaskBitDraw.drawWithWork_refines,
      StoredCorridorMaskBitDraw.draw_refines, StoredCorridorMaskedSelected.drawMasks_refines]

def drawOnSource (k slots trials : ℕ) (source tape : Bits) : Option (Σ _ : ℕ, (Option Output × ℕ) × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, A, w⟩ => ⟨n, drawOnGraph A w k slots trials tape⟩), parsed.2)

theorem drawOnSource_decoded {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (k slots trials : ℕ) (tape : Bits) :
    (drawOnSource k slots trials source tape).1 = some ⟨n, drawOnGraph A w k slots trials tape⟩ := by
  simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]

theorem drawOnSource_used {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (k slots trials : ℕ) (tape : Bits)
    (enough : trials * FairBitWords.width (family A w k slots).length ≤ tape.length) :
    ∃ output sampler certificate used, (drawOnSource k slots trials source tape).1 =
      some ⟨n, ((some output, sampler), certificate)⟩ ∧
      output.remaining = (tape.drop used, used) ∧ used ≤ trials * FairBitWords.width (family A w k slots).length := by
  obtain ⟨cut, fee, used, ran, bounded⟩ := BinaryFamilySampler.choose_used (family A w k slots) trials tape enough
  have observed := (drawOnGraph_refines A w k slots trials tape).trans ran
  cases classified : drawOnGraph A w k slots trials tape with
  | mk sampling certificate =>
    obtain ⟨draw, sampler⟩ := sampling
    cases draw with
    | none => simp [classified] at observed
    | some output =>
      simp only [classified, Option.map_some, Option.some.injEq] at observed
      refine ⟨output, sampler, certificate, used, ?_, congrArg Prod.snd observed, bounded⟩
      rw [drawOnSource_decoded decoded, classified]

theorem draw_valid {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits)
    {output : Output} (completed : (drawOnGraph A w k slots trials tape).1.1 = some output)
    {cut : Finset (Edge n)} (returned : (observe n output).1.1 = some cut) : Good A w cut := by
  have draw := drawOnGraph_refines A w k slots trials tape
  rw [completed, Option.map_some] at draw
  have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (family A w k slots) trials) draw.symm
  have included : cut ∈ (observe n output).1.1 := by simp [returned]
  exact (family_spec A w k slots).2.1 cut
    ((BinaryFamilySampler.choose_supported (family A w k slots) trials reached).1 cut included)

theorem draw_law {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) :
    let chosen := family A w k slots
    let q := trials * FairBitWords.width chosen.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape =>
      let observed := (drawOnGraph A w k slots trials tape).1.1.map (observe n)
      (observed.map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law chosen.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let chosen := family A w k slots
  let q := trials * FairBitWords.width chosen.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape =>
    let observed := (drawOnGraph A w k slots trials tape).1.1.map (observe n)
    (observed.map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within chosen trials)
      (BinaryFamilySampler.choose_binary chosen trials))
  have same : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose chosen trials)).map Prod.fst := by
    simpa only [p, q, PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, Option.join_some,
      drawOnGraph_refines, chosen] using law
  rw [same]
  obtain ⟨nonempty, _, marginals⟩ := family_spec A w k slots
  refine ⟨BinaryFamilySampler.choose_failure chosen nonempty trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal chosen nonempty trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (chosen.countP (fun X => decide (e ∈ X)) : ℝ) / (chosen.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginals e)

end DirectedFlowCutGap.CertifiedCorridorBitOutput
