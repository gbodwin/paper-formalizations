import DirectedFlowCutGap.AddressedPaidResidualHop
import DirectedFlowCutGap.OriginalDemandPaidSingleton
import DirectedFlowCutGap.RationalOriginalEdgeDefaultDraw
import DirectedFlowCutGap.StoredCorridorMaskBitDraw

/-! A checked singleton or an always-valid original-weight default draw. -/
namespace DirectedFlowCutGap.AddressedResidualDefaultSampler

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask toCut)
open RationalOriginalEdgeDefaultDraw (Result cutOutput)
open ExactFlowCutGap (efg)

/-- Prefer the residual hop check and query original demands only when it refuses. -/
def shortcut {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  match (AddressedPaidResidualHop.prepare A w).1 with
  | some paid => some (MeasuredCommonArcs.maskSupport paid)
  | none => OriginalDemandPaidSingleton.selectCertified A w

theorem shortcut_refused {n : ℕ} {A : Adjacency n} {w : Weights n}
    (refused : (AddressedPaidResidualHop.prepare A w).1 = none) :
    shortcut A w = OriginalDemandPaidSingleton.selectCertified A w := by
  simp only [shortcut, refused]

private theorem shortcut_sound {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) {cut : Finset (Edge n)}
    (selected : shortcut A w = some cut) :
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  cases prepared : (AddressedPaidResidualHop.prepare A w).1 with
  | none =>
    rw [shortcut_refused prepared] at selected
    exact OriginalDemandPaidSingleton.selectCertified_sound selected
  | some paid =>
    simp only [shortcut, prepared, Option.some.injEq] at selected
    rw [← selected]
    exact AddressedPaidResidualHop.prepare_sound A w
      (fun s t => (MeasuredRescaleWire.unpack_fields decoded).2 s t) prepared

/-- Use the default family draw only when both singleton checks refuse. -/
def draw (source tape : Bits) : Option (Σ n, Option (Result n)) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n, match shortcut A w with
      | some cut => some ((cut, false), (tape, 0))
      | none => DefaultFamilySampler.draw (RationalOriginalEdgeSampler.cuts A w)
          (RationalOriginalEdgeSampler.cuts_spec A w).1 tape⟩

def sampleBits {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  if (shortcut A w).isSome then 0
  else DefaultFamilySampler.tapeBudget (RationalOriginalEdgeSampler.cuts A w).length

private theorem draw_refused {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (refused : shortcut A w = none) :
    draw source tape = RationalOriginalEdgeDefaultDraw.draw source tape := by
  simp only [draw, RationalOriginalEdgeDefaultDraw.draw, decoded, Option.map_some, refused]

theorem draw_valid {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) {cut : Finset (Edge n)}
    (selected : cutOutput n (draw source tape) = some cut) : Good A w cut := by
  cases picked : shortcut A w with
  | some singleton =>
    have same : singleton = cut := by simpa [draw, decoded, picked, cutOutput] using selected
    rw [← same]
    exact (shortcut_sound decoded picked).1
  | none =>
    let family := RationalOriginalEdgeSampler.cuts A w
    have spec := RationalOriginalEdgeSampler.cuts_spec A w
    have pickedCut : (DefaultFamilySampler.draw family spec.1 tape).map (fun out => out.1.1) = some cut := by
      simpa only [draw, decoded, Option.map_some, picked, cutOutput, dite_true] using selected
    cases reached : DefaultFamilySampler.draw family spec.1 tape with
    | none => simp only [reached, Option.map_none, reduceCtorEq] at pickedCut
    | some outcome =>
      have same : outcome.1.1 = cut := by
        simpa only [reached, Option.map_some, Option.some.injEq] using pickedCut
      rw [← same]
      exact spec.2.1 _ (DefaultFamilySampler.draw_member family spec.1 reached)

theorem draw_enough {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (enough : sampleBits A w ≤ tape.length) :
    ∃ cut defaulted used, draw source tape = some ⟨n,some ((cut,defaulted),(tape.drop used,used))⟩ ∧
      Good A w cut ∧ used ≤ sampleBits A w := by
  cases selected : shortcut A w with
  | none =>
    rw [draw_refused decoded selected]
    simp only [sampleBits, selected, Option.isSome_none, Bool.false_eq_true, ite_false] at enough ⊢
    exact RationalOriginalEdgeDefaultDraw.draw_enough decoded tape enough
  | some cut =>
    have valid := (shortcut_sound decoded selected).1
    refine ⟨cut,false,0,?_,valid,Nat.zero_le _⟩
    simp only [draw, decoded, Option.map_some, selected, List.drop_zero]

noncomputable def sourceLaw (n bits : ℕ) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape bits).map fun tape => cutOutput n (draw source tape)

private theorem fairTape_length {bits : ℕ} {tape : Bits}
    (supported : tape ∈ (EncodedSolverBits.fairTape bits).support) : tape.length = bits := by
  induction bits generalizing tape with
  | zero =>
    have empty : tape = [] := by simpa [EncodedSolverBits.fairTape] using supported
    simp [empty]
  | succ bits ih =>
    rw [EncodedSolverBits.fairTape, PMF.mem_support_bind_iff] at supported
    obtain ⟨_, _, tailSupported⟩ := supported
    obtain ⟨tail, inSupport, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp tailSupported
    simp [ih inSupport]

theorem sourceLaw_no_failure {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    sourceLaw n (sampleBits A w) source none = 0 := by
  classical
  by_contra nonzero
  have supported := (PMF.mem_support_iff _ _).mpr nonzero
  change none ∈ ((EncodedSolverBits.fairTape (sampleBits A w)).map
    (fun tape => cutOutput n (draw source tape))).support at supported
  obtain ⟨tape, inSupport, rejected⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  obtain ⟨cut, defaulted, used, found, _, _⟩ :=
    draw_enough decoded (Nat.le_of_eq (fairTape_length inSupport).symm)
  simp [found, cutOutput] at rejected

theorem draw_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    ∀ e, FiniteAmplification.probability (sourceLaw n (sampleBits A w) source)
        (fun out => out.elim False (fun cut => e ∈ cut)) ≤
      16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  classical
  cases selected : shortcut A w with
  | none =>
    simpa only [sourceLaw, sampleBits, selected, Option.isSome_none, Bool.false_eq_true, ite_false,
      draw_refused decoded selected] using RationalOriginalEdgeDefaultDraw.draw_law decoded
  | some cut =>
    have signed := shortcut_sound decoded selected
    have pure : sourceLaw n (sampleBits A w) source = PMF.pure (some cut) := by
      simp [sourceLaw, sampleBits, selected, EncodedSolverBits.fairTape, PMF.pure_map, draw, decoded, cutOutput]
    rw [pure]
    intro e
    have atom : FiniteAmplification.probability (PMF.pure (some cut))
        (fun out => out.elim False (fun cut => e ∈ cut)) = if e ∈ cut then 1 else 0 := by
      rw [FiniteAmplification.probability_eq_sum, Finset.sum_eq_single (some cut)]
      · simp
      · intro other _ unequal
        simp [PMF.pure_apply, unequal]
      · simp
    rw [atom]
    by_cases member : e ∈ cut
    · rw [ite_eq_left member]
      refine (signed.2 e member).trans ?_
      gcongr
      norm_num
    · rw [ite_eq_right member]
      positivity

structure BitFrame where
  bits : Bits
  defaulted : Bool
  writerWork : ℕ
  remaining : EncodedSolverBits.Tape

def drawBits (source tape : Bits) : Option (Σ _ : ℕ, Option BitFrame) :=
  (draw source tape).map fun ⟨n, result⟩ =>
    ⟨n, result.bind fun ((cut, defaulted), next) =>
      (MeasuredCorridorMaskOutput.write (StoredCorridorMaskBitDraw.encodeCut cut)).map
        fun (bits, fee) => ⟨bits, defaulted, fee, next⟩⟩

theorem drawBits_invalid {source : Bits} (tape : Bits) (invalid : MeasuredRescaleWire.unpack source = none) :
    drawBits source tape = none := by
  simp only [drawBits, draw, invalid, Option.map_none]

theorem drawBits_enough {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (enough : sampleBits A w ≤ tape.length) :
    ∃ output cut mask used, drawBits source tape = some ⟨n,some output⟩ ∧
      MeasuredCorridorMaskOutput.read n output.bits = some mask ∧ toCut mask = cut ∧ Good A w cut ∧
      output.remaining = (tape.drop used,used) ∧ used ≤ sampleBits A w ∧
      output.writerWork ≤ MeasuredCorridorMaskOutput.budget n := by
  obtain ⟨cut, defaulted, used, found, valid, count⟩ := draw_enough decoded enough
  let mask := StoredCorridorMaskBitDraw.encodeCut cut
  obtain ⟨fee, bound, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  refine ⟨⟨mask.toList,defaulted,fee,(tape.drop used,used)⟩,cut,mask,used,?_,
    MeasuredCorridorMaskOutput.read_write mask _ _ wrote,StoredCorridorMaskBitDraw.encodeCut_value cut,valid,
    rfl,count,bound⟩
  have encoded : StoredCorridorMaskBitDraw.encodeCut cut = mask := rfl
  simp only [drawBits, found, Option.map_some, Option.bind_some, encoded, wrote]

end DirectedFlowCutGap.AddressedResidualDefaultSampler
