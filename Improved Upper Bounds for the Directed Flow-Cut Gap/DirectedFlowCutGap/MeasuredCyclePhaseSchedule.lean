import DirectedFlowCutGap.WeightedCycleThresholdCut
import DirectedFlowCutGap.MeasuredBandSchedule

/-! The phase schedule only needs the residues of the prefix masses.
Use the measured breakpoint scheduler even when the cycle total spans
more than one period. -/
namespace DirectedFlowCutGap.MeasuredCyclePhaseSchedule

open BinaryArithmetic (Bits value)
open PotentialBandCut (breaks gapFrequency)
open WeightedCycleThresholdCut (mass cut shortFamily)

private theorem breaks_mod {n : ℕ} (potential : Fin n → ℕ) (period : ℕ) :
    breaks (fun i => potential i%period) period = breaks potential period := by
  simp only [breaks,PotentialBandCut.breakpoint,Function.comp_def,Nat.mod_mod]

private theorem gap_mod {n : ℕ} (potential : Fin n → ℕ) (period shift : ℕ) :
    gapFrequency (fun i => potential i%period) period shift = gapFrequency potential period shift := by
  by_cases inside : shift < period
  · simp only [gapFrequency,PotentialBandCut.nextBreak,dite_eq_left inside,PotentialBandCut.nextCandidates,breaks_mod]
  · simp only [gapFrequency,PotentialBandCut.nextBreak,dite_eq_right inside]

def family {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (period : Bits) (periodValue : ℕ)
    (same : periodValue = value period) (residues : Fin n → ℕ) (positive : 0 < value period)
    (fits : ∀ i, residues i ≤ value period) : List (Finset (Fin n × Fin n)) × ℕ :=
  let reached := MeasuredBandSchedule.schedule period periodValue same residues positive fits
  (reached.1.map (cut weights periodValue),reached.2)

theorem phases_value {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (period : Bits) (periodValue : ℕ)
    (same : periodValue = value period) (residues : Fin n → ℕ) (positive : 0 < value period)
    (fits : ∀ i, residues i ≤ value period) (exactResidues : ∀ i, residues i = mass weights i.val%value period) :
    (MeasuredBandSchedule.schedule period periodValue same residues positive fits).1 =
      FloorFrequencyFamily.family (breaks (fun i : Fin n => mass weights i.val) (value period)) (value period)
        (gapFrequency (fun i : Fin n => mass weights i.val) (value period)) := by
  subst periodValue
  have residues_eq : residues = fun i => mass weights i.val%value period := funext exactResidues
  have frequency : gapFrequency (fun i : Fin n => mass weights i.val%value period) (value period) =
      gapFrequency (fun i : Fin n => mass weights i.val) (value period) :=
    funext (gap_mod (fun i : Fin n => mass weights i.val) (value period))
  simp only [MeasuredBandSchedule.schedule_value,residues_eq,breaks_mod,frequency]

theorem family_value {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (period : Bits) (periodValue : ℕ)
    (same : periodValue = value period) (residues : Fin n → ℕ) (positive : 0 < value period)
    (fits : ∀ i, residues i ≤ value period) (exactResidues : ∀ i, residues i = mass weights i.val%value period) :
    (family weights period periodValue same residues positive fits).1 = shortFamily weights (value period) := by
  subst periodValue
  unfold family
  dsimp only
  rw [phases_value weights period _ rfl residues positive fits exactResidues]
  rfl

theorem phase_inside {n shift periodValue : ℕ} (period : Bits) (same : periodValue = value period)
    (residues : Fin n → ℕ) (positive : 0 < value period) (fits : ∀ i, residues i ≤ value period)
    (included : shift ∈ (MeasuredBandSchedule.schedule period periodValue same residues positive fits).1) :
    shift < value period := by
  rw [MeasuredBandSchedule.schedule_value] at included
  exact PotentialBandCut.break_lt positive (FloorFrequencyFamily.member_support included)

theorem schedule_paid {n width : ℕ} [NeZero n] (weights : Fin n → ℕ) (period : Bits) (periodValue : ℕ)
    (same : periodValue = value period) (residues : Fin n → ℕ) (positive : 0 < value period)
    (fits : ∀ i, residues i ≤ value period) (periodFits : period.length ≤ width) :
    (family weights period periodValue same residues positive fits).2 ≤ MeasuredBandSchedule.budget n width :=
  MeasuredBandSchedule.schedule_paid period periodValue same residues positive fits periodFits

end DirectedFlowCutGap.MeasuredCyclePhaseSchedule
