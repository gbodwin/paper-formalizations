import OnlineReachabilityPreservers.SteinerUnaryThinServiceReplies
import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine

/-! Change the encoded factor while preserving every rounding decision. -/

namespace OnlineReachabilityPreservers

/-- Scaling a threshold by the factor ratio preserves the strict comparison
against every integer load multiplier. -/
theorem thinRescaledThreshold_lt (rank sourceFactor targetFactor load : ℕ)
    (sourcePositive : 0<sourceFactor) (targetPositive : 0<targetFactor) :
    targetFactor*rank/sourceFactor < targetFactor*load ↔ rank < sourceFactor*load := by
  rw [Nat.div_lt_iff_lt_mul sourcePositive]
  rw [show targetFactor*load*sourceFactor=targetFactor*(sourceFactor*load) by ac_rfl]
  exact Nat.mul_lt_mul_left targetPositive

private def thinRescaledThresholdRow {n : ℕ} (sourceFactor targetFactor : ℕ) (row : BinaryThinThresholdRow n) :
    BinaryThinThresholdRow n :=
  {row with sample := (targetFactor*binaryWordValue row.sample/sourceFactor).bits}

/-- Adjust only the threshold bits. The directed rows keep their original labels and order. -/
def steinerThinRescaleThresholdRows {n : ℕ} (sourceFactor targetFactor : ℕ)
    (rows : List (BinaryThinThresholdRow n)) : List (BinaryThinThresholdRow n) :=
  rows.map (thinRescaledThresholdRow sourceFactor targetFactor)

private theorem thinRescaledRowDecision {n : ℕ} (sourceFactor targetFactor : ℕ)
    (sourcePositive : 0<sourceFactor) (targetPositive : 0<targetFactor)
    (row : BinaryThinThresholdRow n) (cells : List (List Bool)) :
    steinerThinRoundingRowDecision cells n row.arc.1.val row.arc.2.val
      (thinRescaledThresholdRow sourceFactor targetFactor row).sample targetFactor.bits =
      steinerThinRoundingRowDecision cells n row.arc.1.val row.arc.2.val row.sample sourceFactor.bits := by
  unfold steinerThinRoundingRowDecision
  rw [(thinThresholdTestWithBinaryWork_spec _ _ _).1,(thinThresholdTestWithBinaryWork_spec _ _ _).1]
  simp only [thinRescaledThresholdRow,steinerUnaryBinaryWord_value]
  exact decide_eq_decide.mpr (thinRescaledThreshold_lt _ sourceFactor targetFactor _ sourcePositive targetPositive)

theorem steinerThinRoundedSampleArcs_rescale {n : ℕ} (sourceFactor targetFactor : ℕ)
    (sourcePositive : 0<sourceFactor) (targetPositive : 0<targetFactor)
    (rows : List (BinaryThinThresholdRow n)) (cells : List (List Bool)) :
    steinerThinRoundedSampleArcs (steinerThinRescaleThresholdRows sourceFactor targetFactor rows)
      targetFactor.bits cells = steinerThinRoundedSampleArcs rows sourceFactor.bits cells := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    let changed := thinRescaledThresholdRow sourceFactor targetFactor row
    have decision : steinerThinRoundingRowDecision cells n changed.arc.1.val changed.arc.2.val changed.sample targetFactor.bits =
        steinerThinRoundingRowDecision cells n row.arc.1.val row.arc.2.val row.sample sourceFactor.bits :=
      thinRescaledRowDecision sourceFactor targetFactor sourcePositive targetPositive row cells
    have frame : steinerThinRescaleThresholdRows sourceFactor targetFactor (row::rest) =
        changed::steinerThinRescaleThresholdRows sourceFactor targetFactor rest := rfl
    rw [frame]
    simp only [steinerThinRoundedSampleArcs,List.filter_cons,decision]
    cases selected : steinerThinRoundingRowDecision cells n row.arc.1.val row.arc.2.val row.sample sourceFactor.bits
    · simpa only [selected,Bool.false_eq_true,ite_false,steinerThinRoundedSampleArcs] using ih
    · simp only [ite_true,List.map_cons]
      exact congrArg (List.cons row.arc) ih

/-- Re-encoding the thresholds and factor preserves all native reply rows and miss flags. -/
theorem steinerThinServiceRepliesFrom_rescale {n : ℕ} (sourceFactor targetFactor : ℕ)
    (sourcePositive : 0<sourceFactor) (targetPositive : 0<targetFactor)
    (arcs keys : List (Fin n × Fin n)) (ceiling : List Bool) (rows : List (BinaryThinThresholdRow n))
    (supply : ℕ) (requests : List (Fin n × Fin n)) (cells : List (List Bool)) :
    steinerThinServiceRepliesFrom arcs keys ceiling targetFactor.bits
      (steinerThinRescaleThresholdRows sourceFactor targetFactor rows) supply requests cells =
      steinerThinServiceRepliesFrom arcs keys ceiling sourceFactor.bits rows supply requests cells := by
  induction requests generalizing cells with
  | nil => rfl
  | cons demand rest ih =>
    simp only [steinerThinServiceRepliesFrom,ih,steinerThinRoundedServiceFlag,
      steinerThinRoundedSampleArcs_rescale sourceFactor targetFactor sourcePositive targetPositive]

/-- The serialized record sequence and final fractional table agree after rescaling. -/
theorem steinerThinNativeTraceFrom_rescale {n : ℕ} (sourceFactor targetFactor : ℕ)
    (sourcePositive : 0<sourceFactor) (targetPositive : 0<targetFactor)
    (arcs keys : List (Fin n × Fin n)) (ceiling : List Bool) (rows : List (BinaryThinThresholdRow n))
    (supply : ℕ) (requests : List (Fin n × Fin n)) (cells : List (List Bool)) :
    steinerThinNativeTraceFrom arcs keys ceiling targetFactor.bits
      (steinerThinRescaleThresholdRows sourceFactor targetFactor rows) supply requests cells =
      steinerThinNativeTraceFrom arcs keys ceiling sourceFactor.bits rows supply requests cells := by
  apply Prod.ext
  · rw [steinerThinServiceRepliesFrom_archive,steinerThinServiceRepliesFrom_archive,
      steinerThinServiceRepliesFrom_rescale sourceFactor targetFactor sourcePositive targetPositive]
  · induction requests generalizing cells with
    | nil => rfl
    | cons demand rest ih =>
      simp only [steinerThinNativeTraceFrom,ih]

end OnlineReachabilityPreservers
