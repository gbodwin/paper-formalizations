import OnlineReachabilityPreservers.SteinerUnaryThinReplyFoldMachine
import OnlineReachabilityPreservers.SteinerUnaryThinServiceReplies

/-! Replay the chronological native records and collect the exact arcs and miss markers. -/

namespace OnlineReachabilityPreservers

open StateTransition

private abbrev ThinReplyReplayWord := List SteinerThinTraceSymbol
private abbrev ThinReplyReplayHost := steinerUnaryThinReplyFoldMachine
private abbrev ThinReplyReplayRun (first last : ThinReplyReplayHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinReplyReplayHost.step first (some last) ticks

private def thinReplyReplayThen {first middle last : ThinReplyReplayHost.Cfg} {x y : ℕ}
    (before : ThinReplyReplayRun first middle x) (after : ThinReplyReplayRun middle last y) :
    ThinReplyReplayRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The actual service frames occur in reveal order. -/
def encodeSteinerUnaryThinReplyRecords {n : ℕ} (replies : List (SteinerThinServiceReply n)) : ThinReplyReplayWord :=
  replies.flatMap fun reply => encodeSteinerUnaryThinServiceRecord reply.miss reply.rounded reply.cuts

/-- The result's row groups are in stack order, with each directed arc intact. -/
def steinerThinReplyFoldRoundedRows {n : ℕ} (replies : List (SteinerThinServiceReply n)) : List (Fin n × Fin n) :=
  replies.reverse.flatMap SteinerThinServiceReply.rounded

/-- Encode the exact accumulated rounded graph in the worker's alphabet. -/
def encodeSteinerUnaryThinReplyFoldArcs {n : ℕ} (arcs : List (Fin n × Fin n)) : ThinReplyReplayWord :=
  (encodeSteinerUnaryCutRowStream arcs).map Sum.inr

/-- Retain one flag for every observed miss. -/
def steinerUnaryThinReplyFoldMarkers {n : ℕ} (replies : List (SteinerThinServiceReply n)) : ThinReplyReplayWord :=
  List.replicate (replies.filter SteinerThinServiceReply.miss).length
    (Sum.inr (steinerGraphSeedWordSymbol (some true)))

private theorem thinReplyReplayArcs_append {n : ℕ} (first second : List (Fin n × Fin n)) :
    encodeSteinerUnaryThinReplyFoldArcs (first++second)=
      encodeSteinerUnaryThinReplyFoldArcs first++encodeSteinerUnaryThinReplyFoldArcs second := by
  simp only [encodeSteinerUnaryThinReplyFoldArcs,encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

/-- Charge exclusively the framed records and one final empty test. -/
def steinerUnaryThinReplyFoldReplayTime {n : ℕ} : List (SteinerThinServiceReply n) → ℕ
  | [] => 1
  | reply::rest => steinerUnaryThinReplyFoldStepTime reply.rounded reply.cuts+steinerUnaryThinReplyFoldReplayTime rest

/-- The native fold returns the exact rounded and miss streams of all records. -/
noncomputable def steinerUnaryThinReplyFoldReplayMachine_run {n : ℕ} (replies : List (SteinerThinServiceReply n))
    (edges marks carry : ThinReplyReplayWord) :
    ThinReplyReplayRun
      (steinerUnaryThinReplyFoldReady (encodeSteinerUnaryThinReplyRecords replies) edges marks carry)
      (steinerUnaryThinReplyFoldHalted (encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)++edges)
        (steinerUnaryThinReplyFoldMarkers replies++marks) carry)
      (steinerUnaryThinReplyFoldReplayTime replies) := by
  induction replies generalizing edges marks with
  | nil => exact steinerUnaryThinReplyFoldMachine_empty edges marks carry
  | cons reply rest ih =>
    let nextEdges := encodeSteinerUnaryThinReplyFoldArcs reply.rounded++edges
    let nextMarks := steinerUnaryThinReplyFoldMisses reply.miss marks
    have first := steinerUnaryThinReplyFoldMachine_one reply.miss reply.rounded reply.cuts
      (encodeSteinerUnaryThinReplyRecords rest) edges marks carry
    have run := thinReplyReplayThen first (ih nextEdges nextMarks)
    have arcWords : encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows (reply::rest))++edges=
        encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows rest)++nextEdges := by
      simp [steinerThinReplyFoldRoundedRows,nextEdges,thinReplyReplayArcs_append,List.append_assoc]
    have flags : steinerUnaryThinReplyFoldMarkers (reply::rest)++marks=
        steinerUnaryThinReplyFoldMarkers rest++nextMarks := by
      cases hit : reply.miss
      · simp [steinerUnaryThinReplyFoldMarkers,steinerUnaryThinReplyFoldMisses,nextMarks,hit]
      · simp only [steinerUnaryThinReplyFoldMarkers,List.filter_cons,hit,ite_true,List.length_cons,
          List.replicate_succ',List.append_assoc,List.singleton_append,nextMarks,steinerUnaryThinReplyFoldMisses]
        rfl
    rw [arcWords,flags]
    simpa only [steinerUnaryThinReplyFoldReplayTime,encodeSteinerUnaryThinReplyRecords,List.flatMap_cons] using run

/-- The total transitions are at most twice the exact record byte count plus one. -/
theorem steinerUnaryThinReplyFoldReplayTime_bound {n : ℕ} (replies : List (SteinerThinServiceReply n)) :
    steinerUnaryThinReplyFoldReplayTime replies≤2*(encodeSteinerUnaryThinReplyRecords replies).length+1 := by
  induction replies with
  | nil => exact le_rfl
  | cons reply rest ih =>
    have one := steinerUnaryThinReplyFoldStepTime_bound reply.miss reply.rounded reply.cuts
    simp only [steinerUnaryThinReplyFoldReplayTime,encodeSteinerUnaryThinReplyRecords,List.flatMap_cons,List.length_append] at *
    omega

/-- An empty marker stream is exactly the absence of a miss at all revealed prefixes. -/
theorem steinerUnaryThinReplyFoldMarkers_isEmpty {n : ℕ} (replies : List (SteinerThinServiceReply n)) :
    (steinerUnaryThinReplyFoldMarkers replies).isEmpty=true ↔ ¬ ∃ reply ∈ replies, reply.miss=true := by
  rw [List.isEmpty_iff,steinerUnaryThinReplyFoldMarkers,List.replicate_eq_nil_iff,List.length_eq_zero_iff]
  constructor
  · intro empty
    rintro ⟨reply,seen,miss⟩
    have inside : reply ∈ replies.filter SteinerThinServiceReply.miss :=
      List.mem_filter.mpr ⟨seen,miss⟩
    rw [empty] at inside
    exact List.not_mem_nil inside
  · intro absent
    by_contra nonempty
    obtain ⟨reply,seen⟩ := List.exists_mem_of_ne_nil _ nonempty
    have both := List.mem_filter.mp seen
    exact absent ⟨reply,both.1,both.2⟩

/-- Reversing the order of arc batches leaves their exact union unchanged. -/
theorem steinerThinReplyFoldRoundedRows_set {n : ℕ} (replies : List (SteinerThinServiceReply n)) :
    (steinerThinReplyFoldRoundedRows replies).toFinset=(replies.flatMap SteinerThinServiceReply.rounded).toFinset := by
  ext edge
  simp only [steinerThinReplyFoldRoundedRows,List.mem_toFinset,List.mem_flatMap,List.mem_reverse]

/-- Directly collect the actual chronological reply stream emitted by the native thin solver. -/
noncomputable def steinerUnaryThinReplyFoldReplayMachine_live {n : ℕ}
    (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n))
    (supply : ℕ) (requests : List (Fin n × Fin n)) (cells : List (List Bool))
    (edges marks carry : ThinReplyReplayWord) :
    let replies := steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply requests cells
    let trace := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply requests cells
    ThinReplyReplayRun
      (steinerUnaryThinReplyFoldReady trace.1 edges marks carry)
      (steinerUnaryThinReplyFoldHalted (encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)++edges)
        (steinerUnaryThinReplyFoldMarkers replies++marks) carry)
      (2*trace.1.length+1) := by
  intro replies trace
  have recordsEq : trace.1=encodeSteinerUnaryThinReplyRecords replies :=
    steinerThinServiceRepliesFrom_archive arcs keys ceiling factor samples supply requests cells
  have run := steinerUnaryThinReplyFoldReplayMachine_run replies edges marks carry
  have clock := steinerUnaryThinReplyFoldReplayTime_bound replies
  rw [← recordsEq] at run clock
  exact ⟨run.toEvalsTo,run.steps_le_m.trans clock⟩

end OnlineReachabilityPreservers
