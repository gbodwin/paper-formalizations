import OnlineReachabilityPreservers.SteinerUnaryThinServiceRecordMachine

/-! Associate each actual serialized thin reply with the directed request it served. -/

namespace OnlineReachabilityPreservers

/-- One thin request's post-update rounded edges and fallback decision. -/
structure SteinerThinServiceReply (n : ℕ) where
  request : Fin n × Fin n
  miss : Bool
  rounded : List (Fin n × Fin n)
  cuts : ℕ

/-- Compute the replies in chronology, with the same live fractional update as the native run. -/
def steinerThinServiceRepliesFrom {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (supply : ℕ) :
    List (Fin n × Fin n) → List (List Bool) → List (SteinerThinServiceReply n)
  | [], _ => []
  | demand::rest, cells =>
    let next := steinerThinLoadStep arcs keys cells ceiling demand supply
    ⟨demand,steinerThinRoundedServiceFlag samples factor next.1 demand.1 demand.2,
      steinerThinRoundedSampleArcs samples factor next.1,next.2⟩::
    steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply rest next.1

/-- The request association retains every direction and position of the supplied thin sequence. -/
theorem steinerThinServiceRepliesFrom_requests {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (supply : ℕ) (requests : List (Fin n × Fin n)) (cells : List (List Bool)) :
    (steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply requests cells).map
      SteinerThinServiceReply.request=requests := by
  induction requests generalizing cells with
  | nil => rfl
  | cons demand rest ih =>
    change demand::(steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply rest
      (steinerThinLoadStep arcs keys cells ceiling demand supply).1).map SteinerThinServiceReply.request=demand::rest
    rw [ih]

/-- The actual native service archive uses exactly the encoding of these associated replies. -/
theorem steinerThinServiceRepliesFrom_archive {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (supply : ℕ) (requests : List (Fin n × Fin n)) (cells : List (List Bool)) :
    (steinerThinNativeTraceFrom arcs keys ceiling factor samples supply requests cells).1=
      (steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply requests cells).flatMap
        (fun reply => encodeSteinerUnaryThinServiceRecord reply.miss reply.rounded reply.cuts) := by
  induction requests generalizing cells with
  | nil => rfl
  | cons demand rest ih =>
    let update := steinerThinLoadStep arcs keys cells ceiling demand supply
    change steinerUnaryThinLiveRecord samples factor update demand++
      (steinerThinNativeTraceFrom arcs keys ceiling factor samples supply rest update.1).1 =
      encodeSteinerUnaryThinServiceRecord (steinerThinRoundedServiceFlag samples factor update.1 demand.1 demand.2)
        (steinerThinRoundedSampleArcs samples factor update.1) update.2++
        (steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply rest update.1).flatMap
          (fun reply => encodeSteinerUnaryThinServiceRecord reply.miss reply.rounded reply.cuts)
    rw [steinerUnaryThinLiveRecord_frame,ih]

/-- Collect the original requests whose service records report a miss, in reveal order. -/
def steinerThinServiceFallbackRequests {n : ℕ} (replies : List (SteinerThinServiceReply n)) : List (Fin n × Fin n) :=
  (replies.filter SteinerThinServiceReply.miss).map SteinerThinServiceReply.request

/-- Every admitted fallback request has its original direction and a corresponding miss. -/
theorem steinerThinServiceFallbackRequests_mem {n : ℕ} (replies : List (SteinerThinServiceReply n)) (request : Fin n × Fin n) :
    request∈steinerThinServiceFallbackRequests replies ↔
      ∃ reply ∈ replies, reply.miss=true ∧ reply.request=request := by
  simp only [steinerThinServiceFallbackRequests,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨reply,⟨present,missed⟩,same⟩
    exact ⟨reply,present,missed,same⟩
  · rintro ⟨reply,present,missed,same⟩
    exact ⟨reply,⟨present,missed⟩,same⟩

end OnlineReachabilityPreservers
