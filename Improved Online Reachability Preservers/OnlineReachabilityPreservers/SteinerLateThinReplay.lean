import OnlineReachabilityPreservers.SteinerUnaryLateThinCandidateMachine
import OnlineReachabilityPreservers.SteinerUnarySccAdjacencyRowsMachine

/-! Keep the first occurrence of each non-diagonal late no-hit request, in arrival order. -/

namespace OnlineReachabilityPreservers

private abbrev ThinReplayArc (n : ℕ) := Fin n × Fin n

/-- Read each original late request using the same finite tape and collect the eligible candidates. -/
noncomputable def steinerUnaryLateThinCandidates {n : ℕ} (height : ℕ) (graph : List (ThinReplayArc n))
    (tape : List Bool) (requests : List (ThinReplayArc n)) : List (ThinReplayArc n) :=
  requests.flatMap (fun request => steinerUnaryLateThinCandidateRows request
    (steinerUnaryOriginalLateDecisionAnswer height graph request tape))

/-- Use the native insertion order on reversed histories and return the chronological result. -/
noncomputable def steinerUnaryLateThinReplayRows {n : ℕ} (height : ℕ) (graph : List (ThinReplayArc n))
    (tape : List Bool) (history requests : List (ThinReplayArc n)) : List (ThinReplayArc n) :=
  (insertListWithChecks (steinerUnaryLateThinCandidates height graph tape requests) history.reverse).1.reverse

private theorem thinReplayRowsAppend {n : ℕ} (left right : List (ThinReplayArc n)) :
    encodeSteinerUnaryCutRowStream (left++right)=encodeSteinerUnaryCutRowStream left++encodeSteinerUnaryCutRowStream right := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

/-- The candidate stream consists solely of original requests and does not increase their byte count. -/
theorem steinerUnaryLateThinCandidates_encoded_length_le {n : ℕ} (height : ℕ) (graph : List (ThinReplayArc n))
    (tape : List Bool) (requests : List (ThinReplayArc n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnaryLateThinCandidates height graph tape requests)).length≤
      (encodeSteinerUnaryCutRowStream requests).length := by
  induction requests with
  | nil => rfl
  | cons demand rest ih =>
    change (encodeSteinerUnaryCutRowStream (steinerUnaryLateThinCandidateRows demand
      (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)++steinerUnaryLateThinCandidates height graph tape rest)).length≤_
    rw [show demand::rest=[demand]++rest from rfl,thinReplayRowsAppend,thinReplayRowsAppend,List.length_append,List.length_append]
    apply Nat.add_le_add _ ih
    unfold steinerUnaryLateThinCandidateRows
    split
    · exact le_rfl
    · exact Nat.zero_le _

private theorem thinReplayInsertAppend {A : Type} [DecidableEq A] (left right seen : List A) :
    (insertListWithChecks (left++right) seen).1=(insertListWithChecks right (insertListWithChecks left seen).1).1 := by
  induction left generalizing seen with
  | nil => rfl
  | cons key rest ih =>
    simp only [List.cons_append,insertListWithChecks]
    exact ih _

private theorem thinReplayInsertOne {n : ℕ} (history : List (ThinReplayArc n)) (demand : ThinReplayArc n)
    (route : Option (SteinerLateIntervalRoute n)) :
    (insertListWithChecks (steinerUnaryLateThinCandidateRows demand route) history.reverse).1.reverse =
      history++(if demand∈history then [] else steinerUnaryLateThinCandidateRows demand route) := by
  unfold steinerUnaryLateThinCandidateRows
  split
  · have check := (memScanWithChecks_spec demand history.reverse).1
    change (if (anyWithChecks (fun pair => decide (demand=pair)) history.reverse).1 then history.reverse
      else demand::history.reverse).reverse=history++(if demand∈history then [] else [demand])
    rw [check]
    by_cases member : demand∈history
    · simp [member]
    · simp [member]
  · simp [insertListWithChecks]

/-- Apply the same reversed-history insertion before replaying the remaining arrivals. -/
theorem steinerUnaryLateThinReplayRows_cons {n : ℕ} (height : ℕ) (graph : List (ThinReplayArc n)) (tape : List Bool)
    (history : List (ThinReplayArc n)) (demand : ThinReplayArc n) (rest : List (ThinReplayArc n)) :
    let candidates := steinerUnaryLateThinCandidateRows demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)
    let next := (insertListWithChecks candidates history.reverse).1.reverse
    steinerUnaryLateThinReplayRows height graph tape history (demand::rest)=
      steinerUnaryLateThinReplayRows height graph tape next rest := by
  intro candidates next
  unfold steinerUnaryLateThinReplayRows
  change (insertListWithChecks (candidates++steinerUnaryLateThinCandidates height graph tape rest) history.reverse).1.reverse=
    (insertListWithChecks (steinerUnaryLateThinCandidates height graph tape rest) next.reverse).1.reverse
  rw [thinReplayInsertAppend]
  change _=(insertListWithChecks (steinerUnaryLateThinCandidates height graph tape rest)
    (insertListWithChecks candidates history.reverse).1.reverse.reverse).1.reverse
  rw [List.reverse_reverse]

private theorem thinReplayKeepsEarly {n : ℕ} {G : Arcs (Fin n)} (early : EarlySteinerRule G) (limit : ℕ)
    (hubs : Finset (Fin n)) (history : SteinerPhaseTraces (Fin n)) (demand : ThinReplayArc n)
    (afterEarly : limit≤history.early.length) :
    (steinerPhaseStep early limit hubs history demand).early=history.early := by
  unfold steinerPhaseStep
  split
  · rfl
  · rw [ite_eq_right (Nat.not_lt.mpr afterEarly)]
    split <;> split <;> rfl

/-- After the early quota and successful seed decoding, the chronological candidate filter gives the exact thin trace. -/
theorem steinerUnaryLateThinReplayRows_phase {n : ℕ} (height : ℕ) (graph : List (ThinReplayArc n)) (tape : List Bool)
    (early : EarlySteinerRule graph.toFinset) (limit : ℕ) (history : SteinerPhaseTraces (Fin n))
    (requests : List (ThinReplayArc n))
    {fields : SteinerSeedFieldLists ((forestScale graph.toFinset height).log2+1) (Fintype.card (Fin n)) graph.toFinset.card}
    (adequate : steinerBitBudget graph.toFinset height≤tape.length)
    (decoded : steinerGraphSeedFieldsOfTape height graph (tape.take (steinerBitBudget graph.toFinset height))=some fields)
    (afterEarly : limit≤history.early.length) :
    let draws := fields.2.1.map (fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2))
    let hubs := (draws.map Prod.fst).toFinset
    steinerUnaryLateThinReplayRows height graph tape history.thin requests=
      (requests.foldl (steinerPhaseStep early limit hubs) history).thin := by
  intro draws hubs
  have mode (d : ThinReplayArc n) : steinerUnaryOriginalLateDecisionAnswer height graph d tape =
      some (steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset d).card (hitHub graph.toFinset hubs d)) := by
    unfold steinerUnaryOriginalLateDecisionAnswer
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr adequate),decoded]
    rfl
  induction requests generalizing history with
  | nil => simp [steinerUnaryLateThinReplayRows,steinerUnaryLateThinCandidates,insertListWithChecks]
  | cons demand rest ih =>
    rw [steinerUnaryLateThinReplayRows_cons]
    let advanced := steinerPhaseStep early limit hubs history demand
    have step : (insertListWithChecks (steinerUnaryLateThinCandidateRows demand
      (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)) history.thin.reverse).1.reverse=advanced.thin := by
      rw [thinReplayInsertOne,mode]
      exact (steinerUnaryLateThinCandidateRows_phase early limit hubs history demand afterEarly).symm
    rw [step]
    have available : limit≤advanced.early.length := by
      rw [show advanced.early=history.early from thinReplayKeepsEarly early limit hubs history demand afterEarly]
      exact afterEarly
    exact ih advanced available

end OnlineReachabilityPreservers
