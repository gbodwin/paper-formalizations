import OnlineReachabilityPreservers.SteinerUnaryLateHubAdmissionMachine

/-! Retain only the two chronological leg histories during the late hub phase. -/

namespace OnlineReachabilityPreservers

private abbrev HubReplayArc (n : ℕ) := Fin n × Fin n
private abbrev HubReplayHistory (n : ℕ) := List (HubReplayArc n) × List (HubReplayArc n)

/-- The incoming and outgoing requests of the exact admitted hub trace. -/
def steinerLateHubLegHistory {n : ℕ} (G : Arcs (Fin n)) (hubs : Finset (Fin n))
    (admitted : List (HubReplayArc n)) : HubReplayHistory n :=
  let requests := hitRequests G hubs admitted
  (requests.map Prod.fst,requests.map Prod.snd)

/-- Recompute current coverage from the chronological leg histories and append the admitted legs. -/
noncomputable def steinerLateHubLegStep {n : ℕ} (graph : List (HubReplayArc n)) (hubs : Finset (Fin n))
    (prior : HubReplayHistory n) (demand : HubReplayArc n) : HubReplayHistory n :=
  let G := graph.toFinset
  let purchases := steinerUnaryLateHubPurchaseRows graph prior.1 prior.2
  let served := decide (demand.1 ∈ reaches purchases.toFinset demand.2)
  let route := steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval G demand).card (hitHub G hubs demand)
  let additions := steinerUnaryLateHubAdmittedRows demand (some route) served
  (prior.1++additions.1,prior.2++additions.2)

private theorem lateLegStep_early {n : ℕ} {G : Arcs (Fin n)} (early : EarlySteinerRule G) (limit : ℕ)
    (hubs : Finset (Fin n)) (history : SteinerPhaseTraces (Fin n)) (demand : HubReplayArc n)
    (afterEarly : limit≤history.early.length) :
    (steinerPhaseStep early limit hubs history demand).early=history.early := by
  unfold steinerPhaseStep
  split
  · rfl
  · rw [ite_eq_right (Nat.not_lt.mpr afterEarly)]
    split <;> split <;> rfl

/-- Appending to the two leg lists agrees exactly with the source phase update after the early quota. -/
theorem steinerLateHubLegStep_phase {n : ℕ} (graph : List (HubReplayArc n))
    (early : EarlySteinerRule graph.toFinset) (limit : ℕ) (hubs : Finset (Fin n))
    (history : SteinerPhaseTraces (Fin n)) (demand : HubReplayArc n) (afterEarly : limit≤history.early.length) :
    steinerLateHubLegStep graph hubs (steinerLateHubLegHistory graph.toFinset hubs history.hits) demand =
      steinerLateHubLegHistory graph.toFinset hubs (steinerPhaseStep early limit hubs history demand).hits := by
  have purchases := steinerUnaryLateHubPurchaseRows_hit graph history.hits hubs
  have exactStep := steinerUnaryLateHubAdmittedRows_phase early limit hubs history demand afterEarly
  unfold steinerLateHubLegStep steinerLateHubLegHistory
  dsimp only
  rw [purchases]
  exact Prod.ext exactStep.1.symm exactStep.2.symm

/-- The replay needs the ordered leg histories and the successive original requests. -/
noncomputable def steinerLateHubLegReplay {n : ℕ} (graph : List (HubReplayArc n)) (hubs : Finset (Fin n))
    (prior : HubReplayHistory n) (arrivals : List (HubReplayArc n)) : HubReplayHistory n :=
  arrivals.foldl (steinerLateHubLegStep graph hubs) prior

/-- Every replayed late prefix agrees with the hit trace of the checked Section 5 algorithm. -/
theorem steinerLateHubLegReplay_phase {n : ℕ} (graph : List (HubReplayArc n))
    (early : EarlySteinerRule graph.toFinset) (limit : ℕ) (hubs : Finset (Fin n))
    (history : SteinerPhaseTraces (Fin n)) (arrivals : List (HubReplayArc n)) (afterEarly : limit≤history.early.length) :
    steinerLateHubLegReplay graph hubs (steinerLateHubLegHistory graph.toFinset hubs history.hits) arrivals =
      steinerLateHubLegHistory graph.toFinset hubs (arrivals.foldl (steinerPhaseStep early limit hubs) history).hits := by
  induction arrivals generalizing history with
  | nil => rfl
  | cons demand remaining ih =>
    change steinerLateHubLegReplay graph hubs
      (steinerLateHubLegStep graph hubs (steinerLateHubLegHistory graph.toFinset hubs history.hits) demand) remaining =
      steinerLateHubLegHistory graph.toFinset hubs ((demand::remaining).foldl (steinerPhaseStep early limit hubs) history).hits
    rw [steinerLateHubLegStep_phase graph early limit hubs history demand afterEarly,List.foldl_cons]
    apply ih
    rwa [lateLegStep_early early limit hubs history demand afterEarly]

end OnlineReachabilityPreservers
