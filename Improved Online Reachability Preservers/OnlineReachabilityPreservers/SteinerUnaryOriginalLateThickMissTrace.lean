import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThickMissMachine
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinOnline

/-! Identify the detected native missed-thick event with the source controller's late fallback. -/

namespace OnlineReachabilityPreservers

private abbrev LateThickRow (n : ℕ) := Fin n × Fin n

/-- A true flag records the actual late decision for a revealed non-diagonal request. -/
noncomputable def steinerUnaryOriginalLateThickMisses {n : ℕ} (height : ℕ) (graph : List (LateThickRow n))
    (tape : List Bool) (revealed : List (LateThickRow n)) : Bool :=
  revealed.any fun demand => steinerUnaryOriginalLateThickMissFlag demand
    (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)

private theorem lateThickFlag_source {n : ℕ} (G : Arcs (Fin n)) (hubs : Finset (Fin n)) (demand : LateThickRow n) :
    steinerUnaryOriginalLateThickMissFlag demand
      (some (steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval G demand).card (hitHub G hubs demand)))=true ↔
      demand.1≠demand.2 ∧ hitHub G hubs demand=none ∧ steinerThinThreshold n<(reachInterval G demand).card := by
  cases selected : hitHub G hubs demand with
  | some vertex =>
    simp [steinerLateIntervalRoute,steinerUnaryOriginalLateThickMissFlag]
  | none =>
    by_cases thick : steinerThinThreshold n<(reachInterval G demand).card
    · simp [steinerLateIntervalRoute,thick,steinerUnaryOriginalLateThickMissFlag]
    · simp [steinerLateIntervalRoute,thick,steinerUnaryOriginalLateThickMissFlag]

private theorem lateThickCandidate_source {n : ℕ} (G : Arcs (Fin n)) (hubs : Finset (Fin n))
    (demand present : LateThickRow n) :
    present ∈ steinerUnaryLateThinCandidateRows demand
      (some (steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval G demand).card (hitHub G hubs demand))) ↔
      present=demand ∧ demand.1≠demand.2 ∧ hitHub G hubs demand=none := by
  cases hit : hitHub G hubs demand with
  | some vertex =>
    have empty : steinerUnaryLateThinCandidateRows demand (some (.hub vertex))=[] := rfl
    simp [steinerLateIntervalRoute,empty]
  | none =>
    have thin : steinerUnaryLateThinCandidateRows demand (some .thin)=(if demand.1≠demand.2 then [demand] else []) := by
      change (if true&&decide (demand.1≠demand.2) then [demand] else [])=_
      simp only [Bool.true_and,decide_eq_true_eq]
    have missed : steinerUnaryLateThinCandidateRows demand (some .missedThick)=(if demand.1≠demand.2 then [demand] else []) := by
      change (if true&&decide (demand.1≠demand.2) then [demand] else [])=_
      simp only [Bool.true_and,decide_eq_true_eq]
    by_cases thick : steinerThinThreshold n<(reachInterval G demand).card <;>
      by_cases different : demand.1≠demand.2 <;> simp [steinerLateIntervalRoute,thick,different,thin,missed]

private theorem lateThickCandidate_membership {n : ℕ} (height : ℕ) (graph : List (LateThickRow n)) (tape : List Bool)
    (hubs : Finset (Fin n)) (revealed : List (LateThickRow n)) (demand : LateThickRow n)
    (route : ∀ d : LateThickRow n, steinerUnaryOriginalLateDecisionAnswer height graph d tape=
      some (steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset d).card (hitHub graph.toFinset hubs d))) :
    demand ∈ steinerUnaryLateThinCandidates height graph tape revealed ↔
      demand∈revealed ∧ demand.1≠demand.2 ∧ hitHub graph.toFinset hubs demand=none := by
  induction revealed with
  | nil => simp [steinerUnaryLateThinCandidates]
  | cons head rest ih =>
    change demand ∈ (steinerUnaryLateThinCandidateRows head (steinerUnaryOriginalLateDecisionAnswer height graph head tape)++
      steinerUnaryLateThinCandidates height graph tape rest) ↔ _
    rw [List.mem_append,route head,lateThickCandidate_source,ih,List.mem_cons]
    constructor
    · rintro (⟨rfl,nonself,missing⟩ | ⟨seen,nonself,missing⟩)
      · exact ⟨Or.inl rfl,nonself,missing⟩
      · exact ⟨Or.inr seen,nonself,missing⟩
    · rintro ⟨rfl | same,nonself,missing⟩
      · exact Or.inl ⟨rfl,nonself,missing⟩
      · exact Or.inr ⟨same,nonself,missing⟩

private theorem lateThickAdmitted_membership {n : ℕ} (height : ℕ) (graph : List (LateThickRow n)) (tape : List Bool)
    (hubs : Finset (Fin n)) (revealed : List (LateThickRow n)) (demand : LateThickRow n)
    (route : ∀ d : LateThickRow n, steinerUnaryOriginalLateDecisionAnswer height graph d tape=
      some (steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset d).card (hitHub graph.toFinset hubs d))) :
    demand ∈ steinerUnaryLateThinReplayRows height graph tape [] revealed ↔
      demand∈revealed ∧ demand.1≠demand.2 ∧ hitHub graph.toFinset hubs demand=none := by
  let candidates := steinerUnaryLateThinCandidates height graph tape revealed
  have setEq := (insertListWithChecks_spec candidates [] List.nodup_nil).2.1
  change demand ∈ (insertListWithChecks candidates []).1.reverse ↔ _
  rw [List.mem_reverse,← List.mem_toFinset,setEq,List.toFinset_nil,Finset.empty_union,List.mem_toFinset]
  exact lateThickCandidate_membership height graph tape hubs revealed demand route

/-- For the decoded hub sample, the native watcher flags exactly the fallback of the source late phase. -/
theorem steinerUnaryOriginalLateThickMisses_phase {n : ℕ} (height : ℕ) (graph : List (LateThickRow n))
    (tape : List Bool) (early : EarlySteinerRule graph.toFinset) (limit : ℕ) (history : SteinerPhaseTraces (Fin n))
    (revealed : List (LateThickRow n)) (thinEmpty : history.thin=[])
    {fields : SteinerSeedFieldLists ((forestScale graph.toFinset height).log2+1) (Fintype.card (Fin n)) graph.toFinset.card}
    (adequate : steinerBitBudget graph.toFinset height≤tape.length)
    (decoded : steinerGraphSeedFieldsOfTape height graph (tape.take (steinerBitBudget graph.toFinset height))=some fields)
    (afterEarly : limit≤history.early.length) :
    let draws := fields.2.1.map (fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2))
    let hubs := (draws.map Prod.fst).toFinset
    steinerUnaryOriginalLateThickMisses height graph tape revealed=
      ((revealed.foldl (steinerPhaseStep early limit hubs) history).thin.any
        (fun d => decide (steinerThinThreshold n<(reachInterval graph.toFinset d).card))) := by
  intro draws hubs
  have route (d : LateThickRow n) : steinerUnaryOriginalLateDecisionAnswer height graph d tape=
      some (steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval graph.toFinset d).card
        (hitHub graph.toFinset hubs d)) := by
    unfold steinerUnaryOriginalLateDecisionAnswer
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr adequate),decoded]
    rfl
  have thinTrace := steinerUnaryOriginalLateThinPhase_selected height graph tape early limit history revealed thinEmpty
    adequate decoded afterEarly
  change steinerUnaryLateThinReplayRows height graph tape [] revealed=
    (revealed.foldl (steinerPhaseStep early limit hubs) history).thin at thinTrace
  rw [← thinTrace]
  apply Bool.eq_iff_iff.mpr
  simp only [steinerUnaryOriginalLateThickMisses,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨d,present,flag⟩
    rw [route,lateThickFlag_source] at flag
    exact ⟨d,(lateThickAdmitted_membership height graph tape hubs revealed d route).mpr ⟨present,flag.1,flag.2.1⟩,flag.2.2⟩
  · rintro ⟨d,present,thick⟩
    obtain ⟨seen,nonself,missing⟩ := (lateThickAdmitted_membership height graph tape hubs revealed d route).mp present
    exact ⟨d,seen,by rw [route,lateThickFlag_source]; exact ⟨nonself,missing,thick⟩⟩

end OnlineReachabilityPreservers
