import OnlineReachabilityPreservers.SteinerEarlyRound

/-! The expanded early purchases and permanent fallback can be maintained as requests arrive. -/

namespace OnlineReachabilityPreservers

open Finset

variable {V : Type*} [LinearOrder V] [Fintype V]

private theorem earlyOneMorePrefix {α : Type*} (trace : List α) (request : α) :
    (trace++[request]).inits = trace.inits++[trace++[request]] := by
  rw [List.inits_append]
  simp

/-- The new prefix adds precisely the newest miss to the persistent fallback test. -/
theorem earlyRoundFallback_append_singleton (G : Arcs V) (h : ℕ) (trace : List (V × V))
    (request : V × V) (samples : EarlyRoundSample G h) :
    earlyRoundFallback G h (trace++[request]) samples ↔
      earlyRoundFallback G h trace samples ∨ earlyRoundMiss G h (trace++[request]) samples := by
  simp only [earlyRoundFallback,earlyOneMorePrefix,List.mem_toFinset,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨oldPrefix,old|rfl,miss⟩
    · exact Or.inl ⟨oldPrefix,old,miss⟩
    · exact Or.inr miss
  · rintro (⟨oldPrefix,old,miss⟩|miss)
    · exact ⟨oldPrefix,Or.inl old,miss⟩
    · exact ⟨trace++[request],Or.inr rfl,miss⟩

/-- The purchased metric edges grow by the exact links from the one new nonempty prefix. -/
theorem earlyMetricPurchases_append_singleton (G : Arcs V) (h : ℕ) (trace : List (V × V))
    (request : V × V) (samples : EarlyRoundSample G h) :
    earlyMetricPurchases G h (trace++[request]) samples =
      earlyMetricPurchases G h trace samples ∪ earlyMetricAt G h (trace++[request]) samples := by
  have nonempty : trace++[request] ≠ [] := by simp
  have one : [trace++[request]].toFinset = {trace++[request]} := by simp
  simp only [earlyMetricPurchases,earlyOneMorePrefix,List.toFinset_append,one,
    Finset.union_biUnion,Finset.singleton_biUnion,ite_eq_right nonempty]

private theorem earlyExpandUnion (G : Arcs V) {h : ℕ} (a b : Arcs (HeightForestVertex V h)) :
    expandHeightForest G (a ∪ b) = expandHeightForest G a ∪ expandHeightForest G b := by
  simp only [expandHeightForest,expandLabelledLinks,Finset.union_biUnion]

/-- The state keeps the permanent miss flag and the graph already purchased. -/
def earlyPersistentRoundState (G : Arcs V) (h : ℕ) (trace : List (V × V))
    (samples : EarlyRoundSample G h) : Bool × Arcs V :=
  (decide (earlyRoundFallback G h trace samples),earlyRoundedGraph G h trace samples)

/-- Advance once using only the revealed prefix, the fixed sample, and the persistent state. -/
def earlyPersistentRoundStep (G : Arcs V) (h : ℕ) (trace : List (V × V))
    (samples : EarlyRoundSample G h) (state : Bool × Arcs V) : Bool × Arcs V :=
  if state.1 then state
  else if earlyRoundMiss G h trace samples then (true,G)
  else (false,state.2 ∪ expandHeightForest G (earlyMetricAt G h trace samples))

/-- One chronological update agrees with exact prefix semantics, including permanent fallback. -/
theorem earlyPersistentRoundStep_eq (G : Arcs V) (h : ℕ) (trace : List (V × V))
    (request : V × V) (samples : EarlyRoundSample G h) :
    earlyPersistentRoundStep G h (trace++[request]) samples (earlyPersistentRoundState G h trace samples) =
      earlyPersistentRoundState G h (trace++[request]) samples := by
  let next := trace++[request]
  have fallback : earlyRoundFallback G h next samples ↔
      earlyRoundFallback G h trace samples ∨ earlyRoundMiss G h next samples :=
    earlyRoundFallback_append_singleton G h trace request samples
  change earlyPersistentRoundStep G h next samples (earlyPersistentRoundState G h trace samples) =
    earlyPersistentRoundState G h next samples
  by_cases prior : earlyRoundFallback G h trace samples
  · have fired := fallback.mpr (Or.inl prior)
    simp only [earlyPersistentRoundStep,earlyPersistentRoundState,earlyRoundedGraph,decide_eq_true prior,
      decide_eq_true fired,ite_true,ite_eq_left prior,ite_eq_left fired]
  · by_cases miss : earlyRoundMiss G h next samples
    · have fired := fallback.mpr (Or.inr miss)
      simp only [earlyPersistentRoundStep,earlyPersistentRoundState,earlyRoundedGraph,decide_eq_false prior,
        decide_eq_true fired,ite_eq_right (by decide : ¬ (false : Bool) = true),ite_eq_left miss,ite_eq_left fired]
    · have keep : ¬ earlyRoundFallback G h next samples := fun holds => (fallback.mp holds).elim prior miss
      have bought : earlyMetricPurchases G h next samples =
          earlyMetricPurchases G h trace samples ∪ earlyMetricAt G h next samples :=
        earlyMetricPurchases_append_singleton G h trace request samples
      simp only [earlyPersistentRoundStep,earlyPersistentRoundState,earlyRoundedGraph,decide_eq_false prior,
        decide_eq_false keep,ite_eq_right (by decide : ¬ (false : Bool) = true),ite_eq_right miss,ite_eq_right prior,ite_eq_right keep,bought,earlyExpandUnion]

/-- Continue a saved prefix in arrival order, emitting the purchased graph after each new request. -/
def earlyPersistentRoundReplayFrom (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h) :
    List (V × V) → (Bool × Arcs V) → List (V × V) → List (Arcs V)
  | _,_,[] => []
  | trace,state,demand::rest =>
    let next := trace++[demand]
    let advanced := earlyPersistentRoundStep G h next samples state
    advanced.2::earlyPersistentRoundReplayFrom G h samples next advanced rest

/-- The chronological replay returns exactly the original early graph for each newly revealed prefix. -/
theorem earlyPersistentRoundReplayFrom_eq (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h)
    (trace future : List (V × V)) :
    earlyPersistentRoundReplayFrom G h samples trace (earlyPersistentRoundState G h trace samples) future =
      future.inits.tail.map (fun arrivals => earlyRoundedGraph G h (trace++arrivals) samples) := by
  induction future generalizing trace with
  | nil => rfl
  | cons demand rest ih =>
    rw [earlyPersistentRoundReplayFrom,earlyPersistentRoundStep_eq,ih,List.inits_cons,List.tail_cons,List.map_map]
    cases rest with
    | nil => rfl
    | cons a b =>
      rw [List.inits_cons]
      simp only [List.map_cons,List.tail_cons,earlyPersistentRoundState,List.map_map,Function.comp_def,List.cons_append,
        List.append_assoc,List.nil_append]

/-- Starting at the empty graph yields exactly the early-phase graph trace, including its initial prefix. -/
theorem earlyPersistentRoundReplay_eq (G : Arcs V) (h : ℕ) (samples : EarlyRoundSample G h) (arrivals : List (V × V)) :
    (∅ : Arcs V)::earlyPersistentRoundReplayFrom G h samples [] (false,∅) arrivals =
      arrivals.inits.map (fun trace => earlyRoundedGraph G h trace samples) := by
  have empty : earlyPersistentRoundState G h [] samples = (false,∅) := by
    have keep : ¬ earlyRoundFallback G h [] samples := by
      simp [earlyRoundFallback,earlyRoundMiss]
    simp only [earlyPersistentRoundState,decide_eq_false keep,earlyRoundedGraph_empty]
  rw [← empty,earlyPersistentRoundReplayFrom_eq]
  cases arrivals <;> simp [earlyRoundedGraph_empty]

end OnlineReachabilityPreservers
