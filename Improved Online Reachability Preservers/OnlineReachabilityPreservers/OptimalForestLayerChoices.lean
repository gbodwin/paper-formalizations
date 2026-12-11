import OnlineReachabilityPreservers.ForestEdgeComponentCount
import OnlineReachabilityPreservers.SingletonLayerMerging

/-! Spanning forests optimize the number of occupied copies saved. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

private theorem chosenLayerSupports_graph_le {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
    {left right : V → Finset C} (included : ∀ v, left v ⊆ right v) :
    pathIncidenceGraph (chosenLayerSupports left) ≤ pathIncidenceGraph (chosenLayerSupports right) := by
  intro a b edge
  have step {c : C} {v : V} (on : v ∈ chosenLayerSupports left c) : v ∈ chosenLayerSupports right c := by
    have member : c ∈ left v := by simpa [chosenLayerSupports] using on
    simpa [chosenLayerSupports] using included v member
  cases a <;> cases b
  next => exact edge.elim
  next _ _ => exact step edge
  next _ _ => exact step edge
  next => exact edge.elim

private theorem choice_nonempty_iff_reaches_left {V C : Type*} [Fintype V]
    [LinearOrder V] [DecidableEq C] (chosen : V → Finset C) (v : V) :
    (chosen v).Nonempty ↔ ∃ c, (pathIncidenceGraph (chosenLayerSupports chosen)).Reachable (.inr v) (.inl c) := by
  let G := pathIncidenceGraph (chosenLayerSupports chosen)
  constructor
  · rintro ⟨c, member⟩
    have on : v ∈ chosenLayerSupports chosen c := by simpa [chosenLayerSupports] using member
    exact ⟨c, (show G.Adj (.inr v) (.inl c) from on).reachable⟩
  · rintro ⟨c, ⟨walk⟩⟩
    have starts := walk.adj_snd (walk.not_nil_of_ne (by simp))
    generalize endpoint : walk.snd = x at starts
    cases x with
    | inl d =>
      have on : v ∈ chosenLayerSupports chosen d := starts
      exact ⟨d, by simpa [chosenLayerSupports] using on⟩
    | inr a => exact starts.elim

/-- Extend any feasible forest of selected copies to a spanning forest
of the eligible incidences. Every label with an eligible copy still
has a selected copy. -/
theorem exists_spanning_forest_choices_extending {V C : Type*} [Fintype V] [Fintype C]
    [LinearOrder V] [DecidableEq C] (eligible start : V → Finset C)
    (included : ∀ v, start v ⊆ eligible v)
    (forest : (pathIncidenceGraph (chosenLayerSupports start)).IsAcyclic) :
    ∃ chosen : V → Finset C, (∀ v, start v ⊆ chosen v) ∧ (∀ v, chosen v ⊆ eligible v) ∧
      (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic ∧
      (pathIncidenceGraph (chosenLayerSupports chosen)).Reachable =
        (pathIncidenceGraph (chosenLayerSupports eligible)).Reachable ∧
      ∀ v, (chosen v).Nonempty ↔ (eligible v).Nonempty := by
  classical
  let G := pathIncidenceGraph (chosenLayerSupports eligible)
  obtain ⟨F, lower, upper, acyclic, connected⟩ :=
    G.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic (chosenLayerSupports_graph_le included) forest
  let chosen (v : V) := univ.filter (fun c => F.Adj (.inl c) (.inr v))
  have member {v : V} {c : C} : c ∈ chosen v ↔ F.Adj (.inl c) (.inr v) := by simp [chosen]
  have support (v : V) (c : C) : v ∈ chosenLayerSupports chosen c ↔ c ∈ chosen v := by
    simp [chosenLayerSupports]
  have graph : pathIncidenceGraph (chosenLayerSupports chosen) = F := by
    ext a b
    cases a with
    | inl c =>
      cases b with
      | inl d => exact (iff_false_intro (fun edge => (upper edge : G.Adj (.inl c) (.inl d)).elim)).symm
      | inr v => exact (support v c).trans member
    | inr v =>
      cases b with
      | inl c => exact (support v c).trans (member.trans ⟨Adj.symm, Adj.symm⟩)
      | inr w => exact (iff_false_intro (fun edge => (upper edge : G.Adj (.inr v) (.inr w)).elim)).symm
  have same : (pathIncidenceGraph (chosenLayerSupports chosen)).Reachable = G.Reachable := by rw [graph, connected]
  refine ⟨chosen, ?_, ?_, graph.symm ▸ acyclic, same, ?_⟩
  · intro v c on
    apply member.mpr
    have present : v ∈ chosenLayerSupports start c := by simpa [chosenLayerSupports] using on
    exact lower (show (pathIncidenceGraph (chosenLayerSupports start)).Adj (.inl c) (.inr v) from present)
  · intro v c on
    have old : v ∈ chosenLayerSupports eligible c := upper (member.mp on)
    simpa [chosenLayerSupports] using old
  · intro v
    rw [choice_nonempty_iff_reaches_left, choice_nonempty_iff_reaches_left eligible, same]

/-- The number of copies a spanning forest will save is determined by
the eligible graph before a spanning forest is chosen. -/
noncomputable def spanningForestLayerSavings {V C : Type*} [Fintype V] [Fintype C]
    [LinearOrder V] [DecidableEq C] (eligible : V → Finset C) : ℕ :=
  Fintype.card C + ((univ : Finset V).filter (fun v => ¬ (eligible v).Nonempty)).card -
    Nat.card (pathIncidenceGraph (chosenLayerSupports eligible)).ConnectedComponent

/-- Every eligible spanning forest attains the same exact savings. -/
theorem spanningForestLayerSavings_eq {V C : Type*} [Fintype V] [Fintype C]
    [LinearOrder V] [DecidableEq C] (eligible chosen : V → Finset C)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic)
    (reaches : (pathIncidenceGraph (chosenLayerSupports chosen)).Reachable =
      (pathIncidenceGraph (chosenLayerSupports eligible)).Reachable) :
    (∑ v : V, ((chosen v).card - 1)) = spanningForestLayerSavings eligible := by
  have sameComponents :
      Nat.card (pathIncidenceGraph (chosenLayerSupports chosen)).ConnectedComponent =
        Nat.card (pathIncidenceGraph (chosenLayerSupports eligible)).ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent
    rw [reaches]
  have occupied (v : V) : (chosen v).Nonempty ↔ (eligible v).Nonempty := by
    rw [choice_nonempty_iff_reaches_left, choice_nonempty_iff_reaches_left eligible, reaches]
  have sameIsolated :
      ((univ : Finset V).filter (fun v => ¬ (chosen v).Nonempty)) =
        univ.filter (fun v => ¬ (eligible v).Nonempty) := by
    ext v
    simp [occupied]
  have count := forest_layer_choice_savings_add_components (fun _ : V => (univ : Finset C)) chosen forest
  simp only [univ_inter] at count
  change (∑ v : V, ((chosen v).card - 1)) +
      Nat.card (pathIncidenceGraph (chosenLayerSupports chosen)).ConnectedComponent =
    Fintype.card C + ((univ : Finset V).filter (fun v => ¬ (chosen v).Nonempty)).card at count
  rw [sameComponents, sameIsolated] at count
  dsimp only [spanningForestLayerSavings]
  omega

/-- Some eligible spanning forest maximizes the number of occupied
copies saved among all forests with the same eligibility rule. The
comparison is prior to any additional cap on the summed merged degree. -/
theorem exists_optimal_forest_layer_choices {V C : Type*} [Fintype V] [Fintype C]
    [LinearOrder V] [DecidableEq C] (eligible : V → Finset C) :
    ∃ chosen : V → Finset C, (∀ v, chosen v ⊆ eligible v) ∧
      (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic ∧
      (pathIncidenceGraph (chosenLayerSupports chosen)).Reachable =
        (pathIncidenceGraph (chosenLayerSupports eligible)).Reachable ∧
      (∀ v, (chosen v).Nonempty ↔ (eligible v).Nonempty) ∧
      ∀ other : V → Finset C, (∀ v, other v ⊆ eligible v) →
        (pathIncidenceGraph (chosenLayerSupports other)).IsAcyclic →
        (∑ v, ((other v).card - 1)) ≤ ∑ v, ((chosen v).card - 1) := by
  classical
  have none : (pathIncidenceGraph (chosenLayerSupports (fun _ : V => (∅ : Finset C)))).IsAcyclic := by
    have graph : pathIncidenceGraph (chosenLayerSupports (fun _ : V => (∅ : Finset C))) = ⊥ := by
      ext a b
      cases a <;> cases b <;> simp [pathIncidenceGraph, chosenLayerSupports]
    rw [graph]
    exact isAcyclic_bot
  obtain ⟨chosen, _, subset, forest, reaches, occupied⟩ :=
    exists_spanning_forest_choices_extending eligible (fun _ => ∅) (fun _ => empty_subset _) none
  refine ⟨chosen, subset, forest, reaches, occupied, ?_⟩
  intro other otherSub otherForest
  obtain ⟨ext, grows, _, extForest, extReach, extOccupied⟩ :=
    exists_spanning_forest_choices_extending eligible other otherSub otherForest
  calc
    _ ≤ ∑ v, ((ext v).card - 1) :=
      sum_le_sum (fun v _ => Nat.sub_le_sub_right (card_le_card (grows v)) 1)
    _ = spanningForestLayerSavings eligible := spanningForestLayerSavings_eq eligible ext extForest extReach
    _ = _ := (spanningForestLayerSavings_eq eligible chosen forest reaches).symm

/-- If the eligibility rule contains only occupied copies and respects
the merged load cap at each label, a spanning forest attains the exact
predicted support saving. Rectangle fitting then gives the original
budgets and frozen caps under the stated mass and support bounds. -/
theorem frozen_of_eligible_spanning_forest_with_room
    {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (eligible : V → Finset C) (simple : ∀ c i, (paths c i).Nodup)
    {half : Bool} {k n p M retention : ℕ} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (eligibleOccupied : ∀ v, eligible v ⊆ occupiedLabelLayers paths v)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vertexFit : 3 * ((∑ v, (occupiedLabelLayers paths v).card) - spanningForestLayerSavings eligible) ≤ 4 * n)
    (rowFit : 3 * (∑ c, (activeListIndices (paths c)).card) ≤ 4 * p)
    (lengthCap : ∀ c i, (paths c i).length ≤ 4 * M / p)
    (degreeCap : ∀ v c, (occurrences (fun i => (paths c i).toFinset) v).card ≤ 4 * M / n)
    (eligibleCap : ∀ v, (∑ c ∈ eligible v, (occurrences (fun i => (paths c i).toFinset) v).card) ≤ 4 * M / n)
    (massCap : (∑ c, ∑ i, (paths c i).length) ≤ M)
    (massFloor : 8 * (retention + 2) * M ≤ 9 * retention * (∑ c, ∑ i, (paths c i).length)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨chosen, selected, forest, reaches, _, _⟩ := exists_optimal_forest_layer_choices eligible
  have occupied (v : V) : chosen v ⊆ occupiedLabelLayers paths v :=
    (selected v).trans (eligibleOccupied v)
  have massAfterSaving :
      (∑ v, ((occupiedLabelLayers paths v).card - ((chosen v).card - 1))) +
        (∑ v, ((chosen v).card - 1)) = ∑ v, (occupiedLabelLayers paths v).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have le := card_le_card (occupied v)
    omega
  have exactCount : (∑ v, ((occupiedLabelLayers paths v).card - ((chosen v).card - 1))) =
      (∑ v, (occupiedLabelLayers paths v).card) - spanningForestLayerSavings eligible := by
    rw [← spanningForestLayerSavings_eq eligible chosen forest reaches, ← massAfterSaving, Nat.add_sub_cancel]
  refine frozen_of_forest_merged_layers_with_room paths chosen simple allowed forest hn hp dense long
    ?_ rowFit lengthCap degreeCap ?_ massCap massFloor
  · change 3 * (∑ v, ((occupiedLabelLayers paths v).card -
        (((occupiedLabelLayers paths v) ∩ chosen v).card - 1))) ≤ 4 * n
    simp_rw [fun v => inter_eq_right.mpr (occupied v), exactCount]
    exact vertexFit
  · intro v
    exact (sum_le_sum_of_subset_of_nonneg (selected v) (fun _ _ _ => Nat.zero_le _)).trans (eligibleCap v)

end OnlineReachabilityPreservers
