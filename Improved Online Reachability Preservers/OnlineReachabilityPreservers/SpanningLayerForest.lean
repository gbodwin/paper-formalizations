import Mathlib.Combinatorics.SimpleGraph.Bipartite
import OnlineReachabilityPreservers.ForestLayerMerging

/-! Choose a forest of eligible layer copies and bound its savings. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Actual occupied layer incidences at labels eligible for merging. -/
def eligibleLayerSupports {I V C : Type*} [Fintype I] [Fintype V]
    [LinearOrder I] [LinearOrder V] (paths : C → I → List V) (eligible : Finset V) (c : C) : List V :=
  (eligible.filter (fun v => 0 < (occurrences (fun i => (paths c i).toFinset) v).card)).sort (· ≤ ·)

private theorem mem_eligibleLayerSupports {I V C : Type*} [Fintype I] [Fintype V]
    [LinearOrder I] [LinearOrder V] {paths : C → I → List V} {eligible : Finset V} {c : C} {v : V} :
    v ∈ eligibleLayerSupports paths eligible c ↔
      v ∈ eligible ∧ 0 < (occurrences (fun i => (paths c i).toFinset) v).card := by
  simp [eligibleLayerSupports]

/-- Select a spanning forest among the eligible and occupied layer
incidences. Every eligible used label keeps at least one chosen copy,
and every chosen copy is both occupied and eligible. -/
theorem exists_spanning_forest_layer_selection {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (eligible : Finset V) :
    ∃ chosen : V → Finset C,
      (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic ∧
      (pathIncidenceGraph (chosenLayerSupports chosen)).Reachable =
        (pathIncidenceGraph (eligibleLayerSupports paths eligible)).Reachable ∧
      (∀ v c, c ∈ chosen v → v ∈ eligible ∧ 0 < (occurrences (fun i => (paths c i).toFinset) v).card) ∧
      ∀ v, (chosen v).Nonempty ↔
        v ∈ eligible ∧ ∃ c, 0 < (occurrences (fun i => (paths c i).toFinset) v).card := by
  classical
  let G := pathIncidenceGraph (eligibleLayerSupports paths eligible)
  obtain ⟨F, sub, acyclic, connected⟩ := G.exists_isAcyclic_reachable_eq_le
  let chosen (v : V) := univ.filter (fun c => F.Adj (.inl c) (.inr v))
  have member {v : V} {c : C} : c ∈ chosen v ↔ F.Adj (.inl c) (.inr v) := by
    simp [chosen]
  have support (v : V) (c : C) : v ∈ chosenLayerSupports chosen c ↔ c ∈ chosen v := by
    simp [chosenLayerSupports]
  have graph : pathIncidenceGraph (chosenLayerSupports chosen) = F := by
    ext a b
    cases a with
    | inl c =>
      cases b with
      | inl d => exact iff_false_intro (fun edge => (sub edge : G.Adj (.inl c) (.inl d)).elim) |>.symm
      | inr v => exact (support v c).trans member
    | inr v =>
      cases b with
      | inl c => exact (support v c).trans (member.trans ⟨Adj.symm, Adj.symm⟩)
      | inr w => exact iff_false_intro (fun edge => (sub edge : G.Adj (.inr v) (.inr w)).elim) |>.symm
  have valid (v : V) (c : C) (on : c ∈ chosen v) :
      v ∈ eligible ∧ 0 < (occurrences (fun i => (paths c i).toFinset) v).card :=
    mem_eligibleLayerSupports.mp (sub (member.mp on))
  refine ⟨chosen, graph.symm ▸ acyclic, by rw [graph, connected], valid, ?_⟩
  intro v
  constructor
  · rintro ⟨c, on⟩
    exact ⟨(valid v c on).1, c,(valid v c on).2⟩
  · rintro ⟨selected, c, positive⟩
    have adj : G.Adj (.inr v) (.inl c) := mem_eligibleLayerSupports.mpr ⟨selected, positive⟩
    have reach : F.Reachable (.inr v) (.inl c) := by rw [connected]; exact adj.reachable
    obtain ⟨walk⟩ := reach
    have starts := walk.adj_snd (walk.not_nil_of_ne (by simp))
    generalize endpoint : walk.snd = x
    rw [endpoint] at starts
    cases x with
    | inl d => exact ⟨d, member.mpr starts.symm⟩
    | inr a => exact (sub starts : G.Adj (.inr v) (.inr a)).elim


/-- A forest on the layer tags and the chosen label copies saves at most
one fewer occupied copies than the number of layer tags. -/
theorem forest_layer_choice_savings_le {V C : Type*} [Fintype V] [Fintype C]
    [LinearOrder V] [DecidableEq C] [Nonempty C]
    (active chosen : V → Finset C)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic) :
    (∑ v : V, ((active v ∩ chosen v).card - 1)) ≤ Fintype.card C - 1 := by
  classical
  let selected (v : V) := active v ∩ chosen v
  let used := univ.filter (fun v => (selected v).Nonempty)
  let U := ↥used
  let supports (c : C) : List U :=
    ((univ : Finset U).filter (fun v => c ∈ selected v.val)).sort (· ≤ ·)
  let H := pathIncidenceGraph supports
  have mem (c : C) (v : U) : v ∈ supports c ↔ c ∈ selected v.val := by
    simp [supports]
  let projection : H →g pathIncidenceGraph (chosenLayerSupports chosen) :=
    ⟨Sum.map id Subtype.val, by
      intro a b edge
      cases a <;> cases b
      next => exact edge.elim
      next c v =>
        change v.val ∈ chosenLayerSupports chosen c
        simpa [chosenLayerSupports] using (mem_inter.mp ((mem c v).mp edge)).2
      next v c =>
        change v.val ∈ chosenLayerSupports chosen c
        simpa [chosenLayerSupports] using (mem_inter.mp ((mem c v).mp edge)).2
      next => exact edge.elim⟩
  have hH : H.IsAcyclic := forest.comap projection (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩)
  have degree (v : U) : H.degree (.inr v) = (selected v.val).card := by
    rw [← card_neighborFinset_eq_degree]
    have neighbors : H.neighborFinset (.inr v) =
        (selected v.val).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w
      rw [mem_neighborFinset]
      cases w with
      | inl c =>
        change (v ∈ supports c) ↔ _
        simp [mem]
      | inr w =>
        change False ↔ _
        simp
    rw [neighbors, card_map]
  let left : Finset (C ⊕ U) := (univ : Finset C).map ⟨Sum.inl, Sum.inl_injective⟩
  let right : Finset (C ⊕ U) := (univ : Finset U).map ⟨Sum.inr, Sum.inr_injective⟩
  have bipartite : H.IsBipartiteWith (left : Set (C ⊕ U)) (right : Set (C ⊕ U)) := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro a onLeft onRight
      cases a with
      | inl c => simp [right] at onRight
      | inr v => simp [left] at onLeft
    · intro a b edge
      cases a <;> cases b
      next => exact edge.elim
      next => exact Or.inl (by simp [left, right])
      next => exact Or.inr (by simp [left, right])
      next => exact edge.elim
  have edges : H.edgeFinset.card = ∑ v : U, (selected v.val).card := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges' bipartite]
    change (∑ w ∈ ((univ : Finset U).map ⟨Sum.inr, Sum.inr_injective⟩), H.degree w) = _
    rw [sum_map]
    exact sum_congr rfl (fun v _ => degree v)
  obtain ⟨T, sub, _, tree⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show H ≤ (⊤ : SimpleGraph (C ⊕ U)) from le_top) hH
  have edgeBound : H.edgeFinset.card + 1 ≤ Fintype.card C + Fintype.card U := by
    rw [← Fintype.card_sum, ← tree.card_edgeFinset]
    exact Nat.add_le_add_right (card_le_card (edgeFinset_mono sub)) 1
  have sumUsed : (∑ v : V, ((selected v).card - 1)) =
      ∑ v : U, ((selected v.val).card - 1) := by
    rw [← sum_subtype used (p := fun v => v ∈ used) (fun _ => Iff.rfl) (fun v => (selected v).card - 1)]
    symm
    apply sum_subset (subset_univ _)
    intro v _ absent
    have empty : selected v = ∅ := by simpa [used, not_nonempty_iff_eq_empty] using absent
    simp [empty]
  have count : (∑ v : U, ((selected v.val).card - 1)) + Fintype.card U =
      ∑ v : U, (selected v.val).card := by
    have ones : (∑ _v : U, (1 : ℕ)) = Fintype.card U := by simp
    rw [← ones, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have positive : 0 < (selected v.val).card := card_pos.mpr (mem_filter.mp v.prop).2
    omega
  change (∑ v : V, ((selected v).card - 1)) ≤ _
  rw [sumUsed]
  omega


/-- If the original occupied copy count exceeds a vertex budget by more
than the number of layer tags minus one, these forest mergers cannot
fit that budget. -/
theorem forestMergedListFamilies_activeVertices_card_add_bound {I V C : Type*}
    [Fintype I] [Fintype V] [Fintype C] [Nonempty C]
    [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (chosen : V → Finset C)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic) :
    let active (v : V) := univ.filter (fun c => 0 < (occurrences (fun i => (paths c i).toFinset) v).card)
    (∑ v, (active v).card) ≤
      (activeListVertices (coalescedListFamilies paths (forestMergeTags chosen))).card +
        (Fintype.card C - 1) := by
  classical
  dsimp only
  let active (v : V) := univ.filter (fun c => 0 < (occurrences (fun i => (paths c i).toFinset) v).card)
  let savings (v : V) := ((active v ∩ chosen v).card - 1)
  have bound := forest_layer_choice_savings_le active chosen forest
  have total : (∑ v, ((active v).card - savings v)) + ∑ v, savings v =
      ∑ v, (active v).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have subset : (active v ∩ chosen v).card ≤ (active v).card := card_le_card inter_subset_left
    dsimp [savings]
    omega
  rw [forestMergedListFamilies_activeVertices_card]
  change (∑ v, (active v).card) ≤
    (∑ v, ((active v).card - savings v)) + (Fintype.card C - 1)
  rw [← total]
  exact Nat.add_le_add_left bound _

end OnlineReachabilityPreservers
