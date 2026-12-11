import OnlineReachabilityPreservers.SpanningLayerForest

/-! Count the edges of a finite forest by its connected components. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Each connected component of a finite forest is a tree. Summing the
tree identities gives one missing edge per connected component. -/
theorem forest_card_edges_add_components {V : Type*} [Fintype V] (G : SimpleGraph V)
    (forest : G.IsAcyclic) :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Fintype.card V := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have tree (c : G.ConnectedComponent) : c.toSimpleGraph.IsTree :=
    ⟨c.connected_toSimpleGraph, forest.comap (SimpleGraph.Embedding.induce c.supp).toHom Subtype.val_injective⟩
  have splitSum (weight : V → ℕ) :
      (∑ c : G.ConnectedComponent, ∑ v : c.supp, weight v.val) = ∑ v, weight v := by
    have term (c : G.ConnectedComponent) :
        (∑ v : c.supp, weight v.val) =
          ∑ v ∈ univ.filter (fun v => G.connectedComponentMk v = c), weight v :=
      (Finset.sum_subtype _ (fun v => by simp [ConnectedComponent.mem_supp_iff]) weight).symm
    simp_rw [term]
    exact sum_fiberwise_of_maps_to (g := G.connectedComponentMk) (fun _ _ => mem_univ _) weight
  have componentDegree (c : G.ConnectedComponent) (v : c.supp) :
      c.toSimpleGraph.degree v = G.degree v.val :=
    degree_induce_of_neighborSet_subset (fun _ edge => c.mem_supp_of_adj_mem_supp v.prop edge)
  have degreeCount (c : G.ConnectedComponent) :
      (∑ v : c.supp, G.degree v.val) + 2 = 2 * Fintype.card c.supp := by
    have counted := (tree c).card_edgeFinset
    change c.toSimpleGraph.edgeFinset.card + 1 = Fintype.card c.supp at counted
    simp_rw [← componentDegree c]
    rw [sum_degrees_eq_twice_card_edges]
    omega
  have vertices : (∑ c : G.ConnectedComponent, Fintype.card c.supp) = Fintype.card V := by
    simpa using splitSum (fun _ => 1)
  have total := sum_congr rfl (fun c (_ : c ∈ (univ : Finset G.ConnectedComponent)) => degreeCount c)
  rw [sum_add_distrib, splitSum (fun v => G.degree v), sum_degrees_eq_twice_card_edges, ← mul_sum, vertices] at total
  simp only [sum_const, smul_eq_mul, card_univ] at total
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega


/-- The chosen support graph has exactly one edge per selected copy. -/
theorem chosenLayerSupports_card_edges {V C : Type*} [Fintype V] [Fintype C]
    [LinearOrder V] [DecidableEq C] (chosen : V → Finset C) :
    Nat.card (pathIncidenceGraph (chosenLayerSupports chosen)).edgeSet = ∑ v, (chosen v).card := by
  classical
  let G := pathIncidenceGraph (chosenLayerSupports chosen)
  let left : Finset (C ⊕ V) := (univ : Finset C).map ⟨Sum.inl, Sum.inl_injective⟩
  let right : Finset (C ⊕ V) := (univ : Finset V).map ⟨Sum.inr, Sum.inr_injective⟩
  have bipartite : G.IsBipartiteWith (left : Set (C ⊕ V)) (right : Set (C ⊕ V)) := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro a l r
      cases a with
      | inl c => simp [right] at r
      | inr v => simp [left] at l
    · intro a b edge
      cases a <;> cases b
      next => exact edge.elim
      next => exact Or.inl (by simp [left, right])
      next => exact Or.inr (by simp [left, right])
      next => exact edge.elim
  have degree (v : V) : G.degree (.inr v) = (chosen v).card := by
    rw [← card_neighborFinset_eq_degree]
    have neighbors : G.neighborFinset (.inr v) = (chosen v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext a
      rw [mem_neighborFinset]
      cases a with
      | inl c =>
        change v ∈ chosenLayerSupports chosen c ↔ _
        simp [chosenLayerSupports]
      | inr w =>
        change False ↔ _
        simp
    rw [neighbors, card_map]
  change Nat.card G.edgeSet = _
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← isBipartiteWith_sum_degrees_eq_card_edges' bipartite]
  change (∑ w ∈ ((univ : Finset V).map ⟨Sum.inr, Sum.inr_injective⟩), G.degree w) = _
  rw [sum_map]
  exact sum_congr rfl (fun v _ => degree v)

/-- The exact savings are the number of layer tags minus the number of
connected components containing a layer tag. The displayed identity
counts all graph components and adds back the isolated label vertices. -/
theorem forest_layer_choice_savings_add_components {V C : Type*} [Fintype V] [Fintype C]
    [LinearOrder V] [DecidableEq C]
    (active chosen : V → Finset C)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic) :
    let selected (v : V) := active v ∩ chosen v
    (∑ v : V, ((selected v).card - 1)) +
        Nat.card (pathIncidenceGraph (chosenLayerSupports selected)).ConnectedComponent =
      Fintype.card C + ((univ : Finset V).filter (fun v => ¬ (selected v).Nonempty)).card := by
  classical
  let selected (v : V) := active v ∩ chosen v
  let G := pathIncidenceGraph (chosenLayerSupports selected)
  have hle : G ≤ pathIncidenceGraph (chosenLayerSupports chosen) := by
    intro a b edge
    have keep {c : C} {v : V} (member : v ∈ chosenLayerSupports selected c) :
        v ∈ chosenLayerSupports chosen c := by
      have on : c ∈ selected v := by simpa [chosenLayerSupports] using member
      simpa [chosenLayerSupports] using (mem_inter.mp on).2
    cases a <;> cases b
    next => exact edge.elim
    next _ _ => exact keep edge
    next _ _ => exact keep edge
    next => exact edge.elim
  have count := forest_card_edges_add_components G (forest.comap (Hom.ofLE hle) Function.injective_id)
  rw [Fintype.card_sum] at count
  change Nat.card (pathIncidenceGraph (chosenLayerSupports selected)).edgeSet + _ = _ at count
  rw [chosenLayerSupports_card_edges] at count
  let occupied := (univ : Finset V).filter (fun v => (selected v).Nonempty)
  let empty := (univ : Finset V).filter (fun v => ¬ (selected v).Nonempty)
  have split : occupied.card + empty.card = Fintype.card V := by
    simpa only [card_univ] using card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => (selected v).Nonempty)
  have mass : (∑ v : V, ((selected v).card - 1)) + occupied.card = ∑ v : V, (selected v).card := by
    have ones : occupied.card = ∑ v : V, if (selected v).Nonempty then (1 : ℕ) else 0 := by
      rw [← sum_filter]
      simp [occupied]
    rw [ones, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases nonempty : (selected v).Nonempty
    · have positive := card_pos.mpr nonempty
      simp only [ite_eq_left nonempty]
      omega
    · simp [not_nonempty_iff_eq_empty.mp nonempty]
  change (∑ v : V, ((selected v).card - 1)) + Nat.card G.ConnectedComponent =
    Fintype.card C + empty.card
  omega

/-- A forest merger pays at most one fewer than the number of tags with
an occupied chosen incidence. Empty and unselected layer tags need no
budget, including the case where no incidence is chosen. -/
theorem forest_layer_choice_savings_le_active_tags {V C : Type*} [Fintype V] [Fintype C]
    [LinearOrder V] [DecidableEq C]
    (active chosen : V → Finset C)
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic) :
    (∑ v : V, ((active v ∩ chosen v).card - 1)) ≤
      ((univ : Finset V).biUnion (fun v => active v ∩ chosen v)).card - 1 := by
  classical
  let used := (univ : Finset V).biUnion (fun v => active v ∩ chosen v)
  let U := ↥used
  have subset (v : V) : active v ∩ chosen v ⊆ used :=
    fun _ on => mem_biUnion.mpr ⟨v, mem_univ _, on⟩
  by_cases someUsed : used.Nonempty
  · let : Nonempty U := ⟨⟨someUsed.choose, someUsed.choose_spec⟩⟩
    let kept (v : V) : Finset U := (active v ∩ chosen v).subtype (fun c => c ∈ used)
    have withSameCard (v : V) : (kept v).card = (active v ∩ chosen v).card := by
      rw [Finset.card_subtype]
      exact congrArg Finset.card (filter_true_of_mem (fun c on => subset v on))
    let transfer : pathIncidenceGraph (chosenLayerSupports kept) →g
        pathIncidenceGraph (chosenLayerSupports chosen) :=
      ⟨Sum.map Subtype.val id, by
        intro a b edge
        have member {c : U} {v : V} (on : v ∈ chosenLayerSupports kept c) :
            v ∈ chosenLayerSupports chosen c.val := by
          have on' : c ∈ kept v := by simpa [chosenLayerSupports] using on
          have cell : c.val ∈ active v ∩ chosen v := Finset.mem_subtype.mp on'
          simpa [chosenLayerSupports] using (mem_inter.mp cell).2
        cases a <;> cases b
        next => exact edge.elim
        next c v => exact member edge
        next v c => exact member edge
        next => exact edge.elim⟩
    have restricted := forest.comap transfer
      (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩)
    have bound := forest_layer_choice_savings_le (fun _ : V => (univ : Finset U)) kept restricted
    have count : Fintype.card U = used.card := Fintype.card_coe used
    change (∑ v : V, ((active v ∩ chosen v).card - 1)) ≤ used.card - 1
    simpa only [univ_inter, withSameCard, count] using bound
  · have free (v : V) : active v ∩ chosen v = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun c on => someUsed ⟨c, subset v on⟩)
    simp [free]

end OnlineReachabilityPreservers
