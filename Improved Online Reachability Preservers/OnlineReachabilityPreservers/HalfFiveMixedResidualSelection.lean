import OnlineReachabilityPreservers.HalfFiveReciprocalDegreeTwoCleaning
import OnlineReachabilityPreservers.MixedComponentPhaseSelection

/-! Residual incidence selection when forests and cyclic degree-two
components occur together. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Each residual incidence component is acyclic or has maximum degree two. -/
def ResidualIncidenceComponentsForestOrDegreeTwo (rows : Fin p → List V)
    (marked : Fin p → V → Option (Fin p)) : Prop :=
  let graph := residualIncidenceGraph rows marked
  ∀ c : graph.ConnectedComponent, (graph.induce c.supp).IsAcyclic ∨
    ∀ v ∈ c.supp, graph.degree v ≤ 2

theorem residualIncidenceGraph_no_four_cycle_of_mixed_components
    {rows : Fin p → List V} {marked : Fin p → V → Option (Fin p)}
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsForestOrDegreeTwo rows marked)
    {u : ResidualRowIncidence rows marked} (w : (residualIncidenceGraph rows marked).Walk u u)
    (cycle : w.IsCycle) : w.length ≠ 4 := by
  let G := residualIncidenceGraph rows marked
  let component := G.connectedComponentMk u
  have within (x : ResidualRowIncidence rows marked) (on : x ∈ w.support) :
      x ∈ component.supp := by
    exact ConnectedComponent.sound (w.takeUntil x on).reachable.symm
  have notForest : ¬(G.induce component.supp).IsAcyclic := by
    intro forest
    let lifted := w.induce component.supp within
    have mapped : (lifted.map (SimpleGraph.Embedding.induce _).toHom : G.Walk u u) = w :=
      Walk.map_induce w within
    have mappedCycle : (lifted.map (SimpleGraph.Embedding.induce _).toHom : G.Walk u u).IsCycle :=
      mapped.symm ▸ cycle
    exact forest lifted mappedCycle.of_map
  have small := (shape component).resolve_left notForest
  exact residualIncidenceGraph_no_four_cycle_of_local_degree free matched w cycle
      fun x on => small x (within x on)

/-- Each residual incidence component either has a certified fixed
two-thirds mask or has maximum degree two. -/
def ResidualIncidenceComponentsFixedMasksOrDegreeTwo (rows : Fin p → List V)
    (marked : Fin p → V → Option (Fin p)) : Prop :=
  let graph := residualIncidenceGraph rows marked
  ∀ c : graph.ConnectedComponent, Nonempty (FixedComponentMask c) ∨
    ∀ v ∈ c.supp, graph.degree v ≤ 2

theorem residualIncidenceComponentsFixedMasks_of_forests
    {rows : Fin p → List V} {marked : Fin p → V → Option (Fin p)}
    (shape : ResidualIncidenceComponentsForestOrDegreeTwo rows marked) :
    ResidualIncidenceComponentsFixedMasksOrDegreeTwo rows marked := by
  let W := ResidualRowIncidence rows marked
  let order : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  intro c
  exact (shape c).imp (fixedMask_of_acyclic_component c) id

/-- Every residual component supplies a fixed mask funding its selected
edges, or has maximum degree two. -/
def ResidualIncidenceComponentsBudgetedMasksOrDegreeTwo (rows : Fin p → List V)
    (marked : Fin p → V → Option (Fin p)) : Prop :=
  let graph := residualIncidenceGraph rows marked
  ∀ c : graph.ConnectedComponent, Nonempty (BudgetedFixedComponentMask c) ∨
    ∀ v ∈ c.supp, graph.degree v ≤ 2

/-- Residual components can use certified fixed masks, safe sparse-edge
phase masks, or the degree-two phase construction. -/
def ResidualIncidenceComponentsLocalMasksOrDegreeTwo (rows : Fin p → List V)
    (marked : Fin p → V → Option (Fin p)) : Prop :=
  let graph := residualIncidenceGraph rows marked
  ∀ c : graph.ConnectedComponent, Nonempty (BudgetedFixedComponentMask c) ∨
    Nonempty (PassiveComponentMasks c) ∨ ∀ v ∈ c.supp, graph.degree v ≤ 2

/-- The simultaneous selection for components with local mask certificates. -/
theorem residualIncidences_exist_large_reciprocal_degree_one_selection_of_local_masks
    {rows : Fin p → List V} {marked : Fin p → V → Option (Fin p)}
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsLocalMasksOrDegreeTwo rows marked) :
    let two : HalfBridgeFree (Before rows) 2 := fun k h => free (h.trans (by decide))
    let mate := residualIncidenceMate two matched
    let graph := residualIncidenceGraph rows marked
    ∃ kept : Finset (ResidualRowIncidence rows marked),
      3*Fintype.card (ResidualRowIncidence rows marked) ≤ 5*kept.card ∧
      ∀ d e : graph.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd := by
  intro two mate graph
  apply exists_large_reciprocal_degree_one_selection_of_local_masks mate
    (residualIncidenceMate_involutive two matched) (residualIncidenceMate_reverses two matched)
    (residualIncidenceMate_separate two matched) shape
  intro c degree v walk cycle inside
  apply residualIncidenceGraph_no_four_cycle_of_local_degree free matched walk cycle
  intro w on
  exact degree w ((ConnectedComponent.sound (walk.takeUntil w on).reachable.symm).trans inside)

/-- The budgeted fixed masks allow cyclic components of arbitrary
degree when their actual occupied endpoint count fits the surplus. -/
theorem residualIncidences_exist_large_reciprocal_degree_one_selection_of_budgeted_masks
    {rows : Fin p → List V} {marked : Fin p → V → Option (Fin p)}
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsBudgetedMasksOrDegreeTwo rows marked) :
    let two : HalfBridgeFree (Before rows) 2 := fun k h => free (h.trans (by decide))
    let mate := residualIncidenceMate two matched
    let graph := residualIncidenceGraph rows marked
    ∃ kept : Finset (ResidualRowIncidence rows marked),
      3*Fintype.card (ResidualRowIncidence rows marked) ≤ 5*kept.card ∧
      ∀ d e : graph.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd :=
  residualIncidences_exist_large_reciprocal_degree_one_selection_of_local_masks free matched
    (fun c => (shape c).imp id Or.inr)

/-- A fixed two-thirds mask can also handle a cyclic component of
arbitrary degree. Square exclusion is used only in the rotating case. -/
theorem residualIncidences_exist_large_reciprocal_degree_one_selection_of_fixed_masks
    {rows : Fin p → List V} {marked : Fin p → V → Option (Fin p)}
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsFixedMasksOrDegreeTwo rows marked) :
    let two : HalfBridgeFree (Before rows) 2 := fun k h => free (h.trans (by decide))
    let mate := residualIncidenceMate two matched
    let graph := residualIncidenceGraph rows marked
    ∃ kept : Finset (ResidualRowIncidence rows marked),
      3*Fintype.card (ResidualRowIncidence rows marked) ≤ 5*kept.card ∧
      ∀ d e : graph.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd :=
  residualIncidences_exist_large_reciprocal_degree_one_selection_of_budgeted_masks free matched
    (fun c => (shape c).imp (fun h => h.map FixedComponentMask.toBudgeted) id)

/-- Simultaneous residual selection for mixtures of forest components
and components of maximum degree two. -/
theorem residualIncidences_exist_large_reciprocal_degree_one_selection_of_mixed_components
    {rows : Fin p → List V} {marked : Fin p → V → Option (Fin p)}
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsForestOrDegreeTwo rows marked) :
    let two : HalfBridgeFree (Before rows) 2 := fun k h => free (h.trans (by decide))
    let mate := residualIncidenceMate two matched
    let graph := residualIncidenceGraph rows marked
    ∃ kept : Finset (ResidualRowIncidence rows marked),
      3*Fintype.card (ResidualRowIncidence rows marked) ≤ 5*kept.card ∧
      ∀ d e : graph.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd :=
  residualIncidences_exist_large_reciprocal_degree_one_selection_of_fixed_masks free matched
    (residualIncidenceComponentsFixedMasks_of_forests shape)

/-- The mixed selection repairs opposite partners in the original sublists,
keeping all marked incidences and at least three fifths of total mass. -/
theorem exists_local_opposite_partner_sublists_of_mixed_residual_components
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 4)
    (marked : Fin p → V → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsForestOrDegreeTwo rows marked) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marked i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length) :=
  exists_local_opposite_partner_sublists_of_reciprocal_selection rows simple free marked compatible
    (residualIncidences_exist_large_reciprocal_degree_one_selection_of_mixed_components free compatible shape)

/-- Mixed residual components suffice for all four frozen half-five caps
at the original averages, with retention at least one two-hundred-fiftieth. -/
theorem regularization_list_frozen_half_five_of_mixed_residual_components {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsForestOrDegreeTwo rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept,sub,_,unique,large⟩ :=
    exists_local_opposite_partner_sublists_of_mixed_residual_components rows simple four marked compatible shape
  exact regularization_list_frozen_half_five_of_large_partner_sublists rows simple free
    ⟨kept,sub,unique,large⟩ hn hp dense long

/-- The mixed-component criterion for distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_five_of_mixed_residual_components {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsForestOrDegreeTwo rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_mixed_residual_components
        rows (fun i => (valid i).2) free marked compatible shape hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

/-- The selection with fixed masks repairs opposite partners in the original sublists,
keeping all marked incidences and at least three fifths of total mass. -/
theorem exists_local_opposite_partner_sublists_of_fixed_residual_masks
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 4)
    (marked : Fin p → V → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsFixedMasksOrDegreeTwo rows marked) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marked i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length) :=
  exists_local_opposite_partner_sublists_of_reciprocal_selection rows simple free marked compatible
    (residualIncidences_exist_large_reciprocal_degree_one_selection_of_fixed_masks free compatible shape)

/-- Fixed masks and degree-two residual components suffice for all four frozen half-five caps
at the original averages, with retention at least one two-hundred-fiftieth. -/
theorem regularization_list_frozen_half_five_of_fixed_residual_masks {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsFixedMasksOrDegreeTwo rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept,sub,_,unique,large⟩ :=
    exists_local_opposite_partner_sublists_of_fixed_residual_masks rows simple four marked compatible shape
  exact regularization_list_frozen_half_five_of_large_partner_sublists rows simple free
    ⟨kept,sub,unique,large⟩ hn hp dense long

/-- The fixed-mask criterion for distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_five_of_fixed_residual_masks {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsFixedMasksOrDegreeTwo rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_fixed_residual_masks
        rows (fun i => (valid i).2) free marked compatible shape hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

/-- The selection with budgeted fixed masks repairs opposite partners in the original sublists,
keeping all marked incidences and at least three fifths of total mass. -/
theorem exists_local_opposite_partner_sublists_of_budgeted_residual_masks
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 4)
    (marked : Fin p → V → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsBudgetedMasksOrDegreeTwo rows marked) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marked i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length) :=
  exists_local_opposite_partner_sublists_of_reciprocal_selection rows simple free marked compatible
    (residualIncidences_exist_large_reciprocal_degree_one_selection_of_budgeted_masks free compatible shape)

/-- Budgeted fixed masks and degree-two residual components suffice for all four frozen half-five caps
at the original averages, with retention at least one two-hundred-fiftieth. -/
theorem regularization_list_frozen_half_five_of_budgeted_residual_masks {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsBudgetedMasksOrDegreeTwo rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept,sub,_,unique,large⟩ :=
    exists_local_opposite_partner_sublists_of_budgeted_residual_masks rows simple four marked compatible shape
  exact regularization_list_frozen_half_five_of_large_partner_sublists rows simple free
    ⟨kept,sub,unique,large⟩ hn hp dense long

/-- The budgeted fixed-mask criterion for distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_five_of_budgeted_residual_masks {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsBudgetedMasksOrDegreeTwo rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_budgeted_residual_masks
        rows (fun i => (valid i).2) free marked compatible shape hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

/-- The selection with certified local masks repairs opposite partners in the original sublists,
keeping all marked incidences and at least three fifths of total mass. -/
theorem exists_local_opposite_partner_sublists_of_local_residual_masks
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 4)
    (marked : Fin p → V → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsLocalMasksOrDegreeTwo rows marked) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i x, x ∈ rows i → marked i x ≠ none → x ∈ kept i) ∧
      UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length) :=
  exists_local_opposite_partner_sublists_of_reciprocal_selection rows simple free marked compatible
    (residualIncidences_exist_large_reciprocal_degree_one_selection_of_local_masks free compatible shape)

/-- Certified local masks and degree-two residual components suffice for all four frozen half-five caps
at the original averages, with retention at least one two-hundred-fiftieth. -/
theorem regularization_list_frozen_half_five_of_local_residual_masks {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsLocalMasksOrDegreeTwo rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have four : HalfBridgeFree (Before rows) 4 := fun _ h => free (h.trans (by decide))
  obtain ⟨kept,sub,_,unique,large⟩ :=
    exists_local_opposite_partner_sublists_of_local_residual_masks rows simple four marked compatible shape
  exact regularization_list_frozen_half_five_of_large_partner_sublists rows simple free
    ⟨kept,sub,unique,large⟩ hn hp dense long

/-- The certified local-mask criterion for distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_five_of_local_residual_masks {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (marked : Fin p → Fin n → Option (Fin p)) (compatible : MarkedOppositeCohorts rows marked)
    (shape : ResidualIncidenceComponentsLocalMasksOrDegreeTwo rows marked)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_local_residual_masks
        rows (fun i => (valid i).2) free marked compatible shape hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
