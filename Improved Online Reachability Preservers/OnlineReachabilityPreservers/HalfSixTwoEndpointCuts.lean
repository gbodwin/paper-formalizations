import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import OnlineReachabilityPreservers.HalfSixTerminalIncidenceBlocks

/-! Incidence components after removing a pair of endpoints. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

private theorem walk_end_in_closed_set {V : Type*} {G : SimpleGraph V} {u v : V}
    (walk : G.Walk u v) {S : Set V}
    (closed : ∀ ⦃a b⦄, G.Adj a b → a ∈ S → b ∈ S) (start : u ∈ S) : v ∈ S := by
  induction walk with
  | nil => exact start
  | cons e tail ih => exact ih (closed e start)

/-- A walk to a marked endpoint contacts its residual starting component. -/
theorem exists_contact_of_incidence_deletion {V : Type*} (G : SimpleGraph V)
    {u x : V} (xu : x ≠ u) (route : G.Reachable x u) :
    ∃ y, G.Adj u y ∧ (G.deleteIncidenceSet u).Reachable x y := by
  let H := G.deleteIncidenceSet u
  let C := H.connectedComponentMk x
  have uOutside : u ∉ C.supp := by
    intro on
    have connected : H.Reachable u x :=
      SimpleGraph.ConnectedComponent.eq.mp ((C.mem_supp_iff u).mp on)
    obtain ⟨walk⟩ := connected
    cases walk with
    | nil => exact xu rfl
    | cons e tail => exact (SimpleGraph.deleteIncidenceSet_adj.mp e).2.1 rfl
  by_contra absent
  have closed : ∀ ⦃a b⦄, G.Adj a b → a ∈ C.supp → b ∈ C.supp := by
    intro a b step on
    have away : a ≠ u := fun eq => uOutside (eq ▸ on)
    by_cases atCut : b = u
    · subst b
      exact (absent ⟨a, step.symm,
        (SimpleGraph.ConnectedComponent.eq.mp ((C.mem_supp_iff a).mp on)).symm⟩).elim
    · have edge : H.Adj a b := SimpleGraph.deleteIncidenceSet_adj.mpr ⟨step, away, atCut⟩
      exact (C.mem_supp_iff b).mpr
        ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj edge).symm.trans ((C.mem_supp_iff a).mp on))
  obtain ⟨walk⟩ := route
  exact uOutside (walk_end_in_closed_set walk closed ((C.mem_supp_iff x).mpr rfl))

/-- A component after deleting two endpoints must meet the first endpoint
if deleting the second endpoint alone leaves a route to it. -/
theorem exists_contact_of_double_incidence_deletion {V : Type*} (G : SimpleGraph V)
    {u v x : V} (xu : x ≠ u)
    (route : (G.deleteIncidenceSet v).Reachable x u) :
    ∃ y, G.Adj u y ∧
      ((G.deleteIncidenceSet v).deleteIncidenceSet u).Reachable x y := by
  obtain ⟨y, around, connected⟩ := exists_contact_of_incidence_deletion (G.deleteIncidenceSet v) xu route
  exact ⟨y, (SimpleGraph.deleteIncidenceSet_adj.mp around).1, connected⟩

/-- In a graph connected after any single deletion, every component outside
a pair of deleted endpoints has a neighbor of each endpoint. -/
theorem double_incidence_deletion_contacts_both {V : Type*} (G : SimpleGraph V)
    (single : ∀ w, ∀ {x y}, x ≠ w → y ≠ w → (G.deleteIncidenceSet w).Reachable x y)
    {u v x : V} (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v) :
    (∃ y, G.Adj u y ∧ ((G.deleteIncidenceSet v).deleteIncidenceSet u).Reachable x y) ∧
    (∃ y, G.Adj v y ∧ ((G.deleteIncidenceSet v).deleteIncidenceSet u).Reachable x y) := by
  have commute : (G.deleteIncidenceSet u).deleteIncidenceSet v =
      (G.deleteIncidenceSet v).deleteIncidenceSet u := by
    ext a b
    simp only [SimpleGraph.deleteIncidenceSet_adj]
    tauto
  refine ⟨exists_contact_of_double_incidence_deletion G xu (single v xv uv), ?_⟩
  rw [← commute]
  exact exists_contact_of_double_incidence_deletion G xv (single u xu uv.symm)

/-- Removing a specified row or vertex keeps the original endpoint type. -/
def omitIncidenceEndpoint {n p : ℕ} (paths : Fin p → List (Fin n)) :
    (Fin p ⊕ Fin n) → Fin p → List (Fin n)
  | .inl i => omitIncidenceRow paths i
  | .inr v => omitIncidenceVertex paths v

theorem pathIncidenceGraph_omitEndpoint {n p : ℕ} (paths : Fin p → List (Fin n))
    (endpoint : Fin p ⊕ Fin n) :
    pathIncidenceGraph (omitIncidenceEndpoint paths endpoint) =
      (pathIncidenceGraph paths).deleteIncidenceSet endpoint := by
  ext a b
  cases endpoint <;> cases a <;> cases b <;>
    simp [omitIncidenceEndpoint, omitIncidenceRow, omitIncidenceVertex, pathIncidenceGraph,
      SimpleGraph.deleteIncidenceSet_adj, List.mem_filter, and_comm]

/-- A block without a proper single incidence cut meets both deleted
endpoints in every component outside those endpoints. -/
theorem double_incidence_cut_contacts_both {n p : ℕ} {paths : Fin p → List (Fin n)}
    (noCut : ¬ HasProperIncidenceCut paths) {u v x : Fin p ⊕ Fin n}
    (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v) :
    let G := pathIncidenceGraph paths
    let H := pathIncidenceGraph (omitIncidenceEndpoint (omitIncidenceEndpoint paths v) u)
    (∃ y, G.Adj u y ∧ H.Reachable x y) ∧ (∃ y, G.Adj v y ∧ H.Reachable x y) := by
  have single (w : Fin p ⊕ Fin n) {a b : Fin p ⊕ Fin n} (aw : a ≠ w) (bw : b ≠ w) :
      ((pathIncidenceGraph paths).deleteIncidenceSet w).Reachable a b := by
    rw [← pathIncidenceGraph_omitEndpoint]
    cases w with
    | inl i => exact reachable_omitIncidenceRow_of_no_proper_cut noCut i aw bw
    | inr j => exact reachable_omitIncidenceVertex_of_no_proper_cut noCut j aw bw
  dsimp only
  rw [pathIncidenceGraph_omitEndpoint, pathIncidenceGraph_omitEndpoint]
  exact double_incidence_deletion_contacts_both _ single uv xu xv

private theorem double_deleted_reachable_neither {V : Type*} {G : SimpleGraph V}
    {u v x y : V} (xu : x ≠ u) (xv : x ≠ v)
    (route : ((G.deleteIncidenceSet v).deleteIncidenceSet u).Reachable x y) :
    y ≠ u ∧ y ≠ v := by
  obtain ⟨walk⟩ := route.symm
  cases walk with
  | nil => exact ⟨xu, xv⟩
  | cons e tail =>
    exact ⟨(SimpleGraph.deleteIncidenceSet_adj.mp e).2.1,
      (SimpleGraph.deleteIncidenceSet_adj.mp (SimpleGraph.deleteIncidenceSet_adj.mp e).1).2.1⟩

/-- The graph of the incidence system after omitting both marked endpoints. -/
def omitIncidencePair {n p : ℕ} (paths : Fin p → List (Fin n)) (u v : Fin p ⊕ Fin n) :
    Fin p → List (Fin n) :=
  omitIncidenceEndpoint (omitIncidenceEndpoint paths v) u

private theorem pathIncidenceGraph_omitPair {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) : pathIncidenceGraph (omitIncidencePair paths u v) =
      ((pathIncidenceGraph paths).deleteIncidenceSet v).deleteIncidenceSet u := by
  simp only [omitIncidencePair, pathIncidenceGraph_omitEndpoint]

noncomputable local instance {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Fintype (pathIncidenceGraph paths).ConnectedComponent := by
  classical
  exact inferInstance

/-- The components containing only endpoints outside the deleted pair. -/
noncomputable def incidencePairResidualComponents {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) :
    Finset (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent := by
  classical
  exact univ.filter fun c => u ∉ c.supp ∧ v ∉ c.supp

private theorem residualComponent_mk_mem_iff {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v x : Fin p ⊕ Fin n) :
    (pathIncidenceGraph (omitIncidencePair paths u v)).connectedComponentMk x ∈
      incidencePairResidualComponents paths u v ↔ x ≠ u ∧ x ≠ v := by
  classical
  let H := pathIncidenceGraph (omitIncidencePair paths u v)
  let c := H.connectedComponentMk x
  simp only [incidencePairResidualComponents, mem_filter, mem_univ, true_and]
  change u ∉ c.supp ∧ v ∉ c.supp ↔ _
  constructor
  · rintro ⟨noU, noV⟩
    have on : x ∈ c.supp := (c.mem_supp_iff x).mpr rfl
    exact ⟨fun eq => noU (eq ▸ on), fun eq => noV (eq ▸ on)⟩
  · rintro ⟨xu, xv⟩
    have away {y} (on : y ∈ c.supp) : y ≠ u ∧ y ≠ v := by
      have route : H.Reachable x y :=
        (SimpleGraph.ConnectedComponent.eq.mp ((c.mem_supp_iff y).mp on)).symm
      rw [show H = _ from pathIncidenceGraph_omitPair paths u v] at route
      exact double_deleted_reachable_neither xu xv route
    exact ⟨fun on => (away on).1 rfl, fun on => (away on).2 rfl⟩

/-- Row endpoints belonging to the marked pair. -/
def incidencePairCutRows {n p : ℕ} (u v : Fin p ⊕ Fin n) : Finset (Fin p) :=
  univ.filter fun i => Sum.inl i = u ∨ Sum.inl i = v

/-- Vertex endpoints belonging to the marked pair. -/
def incidencePairCutVertices {n p : ℕ} (u v : Fin p ⊕ Fin n) : Finset (Fin n) :=
  univ.filter fun j => Sum.inr j = u ∨ Sum.inr j = v

/-- Restore all marked row endpoints in the branch of a residual component. -/
noncomputable def incidencePairBranchRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) (c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent) :
    Finset (Fin p) :=
  incidenceComponentRows (omitIncidencePair paths u v) c ∪ incidencePairCutRows u v

/-- Restore all marked vertex endpoints in the branch of a residual component. -/
noncomputable def incidencePairBranchVertices {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) (c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent) :
    Finset (Fin n) :=
  incidenceComponentVertices (omitIncidencePair paths u v) c ∪ incidencePairCutVertices u v

/-- Keep original incidences between the endpoints of the branch. -/
noncomputable def incidencePairBranchPaths {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) (c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent) :
    incidencePairBranchRows paths u v c → List (incidencePairBranchVertices paths u v c) :=
  restrictListPaths paths (incidencePairBranchVertices paths u v c) (incidencePairBranchRows paths u v c)

private theorem sum_nat_saturating_sub_le {I : Type*} (parts : Finset I) (sizes : I → ℕ) (base : ℕ) :
    (∑ c ∈ parts, (sizes c - base)) ≤ (∑ c ∈ parts, sizes c) - base := by
  classical
  induction parts using Finset.induction_on with
  | empty => simp
  | @insert c parts absent ih =>
    simp only [sum_insert absent]
    omega

private theorem incidencePairCutRows_card_le {n p : ℕ} (u v : Fin p ⊕ Fin n) :
    (incidencePairCutRows u v).card ≤ 2 := by
  classical
  cases u <;> cases v <;> simp [incidencePairCutRows, filter_or, filter_eq']
  exact (card_insert_le _ _).trans (by simp)

private theorem incidencePairCutVertices_card_le {n p : ℕ} (u v : Fin p ⊕ Fin n) :
    (incidencePairCutVertices u v).card ≤ 2 := by
  classical
  cases u <;> cases v <;> simp [incidencePairCutVertices, filter_or, filter_eq']
  exact (card_insert_le _ _).trans (by simp)

private theorem sum_branch_debits_le {A C : Type*} [Fintype A] [DecidableEq A] [DecidableEq C]
    (parts : Finset C) (owner : A → C) (cut : Finset A)
    (cutSmall : cut.card ≤ 2) (receives : ∀ a, owner a ∈ parts ↔ a ∉ cut) :
    (∑ c ∈ parts, (((univ.filter fun a => owner a = c) ∪ cut).card - 2)) ≤ Fintype.card A - 2 := by
  let fiber (c : C) : Finset A := univ.filter fun a => owner a = c
  have total : (∑ c ∈ parts, (fiber c).card) = Fintype.card A - cut.card := by
    have filterEq : (univ.filter fun a => owner a ∈ parts) = univ \ cut := by
      ext a
      simp [receives]
    rw [show (∑ c ∈ parts, (fiber c).card) = (univ.filter fun a => owner a ∈ parts).card from
      sum_card_fiberwise_eq_card_filter univ parts owner, filterEq, card_sdiff_of_subset (subset_univ cut), card_univ]
  calc
    _ = ∑ c ∈ parts, ((fiber c).card - (2 - cut.card)) := by
      apply sum_congr rfl
      intro c selected
      have disjoint : Disjoint (fiber c) cut := by
        refine disjoint_left.mpr fun a on atCut => ?_
        have same : owner a = c := (mem_filter.mp on).2
        exact (receives a).mp (same ▸ selected) atCut
      change ((fiber c ∪ cut).card - 2) = _
      rw [card_union_of_disjoint disjoint]
      omega
    _ ≤ (∑ c ∈ parts, (fiber c).card) - (2 - cut.card) :=
      sum_nat_saturating_sub_le _ _ _
    _ = _ := by rw [total]; omega

/-- Splitting at two endpoints does not increase either budget charged above two. -/
theorem incidencePairBranch_debits {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) :
    (∑ c ∈ incidencePairResidualComponents paths u v, ((incidencePairBranchRows paths u v c).card - 2)) ≤ p - 2 ∧
    (∑ c ∈ incidencePairResidualComponents paths u v, ((incidencePairBranchVertices paths u v c).card - 2)) ≤ n - 2 := by
  classical
  constructor
  · simpa only [incidencePairBranchRows, incidenceComponentRows, Fintype.card_fin] using
      sum_branch_debits_le (incidencePairResidualComponents paths u v)
        (fun i => (pathIncidenceGraph (omitIncidencePair paths u v)).connectedComponentMk (.inl i))
        (incidencePairCutRows u v) (incidencePairCutRows_card_le u v) (fun i => by
          rw [residualComponent_mk_mem_iff]
          simp [incidencePairCutRows])
  · simpa only [incidencePairBranchVertices, incidenceComponentVertices, Fintype.card_fin] using
      sum_branch_debits_le (incidencePairResidualComponents paths u v)
        (fun j => (pathIncidenceGraph (omitIncidencePair paths u v)).connectedComponentMk (.inr j))
        (incidencePairCutVertices u v) (incidencePairCutVertices_card_le u v) (fun j => by
          rw [residualComponent_mk_mem_iff]
          simp [incidencePairCutVertices])

private theorem mem_incidencePairBranchRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) (c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent)
    (i : Fin p) : i ∈ incidencePairBranchRows paths u v c ↔
      Sum.inl i ∈ c.supp ∨ Sum.inl i = u ∨ Sum.inl i = v := by
  simp [incidencePairBranchRows, incidencePairCutRows, mem_incidenceComponentRows]

private theorem mem_incidencePairBranchVertices {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) (c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent)
    (j : Fin n) : j ∈ incidencePairBranchVertices paths u v c ↔
      Sum.inr j ∈ c.supp ∨ Sum.inr j = u ∨ Sum.inr j = v := by
  simp [incidencePairBranchVertices, incidencePairCutVertices, mem_incidenceComponentVertices]

/-- Each incidence belongs to a branch. A cut-to-cut incidence may belong to several. -/
theorem incidencePairBranch_covers {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) (residual : (incidencePairResidualComponents paths u v).Nonempty)
    {i : Fin p} {j : Fin n} (on : j ∈ paths i) :
    ∃ c ∈ incidencePairResidualComponents paths u v,
      i ∈ incidencePairBranchRows paths u v c ∧ j ∈ incidencePairBranchVertices paths u v c := by
  classical
  let H := pathIncidenceGraph (omitIncidencePair paths u v)
  by_cases row : Sum.inl i = u ∨ Sum.inl i = v
  · by_cases vertex : Sum.inr j = u ∨ Sum.inr j = v
    · obtain ⟨c, selected⟩ := residual
      exact ⟨c, selected, (mem_incidencePairBranchRows ..).mpr (Or.inr row),
        (mem_incidencePairBranchVertices ..).mpr (Or.inr vertex)⟩
    · let c := H.connectedComponentMk (.inr j)
      exact ⟨c, (residualComponent_mk_mem_iff ..).mpr (not_or.mp vertex),
        (mem_incidencePairBranchRows ..).mpr (Or.inr row),
        (mem_incidencePairBranchVertices ..).mpr (Or.inl ((c.mem_supp_iff _).mpr rfl))⟩
  · let c := H.connectedComponentMk (.inl i)
    refine ⟨c, (residualComponent_mk_mem_iff ..).mpr (not_or.mp row),
      (mem_incidencePairBranchRows ..).mpr (Or.inl ((c.mem_supp_iff _).mpr rfl)), ?_⟩
    apply (mem_incidencePairBranchVertices ..).mpr
    by_cases vertex : Sum.inr j = u ∨ Sum.inr j = v
    · exact Or.inr vertex
    · have edge : H.Adj (.inl i) (.inr j) := by
        change (pathIncidenceGraph (omitIncidencePair paths u v)).Adj _ _
        rw [pathIncidenceGraph_omitPair]
        exact SimpleGraph.deleteIncidenceSet_adj.mpr
          ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨on, (not_or.mp row).2, (not_or.mp vertex).2⟩,
            (not_or.mp row).1, (not_or.mp vertex).1⟩
      exact Or.inl (c.mem_supp_of_adj_mem_supp ((c.mem_supp_iff _).mpr rfl) edge)

/-- The sum of original incidence masses retained by the branches covers the original mass. -/
theorem incidencePairBranch_mass_cover {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) (residual : (incidencePairResidualComponents paths u v).Nonempty) :
    (pieceIncidences paths univ).card ≤ ∑ c ∈ incidencePairResidualComponents paths u v,
      (pieceIncidences (incidencePairBranchPaths paths u v c) univ).card := by
  classical
  let cells (c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent) :=
    (pieceIncidences paths univ).filter
      (fun a => a.1 ∈ incidencePairBranchRows paths u v c ∧ a.2 ∈ incidencePairBranchVertices paths u v c)
  calc
    _ ≤ ((incidencePairResidualComponents paths u v).biUnion cells).card := by
      apply card_le_card
      rintro ⟨i, j⟩ on
      obtain ⟨c, selected, row, vertex⟩ :=
        incidencePairBranch_covers paths u v residual (mem_pieceIncidences.mp on).2
      exact mem_biUnion.mpr ⟨c, selected, mem_filter.mpr ⟨on, row, vertex⟩⟩
    _ ≤ ∑ c ∈ incidencePairResidualComponents paths u v, (cells c).card := card_biUnion_le
    _ = _ := by
      apply sum_congr rfl
      intro c _
      rw [← card_map (incidenceRectangleEmbedding (incidencePairBranchVertices paths u v c)
        (incidencePairBranchRows paths u v c)), incidencePairBranchPaths, pieceIncidences_restrictListPaths_map]

private theorem incidencePairBranch_nodes {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) (c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent) :
    incidenceRectangleNodes (incidencePairBranchVertices paths u v c)
      (incidencePairBranchRows paths u v c) = insert u (insert v c.supp) := by
  classical
  ext node
  cases node with
  | inl i =>
    change i ∈ incidencePairBranchRows paths u v c ↔ Sum.inl i ∈ insert u (insert v c.supp)
    rw [mem_incidencePairBranchRows, Set.mem_insert_iff, Set.mem_insert_iff]
    tauto
  | inr j =>
    change j ∈ incidencePairBranchVertices paths u v c ↔ Sum.inr j ∈ insert u (insert v c.supp)
    rw [mem_incidencePairBranchVertices, Set.mem_insert_iff, Set.mem_insert_iff]
    tauto

/-- A branch is connected when the unsplit graph has no proper single cut. -/
theorem incidencePairBranch_connected {n p : ℕ} {paths : Fin p → List (Fin n)}
    (noCut : ¬ HasProperIncidenceCut paths) {u v : Fin p ⊕ Fin n} (uv : u ≠ v)
    {c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent}
    (selected : c ∈ incidencePairResidualComponents paths u v) :
    (pathIncidenceGraph (incidencePairBranchPaths paths u v c)).Connected := by
  classical
  let G := pathIncidenceGraph paths
  have deletion := (mem_filter.mp selected).2
  obtain ⟨x, on⟩ := c.nonempty_supp
  have xu : x ≠ u := fun eq => deletion.1 (eq ▸ on)
  have xv : x ≠ v := fun eq => deletion.2 (eq ▸ on)
  obtain ⟨⟨y, ay, ry⟩, ⟨z, az, rz⟩⟩ := double_incidence_cut_contacts_both noCut uv xu xv
  have yIn : y ∈ c.supp := (c.mem_supp_iff y).mpr
    ((SimpleGraph.ConnectedComponent.eq.mpr ry).symm.trans ((c.mem_supp_iff x).mp on))
  have zIn : z ∈ c.supp := (c.mem_supp_iff z).mpr
    ((SimpleGraph.ConnectedComponent.eq.mpr rz).symm.trans ((c.mem_supp_iff x).mp on))
  have sub : pathIncidenceGraph (omitIncidencePair paths u v) ≤ G := by
    rw [pathIncidenceGraph_omitPair]
    exact (SimpleGraph.deleteIncidenceSet_le _ _).trans (SimpleGraph.deleteIncidenceSet_le _ _)
  have old : (G.induce c.supp).Connected :=
    c.connected_toSimpleGraph.mono (fun _ _ edge => sub edge)
  have both : (G.induce (insert u (insert v c.supp))).Connected :=
    connected_induce_reattach (connected_induce_reattach old zIn az) (Or.inr yIn) ay
  apply incidenceRectangle_connected_of_induce
  rwa [incidencePairBranch_nodes]

/-- At a proper double cut, each branch has strictly fewer total endpoints. -/
theorem incidencePairBranch_endpoint_count_lt {n p : ℕ} (paths : Fin p → List (Fin n))
    (u v : Fin p ⊕ Fin n) {c c' : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent}
    (other : c' ∈ incidencePairResidualComponents paths u v) (distinct : c' ≠ c) :
    (incidencePairBranchRows paths u v c).card + (incidencePairBranchVertices paths u v c).card < p + n := by
  classical
  obtain ⟨x, on⟩ := c'.nonempty_supp
  have deletion := (mem_filter.mp other).2
  have xu : x ≠ u := fun eq => deletion.1 (eq ▸ on)
  have xv : x ≠ v := fun eq => deletion.2 (eq ▸ on)
  have notOn : x ∉ c.supp := fun opposite => distinct
    (((c'.mem_supp_iff x).mp on).symm.trans ((c.mem_supp_iff x).mp opposite))
  have rowLe : (incidencePairBranchRows paths u v c).card ≤ p := by
    simpa using card_le_card (subset_univ (incidencePairBranchRows paths u v c))
  have vertexLe : (incidencePairBranchVertices paths u v c).card ≤ n := by
    simpa using card_le_card (subset_univ (incidencePairBranchVertices paths u v c))
  cases x with
  | inl i =>
    have missing : i ∉ incidencePairBranchRows paths u v c := by
      rw [mem_incidencePairBranchRows]
      exact fun h => h.elim notOn (Or.elim · xu xv)
    have proper : incidencePairBranchRows paths u v c ⊂ univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun same => missing (by rw [same]; exact mem_univ i)⟩
    have strict : (incidencePairBranchRows paths u v c).card < p := by
      simpa using card_lt_card proper
    omega
  | inr j =>
    have missing : j ∉ incidencePairBranchVertices paths u v c := by
      rw [mem_incidencePairBranchVertices]
      exact fun h => h.elim notOn (Or.elim · xu xv)
    have proper : incidencePairBranchVertices paths u v c ⊂ univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun same => missing (by rw [same]; exact mem_univ j)⟩
    have strict : (incidencePairBranchVertices paths u v c).card < n := by
      simpa using card_lt_card proper
    omega

/-- A proper pair separates residual incidence endpoints into different components. -/
def HasProperIncidencePairCut {n p : ℕ} (paths : Fin p → List (Fin n)) : Prop :=
  ∃ u v : Fin p ⊕ Fin n, u ≠ v ∧ 2 ≤ (incidencePairResidualComponents paths u v).card

/-- If no pair separates the endpoints, any two remaining endpoints are
connected after removal of any distinct pair. -/
theorem reachable_omitIncidencePair_of_no_proper_cut {n p : ℕ} {paths : Fin p → List (Fin n)}
    (noCut : ¬ HasProperIncidencePairCut paths) {u v x y : Fin p ⊕ Fin n} (uv : u ≠ v)
    (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) :
    (pathIncidenceGraph (omitIncidencePair paths u v)).Reachable x y := by
  classical
  let H := pathIncidenceGraph (omitIncidencePair paths u v)
  apply SimpleGraph.ConnectedComponent.eq.mp
  by_contra distinct
  let parts := incidencePairResidualComponents paths u v
  have xIn : H.connectedComponentMk x ∈ parts :=
    (residualComponent_mk_mem_iff ..).mpr ⟨xu, xv⟩
  have yIn : H.connectedComponentMk y ∈ parts :=
    (residualComponent_mk_mem_iff ..).mpr ⟨yu, yv⟩
  exact noCut ⟨u, v, uv, one_lt_card.mpr ⟨_, xIn, _, yIn, distinct⟩⟩

private noncomputable def finiteComponentSupport {A : Type*} [Fintype A] {G : SimpleGraph A}
    (c : G.ConnectedComponent) : Finset A := by
  classical
  exact univ.filter (fun x => x ∈ c.supp)

private theorem mem_finiteComponentSupport {A : Type*} [Fintype A] {G : SimpleGraph A}
    (c : G.ConnectedComponent) (x : A) : x ∈ finiteComponentSupport c ↔ x ∈ c.supp := by
  classical
  simp [finiteComponentSupport]

private theorem incidencePairBranch_endpoint_count {n p : ℕ} (paths : Fin p → List (Fin n))
    {u v : Fin p ⊕ Fin n} (uv : u ≠ v)
    {c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent}
    (selected : c ∈ incidencePairResidualComponents paths u v) :
    (incidencePairBranchRows paths u v c).card + (incidencePairBranchVertices paths u v c).card =
      (finiteComponentSupport c).card + 2 := by
  classical
  let A := incidencePairBranchVertices paths u v c
  let B := incidencePairBranchRows paths u v c
  let S := incidenceRectangleNodes A B
  have count : S.toFinset.card = B.card + A.card := by
    rw [Set.toFinset_card,
      Fintype.card_congr (Equiv.subtypeSum : S ≃ (↥B ⊕ ↥A)), Fintype.card_sum]
    have rows : Fintype.card {i // Sum.inl i ∈ S} = B.card := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl) :
        {i // Sum.inl i ∈ S} ≃ ↥B), Fintype.card_coe]
    have vertices : Fintype.card {j // Sum.inr j ∈ S} = A.card := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl) :
        {j // Sum.inr j ∈ S} ≃ ↥A), Fintype.card_coe]
    rw [rows, vertices]
  have outside := (mem_filter.mp selected).2
  have uAbsent : u ∉ insert v c.supp := fun on =>
    (Set.mem_insert_iff.mp on).elim uv outside.1
  change B.card + A.card = _
  have nodes : S.toFinset = insert u (insert v (finiteComponentSupport c)) := by
    ext x
    simp [S, A, B, incidencePairBranch_nodes, mem_finiteComponentSupport]
  rw [← count, nodes, card_insert_of_notMem (by simpa [mem_finiteComponentSupport] using uAbsent),
    card_insert_of_notMem (by simpa [mem_finiteComponentSupport] using outside.2)]

/-- Every double-cut branch contains both marked endpoints and a third endpoint. -/
theorem incidencePairBranch_endpoint_count_ge_three {n p : ℕ} (paths : Fin p → List (Fin n))
    {u v : Fin p ⊕ Fin n} (uv : u ≠ v)
    {c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent}
    (selected : c ∈ incidencePairResidualComponents paths u v) :
    3 ≤ (incidencePairBranchRows paths u v c).card + (incidencePairBranchVertices paths u v c).card := by
  classical
  rw [incidencePairBranch_endpoint_count paths uv selected]
  obtain ⟨x, on⟩ := c.nonempty_supp
  have pos := (show (finiteComponentSupport c).Nonempty from ⟨x, (mem_finiteComponentSupport c x).mpr on⟩).card_pos
  omega

/-- The total number of branch endpoints, debited by two per branch,
is the number of original endpoints debited by two. -/
theorem incidencePairBranch_total_debit {n p : ℕ} (paths : Fin p → List (Fin n))
    {u v : Fin p ⊕ Fin n} (uv : u ≠ v) :
    (∑ c ∈ incidencePairResidualComponents paths u v,
      ((incidencePairBranchRows paths u v c).card + (incidencePairBranchVertices paths u v c).card - 2)) =
      p + n - 2 := by
  classical
  let parts := incidencePairResidualComponents paths u v
  let owner := (pathIncidenceGraph (omitIncidencePair paths u v)).connectedComponentMk
  have fiber (c : (pathIncidenceGraph (omitIncidencePair paths u v)).ConnectedComponent) :
      finiteComponentSupport c = univ.filter (fun x => owner x = c) := by
    ext x
    simp [mem_finiteComponentSupport, SimpleGraph.ConnectedComponent.mem_supp_iff, owner]
  have residual : (univ.filter fun x => owner x ∈ parts) = (univ.erase u).erase v := by
    ext x
    simp [owner, parts, residualComponent_mk_mem_iff, and_comm]
  calc
    _ = ∑ c ∈ parts, (finiteComponentSupport c).card := by
      apply sum_congr rfl
      intro c selected
      rw [incidencePairBranch_endpoint_count paths uv selected]
      omega
    _ = (univ.filter fun x => owner x ∈ parts).card := by
      simp only [fiber]
      exact sum_card_fiberwise_eq_card_filter univ parts owner
    _ = _ := by
      rw [residual, card_erase_of_mem (mem_erase.mpr ⟨uv.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_sum]
      simp only [Fintype.card_fin]
      omega

end OnlineReachabilityPreservers
