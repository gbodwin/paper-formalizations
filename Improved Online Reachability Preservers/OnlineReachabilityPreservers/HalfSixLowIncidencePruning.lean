import OnlineReachabilityPreservers.HalfSixTwoEndpointCuts

/-! Removing one endpoint from an incidence block, with exact mass accounting. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

private theorem induced_reachable_after_delete {A : Type*} {G : SimpleGraph A} {u x y : A}
    (route : (G.deleteIncidenceSet u).Reachable x y) (offX : x ≠ u) (offY : y ≠ u) :
    (G.induce {z | z ≠ u}).Reachable ⟨x, offX⟩ ⟨y, offY⟩ := by
  obtain ⟨walk⟩ := route
  induction walk with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons step tail ih =>
    obtain ⟨edge, awayX, awayZ⟩ := SimpleGraph.deleteIncidenceSet_adj.mp step
    exact (SimpleGraph.Adj.reachable (show (G.induce {z | z ≠ u}).Adj ⟨_, offX⟩ ⟨_, awayZ⟩ from edge)).trans
      (ih awayZ offY)

/-- In a terminal incidence block, removing a row and restricting to the
remaining endpoint types leaves a connected graph. -/
theorem incidence_connected_after_removing_row {n p : ℕ} {paths : Fin p → List (Fin n)} (hn : 0 < n)
    (single : ¬ HasProperIncidenceCut paths) (r : Fin p) :
    (pathIncidenceGraph (restrictListPaths paths univ (univ.erase r))).Connected := by
  classical
  let w : Fin n := ⟨0, hn⟩
  have nodes : incidenceRectangleNodes (univ : Finset (Fin n)) (univ.erase r) =
      {x | x ≠ (Sum.inl r : Fin p ⊕ Fin n)} := by
    ext x
    cases x <;> simp [incidenceRectangleNodes]
  apply incidenceRectangle_connected_of_induce
  rw [nodes, SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨Sum.inr w, by simp⟩⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have route := reachable_omitIncidenceRow_of_no_proper_cut single r hx hy
  -- The deleted-endpoint graph supplies the intermediate walk.
  exact induced_reachable_after_delete (by
    rwa [← pathIncidenceGraph_omitEndpoint]) hx hy

/-- In a terminal incidence block, removing a label and restricting to the
remaining endpoint types leaves a connected graph. -/
theorem incidence_connected_after_removing_label {n p : ℕ} {paths : Fin p → List (Fin n)} (hp : 0 < p)
    (single : ¬ HasProperIncidenceCut paths) (v : Fin n) :
    (pathIncidenceGraph (restrictListPaths paths (univ.erase v) univ)).Connected := by
  classical
  let i : Fin p := ⟨0, hp⟩
  have nodes : incidenceRectangleNodes (univ.erase v) (univ : Finset (Fin p)) =
      {x | x ≠ (Sum.inr v : Fin p ⊕ Fin n)} := by
    ext x
    cases x <;> simp [incidenceRectangleNodes]
  apply incidenceRectangle_connected_of_induce
  rw [nodes, SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨Sum.inl i, by simp⟩⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have route := reachable_omitIncidenceVertex_of_no_proper_cut single v hx hy
  exact induced_reachable_after_delete (by
    rwa [← pathIncidenceGraph_omitEndpoint]) hx hy

/-- In a simple family, the mass of a rectangular restriction counts exactly its surviving incidences. -/
theorem incidence_mass_restrict_rectangle {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (A : Finset (Fin n)) (B : Finset (Fin p)) :
    (∑ i, (restrictListPaths paths A B i).length) =
      ((pieceIncidences paths univ).filter (fun a => a.1 ∈ B ∧ a.2 ∈ A)).card := by
  classical
  have branchSimple (i : B) : (restrictListPaths paths A B i).Nodup :=
    restrictListPath_nodup (simple i.val) A
  rw [← pieceIncidences_card branchSimple univ, ← card_map (incidenceRectangleEmbedding A B),
    pieceIncidences_restrictListPaths_map]

/-- Deleting a row loses exactly its own incidences. -/
theorem incidence_mass_after_removing_row {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (r : Fin p) :
    (∑ i, (restrictListPaths paths univ (univ.erase r) i).length) + (paths r).length =
      ∑ i, (paths i).length := by
  classical
  let cells := pieceIncidences paths univ
  let embed : Fin n ↪ Fin p × Fin n := ⟨fun j => (r, j), fun _ _ same => congrArg Prod.snd same⟩
  have removed : (cells.filter fun a => a.1 = r) = (paths r).toFinset.map embed := by
    ext a
    rcases a with ⟨i, j⟩
    simp only [cells, mem_filter, mem_pieceIncidences, mem_univ, true_and, mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨on, eq⟩
      subst i
      exact ⟨j, on, rfl⟩
    · rintro ⟨k, on, same⟩
      change (r, k) = (i, j) at same
      cases same
      exact ⟨on, rfl⟩
  have kept : (∑ i, (restrictListPaths paths univ (univ.erase r) i).length) =
      (cells.filter fun a => a.1 ≠ r).card := by
    rw [incidence_mass_restrict_rectangle paths simple]
    simp [cells]
  have both := card_filter_add_card_filter_not (s := cells) (fun a => a.1 = r)
  rw [removed, card_map, List.toFinset_card_of_nodup (simple r), ← kept,
    show cells.card = _ from pieceIncidences_card simple univ] at both
  omega

/-- Deleting a label loses exactly the number of rows that contain it. -/
theorem incidence_mass_after_removing_label {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (v : Fin n) :
    (∑ i, (restrictListPaths paths (univ.erase v) univ i).length) +
      (univ.filter fun i => v ∈ paths i).card = ∑ i, (paths i).length := by
  classical
  let cells := pieceIncidences paths univ
  let embed : Fin p ↪ Fin p × Fin n := ⟨fun i => (i, v), fun _ _ same => congrArg Prod.fst same⟩
  have removed : (cells.filter fun a => a.2 = v) = (univ.filter fun i => v ∈ paths i).map embed := by
    ext a
    rcases a with ⟨i, j⟩
    simp only [cells, mem_filter, mem_pieceIncidences, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨on, eq⟩
      subst j
      exact ⟨i, on, rfl⟩
    · rintro ⟨k, on, same⟩
      change (k, v) = (i, j) at same
      cases same
      exact ⟨on, rfl⟩
  have kept : (∑ i, (restrictListPaths paths (univ.erase v) univ i).length) =
      (cells.filter fun a => a.2 ≠ v).card := by
    rw [incidence_mass_restrict_rectangle paths simple]
    simp [cells]
  have both := card_filter_add_card_filter_not (s := cells) (fun a => a.2 = v)
  rw [removed, card_map, ← kept, show cells.card = _ from pieceIncidences_card simple univ] at both
  omega

end OnlineReachabilityPreservers
