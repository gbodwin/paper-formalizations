import OnlineReachabilityPreservers.FullMarkedExactQuarterOutput

/-! At the original averages, ordinary degree copying leaves only marked
row components to test or repair for full-bridge exclusion. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Pack marked row components and peel at the given original averages
after the vertex degree cap and alphabet allowance have been obtained. -/
theorem regularization_list_frozen_full_of_degree_capped_row_room {n p k M retention : ℕ}
    {V : Type*} [Fintype V] [LinearOrder V]
    (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (vBudget : 3*Fintype.card V ≤ 4*n)
    (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ 4*M/n)
    (upper : (∑ i, (paths i).length) ≤ M)
    (retained : 8*(retention+2)*M ≤ 9*retention*(∑ i, (paths i).length))
    (room : markedRowRoomAt paths k (4*M/p)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        frozenListCaps n p M clean := by
  let L := 4*M/p
  let pieces := markedComponentPackedRows paths k L
  have pieceSimple (i : MarkedComponentRow paths k L) : (pieces i).Nodup :=
    (markedComponentPackedRows_sublist paths k L i).nodup (simple i.fst)
  have pieceFree := markedComponentPackedRows_admissible (L := L) simple allowed
  have pieceLength : ∀ i, (pieces i).length ≤ L := markedComponentPackedRows_length_of_local_room simple (Nat.div_le_self L 4) room
  have pieceDegree v : (occurrences (fun i => (pieces i).toFinset) v).card ≤ 4*M/n := (markedComponentPackedRows_degree paths k L v).trans (degree v)
  have pieceMass : (∑ i, (pieces i).length) = ∑ i, (paths i).length :=
    markedComponentPackedRows_mass paths simple k L
  have iBudget := markedComponentPackedRows_budget_of_local_room simple hp upper room
  exact regularization_list_frozen_after_caps_with_room_of_mass (M := M) pieces pieceSimple pieceFree
    hn hp dense long vBudget iBudget pieceLength pieceDegree (pieceMass.trans_le upper) (pieceMass ▸ retained)

/-- For full bridges, the frozen cap construction can copy degrees
ordinarily and test marked components only at the supplied rows. -/
theorem regularization_list_frozen_full_of_retained_marked_rows_of_mass
    {n p k M retention : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (retained : 8*(retention+2)*M ≤ 9*retention*(∑ i, (paths i).length))
    (room : markedRowRoomAt paths k (4*M/p)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let copied := splitListVertices paths D
  obtain ⟨dPos, dBudget, _⟩ := four_average_width hn dense
  have copiedMass : (∑ i, (copied i).length) = ∑ i, (paths i).length :=
    sum_congr rfl (fun i _ => splitListVertices_length paths D i)
  have copiedSimple (i : Fin p) : (copied i).Nodup := splitListVertices_simple paths D i (simple i)
  have copiedAllowed : localOrderAdmissible false k copied :=
    allowed.split_list_vertices_any (·.fst) (fun {i _ _} step => splitListVertices_step (simple i) step)
  have copiedRoom : markedRowRoomAt copied k L :=
    projectedMarkedRowRoom (fun x => x.fst) simple (splitListVertices_project paths D) room
  have copiedDegree v : (occurrences (fun i => (copied i).toFinset) v).card ≤ D := by
    change (occurrences (fun i => (splitListVertices paths D i).toFinset) v).card ≤ D
    simp only [splitListVertices_toFinset]
    exact splitVertices_degree _ dPos v
  have vCount : Fintype.card (ListVertexBlockIndex paths D) ≤ n + (∑ i, (paths i).length)/D := by
    simpa only [Fintype.card_fin] using
      (regularization_list_counts paths simple (D := D) (L := 1) dPos (by decide)).1
  have vBudget : 3*Fintype.card (ListVertexBlockIndex paths D) ≤ 4*n := by
    have divBound := Nat.div_le_div_right (c := D) upper
    change 3*(M/D) ≤ n at dBudget
    omega
  exact regularization_list_frozen_full_of_degree_capped_row_room copied copiedSimple copiedAllowed
    hn hp dense long vBudget copiedDegree (copiedMass.trans_le upper) (copiedMass ▸ retained) copiedRoom

/-- In full mode only overlong rows contribute to the component
overflow charge. Vertex copying is unconstrained by these marks. -/
noncomputable def markedRowComponentOverflow {p : ℕ} {V : Type*} [DecidableEq V]
    (paths : Fin p → List V) (k L : ℕ) : ℕ :=
  ∑ i, packingComponentOverflow (markedRowGroupGraph paths k i)
    (markedComponentLocalLimit (paths i).toFinset.card L)

/-- The overlong row charge for paths on an ordinal alphabet. -/
noncomputable def markedRowComponentOverlongOverflow {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k L : ℕ) : ℕ :=
  markedRowComponentOverflow paths k L

/-- The row charge is bounded by the previous charge on both axes. -/
theorem markedRowComponentOverlongOverflow_le_joint {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k D L : ℕ) :
    markedRowComponentOverlongOverflow paths k L ≤
      markedCycleComponentOverlongOverflow paths k D L := by
  unfold markedRowComponentOverlongOverflow markedRowComponentOverflow markedCycleComponentOverlongOverflow
    markedCycleComponentOverflowAt
  exact Nat.le_add_left _ _

/-- Fit the marked row components with one occupied erasure mask, at
cost at most the overflow in the rows that need splitting. -/
theorem exists_erase_marked_row_component_overflow {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (paths : Fin p → List V) (k L : ℕ) :
    ∃ erased : Finset (Fin p × V),
      erased ⊆ pieceIncidences paths univ ∧
      erased.card ≤ markedRowComponentOverflow paths k L ∧
      markedRowRoomAt (erasePieceIncidences paths erased) k L := by
  classical
  let localRoom (i : Fin p) := markedComponentLocalLimit (paths i).toFinset.card L
  choose drop charge fit using fun i : Fin p =>
    exists_packingComponent_overflow_mask (markedRowGroupGraph paths k i) (localRoom i)
  let erased : Finset (Fin p × V) := univ.biUnion fun i =>
    (drop i).image (fun v => (i,v.val))
  let kept := erasePieceIncidences paths erased
  have occupied : erased ⊆ pieceIncidences paths univ := by
    intro pair on
    obtain ⟨i, _, present⟩ := mem_biUnion.mp on
    obtain ⟨v, _, rfl⟩ := mem_image.mp present
    exact mem_pieceIncidences.mpr ⟨mem_univ _, List.mem_toFinset.mp v.property⟩
  have cost : erased.card ≤ markedRowComponentOverflow paths k L :=
    card_biUnion_le.trans ((sum_le_sum fun _ _ => card_image_le).trans
      (sum_le_sum fun i _ => charge i))
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths erased i
  refine ⟨erased, occupied, cost, ?_⟩
  intro i
  by_cases fits : (paths i).toFinset.card ≤ L
  · left
    exact (card_le_card fun v hv => List.mem_toFinset.mpr
      ((sub i).subset (List.mem_toFinset.mp hv))).trans fits
  · right
    intro c
    let f := markedRowGroupGraph_sublist_hom sub k i
    have inj : Function.Injective f := fun _ _ eq =>
      Subtype.ext (congrArg (fun x : (paths i).toFinset => x.val) eq)
    have avoid (v) : f v ∉ drop i := by
      intro cut
      have present : v.val ∈ kept i := List.mem_toFinset.mp v.property
      exact (mem_erasePieceIncidences.mp present).2 <| mem_biUnion.mpr
        ⟨i, mem_univ _, mem_image.mpr ⟨f v, cut, rfl⟩⟩
    have keptFit := (packingComponentVertices_card_le_of_injective_hom_avoiding
      f inj (drop i) avoid c).trans (fit i (c.map f))
    simpa only [localRoom, markedComponentLocalLimit, ite_eq_right fits] using keptFit

/-- Fit the marked components of an ordinal path family by erasing at
most its original overlong row charge. -/
theorem exists_erase_marked_row_component_overlong_overflow {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k L : ℕ) :
    ∃ deleted : Finset (Fin p × Fin n),
      deleted ⊆ pieceIncidences paths univ ∧
      deleted.card ≤ markedRowComponentOverlongOverflow paths k L ∧
      markedRowRoomAt (erasePieceIncidences paths deleted) k L :=
  exists_erase_marked_row_component_overflow paths k L

/-- A sufficient row-erasure charge for full-mode frozen caps, with no
marked-vertex hypothesis. -/
theorem regularization_list_frozen_full_of_overlong_row_component_charge
    {n p k retention : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (charge : let M := ∑ i, (paths i).length
      8*(retention+2)*M + 9*retention*markedRowComponentOverlongOverflow paths k (4*M/p) ≤
        9*retention*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  obtain ⟨deleted, occupied, loss, rowRoom⟩ :=
    exists_erase_marked_row_component_overlong_overflow paths k L
  let kept := erasePieceIncidences paths deleted
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree := localOrderAdmissible_of_sublist simple sub allowed
  have mass : (∑ i, (kept i).length) + (pieceIncidences paths univ ∩ deleted).card = M :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  rw [inter_eq_right.mpr occupied] at mass
  change 8*(retention+2)*M +
    9*retention*markedRowComponentOverlongOverflow paths k L ≤ 9*retention*M at charge
  have scaledMass := congrArg (9*retention * ·) mass
  rw [Nat.mul_add] at scaledMass
  have scaledLoss := Nat.mul_le_mul_left (9*retention) loss
  exact regularization_list_frozen_full_of_retained_marked_rows_of_mass (M := M) kept keptSimple keptFree
    hn hp dense long (by omega) (by omega) rowRoom

/-- A row-only charge of at most one eighteenth of the original mass
suffices to retain at least one thirty-second at the original averages. -/
theorem regularization_list_frozen_full_of_small_row_component_charge {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedRowComponentOverlongOverflow paths k (4*M/p) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_of_overlong_row_component_charge
    paths simple allowed hn hp dense long ?_
  dsimp only at small ⊢
  omega

/-- The same full-mode charge bound with distinct nonempty paths,
at every cutoff of at least two. -/
theorem regularization_literal_frozen_full_of_small_row_component_charge {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedRowComponentOverlongOverflow paths k (4*M/p) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible false k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, free, retained, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 32)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense (by decide)
      (fun long => regularization_list_frozen_full_of_small_row_component_charge
        paths (fun i => (valid i).2) allowed hn hp dense long small)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩, free, retained, upper, caps⟩

end OnlineReachabilityPreservers
