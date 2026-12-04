import OnlineReachabilityPreservers.FullMarkedExactQuarterOutput

/-! At the original averages, ordinary degree copying leaves only marked
row components to test or repair for full-bridge exclusion. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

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
  let pieces := markedComponentPackedRows copied k L
  obtain ⟨dPos, dBudget, _⟩ := four_average_width hn dense
  have copiedMass : (∑ i, (copied i).length) = ∑ i, (paths i).length :=
    sum_congr rfl (fun i _ => splitListVertices_length paths D i)
  have copiedSimple (i : Fin p) : (copied i).Nodup := splitListVertices_simple paths D i (simple i)
  have copiedAllowed : localOrderAdmissible false k copied :=
    allowed.split_list_vertices_any (·.fst) (fun {i _ _} step => splitListVertices_step (simple i) step)
  have copiedRoom : markedRowRoomAt copied k L :=
    projectedMarkedRowRoom (fun x => x.fst) simple (splitListVertices_project paths D) room
  have pieceSimple (i) : (pieces i).Nodup :=
    (markedComponentPackedRows_sublist copied k L i).nodup (copiedSimple i.fst)
  have pieceFree := markedComponentPackedRows_admissible (L := L) copiedSimple copiedAllowed
  have pieceLength : ∀ i, (pieces i).length ≤ L :=
    markedComponentPackedRows_length_of_local_room copiedSimple (Nat.div_le_self L 4) copiedRoom
  have pieceDegree v : (occurrences (fun i => (pieces i).toFinset) v).card ≤ D := by
    apply (markedComponentPackedRows_degree copied k L v).trans
    have eq : (fun i => (copied i).toFinset) = splitVertices (fun i => (paths i).toFinset) D :=
      funext (splitListVertices_toFinset paths D)
    rw [eq]
    exact splitVertices_degree _ dPos v
  have pieceMass : (∑ i, (pieces i).length) = ∑ i, (paths i).length :=
    (markedComponentPackedRows_mass copied copiedSimple k L).trans copiedMass
  have vCount : Fintype.card (ListVertexBlockIndex paths D) ≤ n + (∑ i, (paths i).length)/D := by
    simpa only [Fintype.card_fin] using
      (regularization_list_counts paths simple (D := D) (L := 1) dPos (by decide)).1
  have vBudget : 3*Fintype.card (ListVertexBlockIndex paths D) ≤ 4*n := by
    have divBound := Nat.div_le_div_right (c := D) upper
    change 3*(M/D) ≤ n at dBudget
    omega
  have iBudget := markedComponentPackedRows_budget_of_local_room copiedSimple hp
    (copiedMass.trans_le upper) copiedRoom
  exact regularization_list_frozen_after_caps_with_room_of_mass pieces pieceSimple pieceFree
    hn hp dense long vBudget iBudget pieceLength pieceDegree (pieceMass.trans_le upper)
    (pieceMass ▸ retained)

/-- In full mode only overlong rows contribute to the component
overflow charge. Vertex copying is unconstrained by these marks. -/
noncomputable def markedRowComponentOverlongOverflow {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k L : ℕ) : ℕ :=
  ∑ i, packingComponentOverflow (markedRowGroupGraph paths k i)
    (markedComponentLocalLimit (paths i).toFinset.card L)

/-- The row charge is bounded by the previous charge on both axes. -/
theorem markedRowComponentOverlongOverflow_le_joint {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k D L : ℕ) :
    markedRowComponentOverlongOverflow paths k L ≤
      markedCycleComponentOverlongOverflow paths k D L := by
  unfold markedRowComponentOverlongOverflow markedCycleComponentOverlongOverflow
    markedCycleComponentOverflowAt
  exact Nat.le_add_left _ _

/-- Fit the marked row components with one occupied erasure mask, at
cost at most the overflow in the rows that need splitting. -/
theorem exists_erase_marked_row_component_overlong_overflow {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k L : ℕ) :
    ∃ deleted : Finset (Fin p × Fin n),
      deleted ⊆ pieceIncidences paths univ ∧
      deleted.card ≤ markedRowComponentOverlongOverflow paths k L ∧
      markedRowRoomAt (erasePieceIncidences paths deleted) k L := by
  let full (v : Fin n) := (occurrences (fun i => (paths i).toFinset) v).card
  let localRoom (i : Fin p) := markedComponentLocalLimit (paths i).toFinset.card L
  obtain ⟨deleted, occupied, cost, _, rowFit⟩ :=
    exists_erase_marked_cycle_component_overflow_at paths k full localRoom
  have zero (v : Fin n) : packingComponentOverflow (markedDegreeGroupGraph paths k v) (full v) = 0 :=
    packingComponentOverflow_eq_zero_of_card_le _ (by simp [full])
  have charged : deleted.card ≤ markedRowComponentOverlongOverflow paths k L := by
    simpa only [markedCycleComponentOverflowAt, zero, sum_const_zero, zero_add,
      markedRowComponentOverlongOverflow, localRoom] using cost
  refine ⟨deleted, occupied, charged, ?_⟩
  intro i
  by_cases fits : (paths i).toFinset.card ≤ L
  · left
    exact (card_le_card fun v hv => List.mem_toFinset.mpr
      ((erasePieceIncidences_sublist paths deleted i).subset (List.mem_toFinset.mp hv))).trans fits
  · right
    intro c
    simpa only [localRoom, markedComponentLocalLimit, ite_eq_right fits] using rowFit i c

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
