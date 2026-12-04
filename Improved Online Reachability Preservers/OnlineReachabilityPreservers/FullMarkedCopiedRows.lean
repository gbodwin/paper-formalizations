import OnlineReachabilityPreservers.FullMarkedFrozen

/-! Charge marked row components after ordinary vertex copying has
already broken some incidence cycles. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- The row charge is monotone under any projection recovering each
simple original row, even when one component breaks into several. -/
theorem projectedMarkedRowComponentOverlongOverflow_le {p : ℕ} {V W : Type*}
    [DecidableEq V] [DecidableEq W] {paths : Fin p → List V} {copied : Fin p → List W}
    (project : W → V) (simple : ∀ i, (paths i).Nodup)
    (shape : ∀ i, (copied i).map project = paths i) (k L : ℕ) :
    markedRowComponentOverflow copied k L ≤ markedRowComponentOverflow paths k L := by
  apply sum_le_sum
  intro i _
  have copiedSimple := List.Nodup.of_map project ((shape i).symm ▸ simple i)
  have lengths : (copied i).length = (paths i).length := by
    simpa only [List.length_map] using congrArg List.length (shape i)
  have counts : (copied i).toFinset.card = (paths i).toFinset.card := by
    rw [List.toFinset_card_of_nodup copiedSimple, List.toFinset_card_of_nodup (simple i), lengths]
  obtain ⟨f, inj⟩ := exists_projectedMarkedRowGraph_injective_hom project simple shape k i
  rw [counts]
  exact packingComponentOverflow_le_of_injective_hom f inj _

/-- Apply the erasure after degree copying, so the charge uses only
marked components that still exist in the copied rows. -/
theorem regularization_list_frozen_full_of_copied_row_charge
    {n p k retention : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (charge : let M := ∑ i, (paths i).length
      let copied := splitListVertices paths (4*M/n)
      8*(retention+2)*M + 9*retention*markedRowComponentOverflow copied k (4*M/p) ≤ 9*retention*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let copied := splitListVertices paths D
  obtain ⟨dPos, dBudget, _⟩ := four_average_width hn dense
  have copiedMass : (∑ i, (copied i).length) = M :=
    sum_congr rfl (fun i _ => splitListVertices_length paths D i)
  have copiedSimple (i : Fin p) : (copied i).Nodup := splitListVertices_simple paths D i (simple i)
  have copiedAllowed : localOrderAdmissible false k copied :=
    allowed.split_list_vertices_any (·.fst) (fun {i _ _} step => splitListVertices_step (simple i) step)
  obtain ⟨deleted, occupied, loss, rowRoom⟩ := exists_erase_marked_row_component_overflow copied k L
  let kept := erasePieceIncidences copied deleted
  have sub (i : Fin p) : (kept i).Sublist (copied i) := erasePieceIncidences_sublist copied deleted i
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (copiedSimple i)
  have keptFree := localOrderAdmissible_of_sublist copiedSimple sub copiedAllowed
  have mass : (∑ i, (kept i).length) + (pieceIncidences copied univ ∩ deleted).card = M :=
    (erasePieceIncidences_mass_add_loss copiedSimple univ deleted).trans copiedMass
  rw [inter_eq_right.mpr occupied] at mass
  have keptDegree v : (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    have mono : occurrences (fun i => (kept i).toFinset) v ⊆ occurrences (fun i => (copied i).toFinset) v := by
      intro i on
      apply mem_occurrences.mpr
      have present := (mem_occurrences (marks := fun j : Fin p => (kept j).toFinset)).mp on
      exact List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp present))
    apply (card_le_card mono).trans
    change (occurrences (fun i => (splitListVertices paths D i).toFinset) v).card ≤ D
    simp only [splitListVertices_toFinset]
    exact splitVertices_degree _ dPos v
  have vCount : Fintype.card (ListVertexBlockIndex paths D) ≤ n + M/D := by
    simpa only [Fintype.card_fin] using
      (regularization_list_counts paths simple (D := D) (L := 1) dPos (by decide)).1
  have vBudget : 3*Fintype.card (ListVertexBlockIndex paths D) ≤ 4*n := by
    change 3*(M/D) ≤ n at dBudget
    omega
  change 8*(retention+2)*M + 9*retention*markedRowComponentOverflow copied k L ≤ 9*retention*M at charge
  have scaledMass := congrArg (9*retention * ·) mass
  rw [Nat.mul_add] at scaledMass
  have scaledLoss := Nat.mul_le_mul_left (9*retention) loss
  have keptUpper : (∑ i, (kept i).length) ≤ M := by omega
  have keptLower : 8*(retention+2)*M ≤ 9*retention*(∑ i, (kept i).length) := by omega
  exact regularization_list_frozen_full_of_degree_capped_row_room kept keptSimple keptFree
    hn hp dense long vBudget keptDegree keptUpper keptLower rowRoom

/-- The copied-row charge is enough if it is at most one eighteenth of
the original mass. The original width and budget parameters are retained. -/
theorem regularization_list_frozen_full_of_small_copied_row_charge {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedRowComponentOverflow (splitListVertices paths (4*M/n)) k (4*M/p) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_of_copied_row_charge paths simple allowed hn hp dense long ?_
  dsimp only at small ⊢
  omega

/-- The copied-row charge works for distinct nonempty inputs and
outputs at every cutoff of at least two. -/
theorem regularization_literal_frozen_full_of_small_copied_row_charge {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedRowComponentOverflow (splitListVertices paths (4*M/n)) k (4*M/p) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible false k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, free, retained, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 32)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense (by decide)
      (fun long => regularization_list_frozen_full_of_small_copied_row_charge
        paths (fun i => (valid i).2) allowed hn hp dense long small)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩,free,retained,upper,caps⟩

end OnlineReachabilityPreservers
