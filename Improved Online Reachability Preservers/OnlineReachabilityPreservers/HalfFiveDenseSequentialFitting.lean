import OnlineReachabilityPreservers.HalfFiveSequentialFitting

/-! Fit both budgets at a lower repair threshold when the original degree average is large. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem mass_after_quadratic_trim {M K R loss input capacity : ℝ}
    (positive : 0 < M) (large : 2 ≤ capacity) (lower : input * M ≤ K) (upper : K ≤ M)
    (split : R + loss = K) (paid : capacity * M * loss ≤ K ^ 2) :
    (input - input ^ 2 / capacity) * M ≤ R := by
  have room : 0 ≤ capacity * M - K - input * M := by
    have cap : 2 * M ≤ capacity * M := mul_le_mul_of_nonneg_right large positive.le
    linarith
  have cpos : 0 < capacity := by linarith
  have comparison := mul_nonneg (sub_nonneg.mpr lower) room
  have identity : capacity * M * K = capacity * M * R + capacity * M * loss := by
    rw [← split]
    ring
  have factor : capacity * M * ((input - input ^ 2 / capacity) * M) =
      (capacity * input - input ^ 2) * M ^ 2 := by
    field_simp
  apply le_of_mul_le_mul_left _ (mul_pos cpos positive)
  rw [factor]
  nlinarith only [comparison, identity, paid]

private theorem dense_path_fit_margin {M K R a : ℕ} (positive : 0 < M)
    (lower : 5 * M ≤ 9 * K) (upper : K ≤ M) (split : R + a = K)
    (path : 8 * M * a ≤ K ^ 2) :
    335 * M ≤ 648 * R := by
  have pos : 0 < (M : ℝ) := Nat.cast_pos.mpr positive
  have lo : (5 / 9 : ℝ) * M ≤ (K : ℝ) := by
    have h : (5 : ℝ) * M ≤ 9 * (K : ℝ) := by exact_mod_cast lower
    linarith
  have hi : (K : ℝ) ≤ M := by exact_mod_cast upper
  have sum : (R : ℝ) + a = K := by exact_mod_cast split
  have loss : (8 : ℝ) * M * a ≤ (K : ℝ) ^ 2 := by exact_mod_cast path
  have kept := mass_after_quadratic_trim pos (by norm_num : (2 : ℝ) ≤ 8) lo hi sum loss
  norm_num at kept
  exact_mod_cast (show (335 : ℝ) * M ≤ 648 * (R : ℝ) by linarith)

private theorem dense_degree_fit_margin {M K R a : ℕ} (positive : 0 < M)
    (lower : 335 * M ≤ 648 * K) (upper : K ≤ M) (split : R + a = K)
    (vertex : 239 * M * a ≤ 15 * K ^ 2) :
    5002 * M ≤ 10000 * R := by
  have pos : 0 < (M : ℝ) := Nat.cast_pos.mpr positive
  have lo : (335 / 648 : ℝ) * M ≤ (K : ℝ) := by
    have h : (335 : ℝ) * M ≤ 648 * (K : ℝ) := by exact_mod_cast lower
    linarith
  have hi : (K : ℝ) ≤ M := by exact_mod_cast upper
  have sum : (R : ℝ) + a = K := by exact_mod_cast split
  have loss : (239 / 15 : ℝ) * M * a ≤ (K : ℝ) ^ 2 := by
    have h : (239 : ℝ) * M * a ≤ 15 * (K : ℝ) ^ 2 := by exact_mod_cast vertex
    linarith
  have kept := mass_after_quadratic_trim pos (by norm_num : (2 : ℝ) ≤ 239 / 15) lo hi sum loss
  norm_num at kept
  exact_mod_cast (show (5002 : ℝ) * M ≤ 10000 * (R : ℝ) by linarith)

/-- With at least 120 incidences per original vertex, a partner repair
retaining five ninths suffices for the two successive trims. -/
theorem regularization_list_frozen_half_five_of_dense_sequential_packed_fitting {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 120 * n ≤ M) (long : p ≤ M)
    (lower : 5 * M ≤ 9 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 5000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨q, fits, fitted, _, fittedSimple, fittedFree, fittedUnique, width, mass, trimmed⟩ :=
    exists_aligned_path_pieces_with_fitted_budget rows simple free unique hp long upper
  have pos : 0 < M := by omega
  have nRoom : 8 * n ≤ M := by omega
  have fittedUpper : (∑ i, (fitted i).length) ≤ M := by omega
  have fittedLower := dense_path_fit_margin pos lower upper mass trimmed
  have capacity := packed_degree_trim_capacity hn nRoom
  have denominator : 239 * M ≤ 15 * (4 * ((4 * M / n - 1) * n)) := by omega
  refine regularization_list_frozen_half_five_of_packed_vertices_and_degree_margin fitted
    fittedSimple fittedFree fittedUnique hn hp nRoom long width (by simpa using fits) fittedUpper ?_
  intro R loss split paid
  exact dense_degree_fit_margin pos fittedLower fittedUpper split
    ((Nat.mul_le_mul_right loss denominator).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 15 paid))

/-- A five-ninths partner repair suffices under the original vertex-density
hypothesis. The split and both trims use the original budgets and averages. -/
theorem regularization_list_frozen_half_five_of_dense_sequential_partner_mass {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : 120 * n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 5 * (∑ i, (rows i).length) ≤ 9 * (∑ i, (kept i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 5000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨kept, sub, unique, mass⟩ := repair
  exact regularization_list_frozen_half_five_of_dense_sequential_packed_fitting kept
    (fun i => (sub i).nodup (simple i)) (localOrderAdmissible_of_sublist (half := true) simple sub free)
    unique hn hp dense long mass (sum_le_sum fun i _ => (sub i).length_le)

/-- Opposite overlaps of size at most four and at least seven can use
different repairs in different closed blocks. -/
theorem exists_five_ninths_partner_repair_of_short_or_long_blocks {V C : Type*}
    [Fintype V] [LinearOrder V] [Fintype C] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 3)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 4) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      5 * (∑ i, (rows i).length) ≤ 9 * (∑ i, (kept i).length) := by
  let piece := oppositeBlockRows rows block
  let bound c := (5 * (∑ i, (piece c i).length) + 8) / 9
  have localRepair (c : C) : ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (piece c i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ bound c ≤ ∑ i, (kept i).length := by
    have pieceSimple (i : Fin p) : (piece c i).Nodup := List.filter_sublist.nodup (simple i)
    have pieceFree : HalfBridgeFree (Before (piece c)) 3 :=
      localOrderAdmissible_of_sublist (half := true) simple (fun _ => List.filter_sublist) free
    rcases width c with short | large
    · obtain ⟨kept, sub, unique, mass⟩ :=
        exists_partner_repair_of_bounded_opposite_pairs (piece c) pieceSimple pieceFree 3 short
      exact ⟨kept, sub, unique, by dsimp [bound]; omega⟩
    · have branch := multipleLaterPartnerCount_mul_le_mass_of_long_common (t := 6)
        (piece c) pieceFree (by decide) large
      obtain ⟨kept, sub, unique, mass⟩ :=
        exists_local_opposite_partner_sublists_of_branching_count (piece c) pieceSimple
      exact ⟨kept, sub, unique, by dsimp [bound]; omega⟩
  obtain ⟨kept, sub, unique, retained⟩ :=
    exists_opposite_partner_repair_of_blockwise_bounds rows simple block closed bound localRepair
  refine ⟨kept, sub, unique, ?_⟩
  have paid : 5 * (∑ i, (rows i).length) ≤ 9 * (∑ c, bound c) := by
    rw [← sum_oppositeBlockRows_mass rows simple block, mul_sum, mul_sum]
    exact sum_le_sum fun c _ => by dsimp [bound, piece]; omega
  exact paid.trans (Nat.mul_le_mul_left _ retained)

/-- The wider short-or-long block criterion at high vertex density. -/
theorem regularization_list_frozen_half_five_of_dense_short_or_long_blocks {n p : ℕ} {C : Type*}
    [Fintype C] (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : 120 * n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 4) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 5000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_dense_sequential_partner_mass rows simple free hn hp dense long
  have freeThree : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  exact exists_five_ninths_partner_repair_of_short_or_long_blocks rows simple freeThree block closed width

/-- The dense short-or-long block criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_dense_short_or_long_blocks {n p : ℕ} {C : Type*}
    [Fintype C] (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : 120 * n ≤ ∑ i, (rows i).length)
    (block : Fin p → Fin n → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (width : ∀ c,
      let piece := oppositeBlockRows rows block c
      (∀ a ∈ orderedOppositePairs piece, ((piece a.1).toFinset ∩ (piece a.2).toFinset).card ≤ 4) ∨
      (∀ a ∈ orderedOppositePairs piece, 7 ≤ ((piece a.1).toFinset ∩ (piece a.2).toFinset).card)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 5000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 5000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp (by omega) (by decide)
      (fun long => regularization_list_frozen_half_five_of_dense_short_or_long_blocks
        rows (fun i => (valid i).2) free hn hp dense long block closed width)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
