import OnlineReachabilityPreservers.HalfFiveSequentialFitting

/-! When retained support uses sufficiently few original rows, all aligned pieces fit. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Aligned pieces preserve degree and mass. Completed pieces pay for their
own slots, and each original row contributes at most one short remainder. -/
theorem exists_aligned_path_pieces_with_row_count_bound {n p r M : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (long : p ≤ M) :
    ∃ sizes : Fin r → ℕ, ∃ pieces : (Σₗ i : Fin r, Fin (sizes i)) → List (Fin n),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      UniqueOppositePartnersAtVertices pieces ∧ (∀ i, (pieces i).length ≤ 4 * M / p) ∧
      (∑ i, (pieces i).length) = (∑ i, (rows i).length) ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      (2 * M) * Fintype.card (Σₗ i : Fin r, Fin (sizes i)) ≤ (2 * M) * r + p * (∑ i, (rows i).length) := by
  classical
  let L := 4 * M / p
  let threshold := L / 2 + 1
  have Lpos : 0 < L := (four_average_width hp long).1
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, degrees, remainder⟩ :=
    split_of_local_opposite_partners_with_profile_and_degrees rows simple free unique Lpos
  let J := Σₗ i : Fin r, Fin (sizes i)
  let full : Finset J := univ.filter fun i => L / 2 < (pieces i).length
  have rest : (univ \ full).card ≤ r := by
    have same : univ \ full = univ.filter (fun i => (pieces i).length ≤ L / 2) := by
      ext i
      simp [full]
    rwa [same]
  have filled : threshold * full.card ≤ ∑ i : J, (pieces i).length := calc
    _ = ∑ _ ∈ full, threshold := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ full, (pieces i).length :=
      sum_le_sum fun i on => Nat.succ_le_of_lt (mem_filter.mp on).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ full)
  have capacity : 2 * M ≤ threshold * p := half_average_width_capacity hp
  have payment : 2 * M * full.card ≤ p * (∑ i, (rows i).length) := calc
    _ ≤ (threshold * p) * full.card := Nat.mul_le_mul_right _ capacity
    _ = p * (threshold * full.card) := by ring
    _ ≤ _ := by rw [← mass]; exact Nat.mul_le_mul_left p filled
  have count : (2 * M) * Fintype.card J ≤ (2 * M) * r + p * (∑ i, (rows i).length) := by
    rw [← card_univ, ← card_sdiff_add_card_eq_card (subset_univ full), Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ rest) payment
  exact ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, degrees, count⟩

/-- If the number and mass of the repaired rows leave enough room in the
original path budget, keep every aligned piece and use only the degree trim. -/
theorem regularization_list_frozen_half_five_of_packed_fitting_with_row_slack {n p r M : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ M) (long : p ≤ M)
    (lower : 14 * M ≤ 27 * (∑ i, (rows i).length)) (upper : (∑ i, (rows i).length) ≤ M)
    (room : p * (∑ i, (rows i).length) + (2 * M) * r ≤ (2 * M) * p) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, _, count⟩ :=
    exists_aligned_path_pieces_with_row_count_bound rows simple free unique hp long
  let J := Σₗ i : Fin r, Fin (sizes i)
  have piecesFit : Fintype.card J ≤ p :=
    Nat.le_of_mul_le_mul_left (count.trans (by simpa only [Nat.add_comm] using room)) (by omega)
  exact regularization_list_frozen_half_five_of_packed_vertices_and_fitted_rows pieces
    pieceSimple pieceFree pieceUnique hn hp dense long width piecesFit (by rwa [mass]) (by rwa [mass])

/-- Shrink a partner-unique system to an exact mass by erasing occupied cells. -/
theorem exists_partner_unique_sublist_of_exact_mass {n p S : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (unique : UniqueOppositePartnersAtVertices rows) (room : S ≤ ∑ i, (rows i).length) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ ∑ i, (kept i).length = S := by
  let occupied := pieceIncidences rows univ
  have mass : occupied.card = ∑ i, (rows i).length := pieceIncidences_card simple univ
  obtain ⟨cells, within, count⟩ := exists_subset_card_eq (show S ≤ occupied.card by omega)
  let kept := erasePieceIncidences rows (occupied \ cells)
  have sub := erasePieceIncidences_sublist rows (occupied \ cells)
  have exactCells : pieceIncidences kept univ = cells := by
    ext z
    rcases z with ⟨i, x⟩
    simp only [mem_pieceIncidences, mem_univ, true_and, kept, mem_erasePieceIncidences, mem_sdiff]
    constructor
    · rintro ⟨orig, valid⟩
      by_contra off
      exact valid ⟨mem_pieceIncidences.mpr ⟨mem_univ _, orig⟩, off⟩
    · intro on
      exact ⟨(mem_pieceIncidences.mp (within on)).2, fun no => no.2 on⟩
  have lift {i x y} (step : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (sub i) step
  refine ⟨kept, sub, ?_, ?_⟩
  · have liftOpposite {i j x} (h : OppositeAtVertex kept x i j) : OppositeAtVertex rows x i j := by
      obtain ⟨y, pair⟩ := h
      exact ⟨y, pair.imp (fun h => ⟨lift h.1, lift h.2⟩) (fun h => ⟨lift h.1, lift h.2⟩)⟩
    intro x i j k first second
    exact unique (liftOpposite first) (liftOpposite second)
  · rw [← pieceIncidences_card (fun i => (sub i).nodup (simple i)) univ, exactCells, count]

private theorem actual_row_fee {n p r q M K : ℕ} (hp : 0 < p) (mPos : 0 < M)
    (few : 3 * r ≤ 2 * p)
    (count : (2*M)*q ≤ (2*M)*r + p*K) :
    24 * (((M-1)/(4*n))*n + ((M-1)/(4*p))*q) ≤ 10*M + 3*K := by
  let l := (M-1)/(4*p)
  have degree : 4 * (((M-1)/(4*n))*n) ≤ M := calc
    _ = ((M-1)/(4*n))*(4*n) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have path : 4*(l*p) ≤ M := calc
    _ = l*(4*p) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have remainder : 24*(l*r) ≤ 4*M := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = (4*(l*p))*(6*r) := by ring
      _ ≤ M*(6*r) := Nat.mul_le_mul_right _ path
      _ ≤ M*(4*p) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have allRows : 8*(l*q) ≤ 8*(l*r)+K := by
    apply Nat.le_of_mul_le_mul_left _ mPos
    calc
      _ = (4*l)*((2*M)*q) := by ring
      _ ≤ (4*l)*((2*M)*r+p*K) := Nat.mul_le_mul_left _ count
      _ = M*(8*(l*r))+(4*(l*p))*K := by ring
      _ ≤ M*(8*(l*r))+M*K := Nat.add_le_add_left (Nat.mul_le_mul_right _ path) _
      _ = _ := by ring
  change 24 * (((M-1)/(4*n))*n + l*q) ≤ 10*M+3*K
  omega

private theorem concentrated_rows_margin {M K R loss fee : ℕ} (positive : 0 < M)
    (lower : 57*M ≤ 115*K) (upper : K ≤ M) (split : R+loss=K)
    (lossBound : 15*M*loss ≤ K^2) (feeBound : 24*fee ≤ 10*M+3*K) :
    M+2000*fee ≤ 2000*R := by
  have mPos : 0 < (M:ℝ) := by exact_mod_cast positive
  let x : ℝ := (K:ℝ)/M
  let y : ℝ := (R:ℝ)/M
  let a : ℝ := (loss:ℝ)/M
  let f : ℝ := (fee:ℝ)/M
  have xmin : (57/115:ℝ) ≤ x := by
    have cast : (57:ℝ)*M ≤ 115*(K:ℝ) := by exact_mod_cast lower
    exact (le_div_iff₀ mPos).2 (by linarith)
  have xmax : x ≤ 1 := (div_le_one mPos).2 (by exact_mod_cast upper)
  have tally : y+a=x := by
    change (R:ℝ)/M+(loss:ℝ)/M=(K:ℝ)/M
    rw [← add_div]
    congr 1
    exact_mod_cast split
  have lost : 15*a ≤ x^2 := by
    have cast : (15:ℝ)*M*(loss:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast lossBound
    have normalized := (div_le_div_iff_of_pos_right (show (0:ℝ)<(M:ℝ)^2 by positivity)).2 cast
    dsimp only [a, x]
    convert normalized using 1 <;> field_simp [mPos.ne']
  have cost : 24*f ≤ 10+3*x := by
    have cast : (24:ℝ)*(fee:ℝ) ≤ 10*M+3*(K:ℝ) := by exact_mod_cast feeBound
    have normalized := (div_le_div_iff_of_pos_right mPos).2 cast
    dsimp only [f, x]
    convert normalized using 1 <;> field_simp [mPos.ne']
  have mono := mul_nonneg (sub_nonneg.mpr xmin)
    (show 0 ≤ (105/8:ℝ)-x-57/115 by linarith)
  have endpoint : (15:ℝ)*(5/12+1/2000) ≤ (105/8)*(57/115)-(57/115)^2 := by norm_num
  have remain : 1+2000*f ≤ 2000*y := by nlinarith only [tally, lost, cost, mono, endpoint]
  dsimp only [f, y] at remain
  have multiplied := (le_div_iff₀ mPos).1
    (show (1:ℝ)+2000*((fee:ℝ)/M) ≤ (2000*(R:ℝ))/M by
      simpa only [mul_div_assoc] using remain)
  have collected : ((1:ℝ)+2000*((fee:ℝ)/M))*M = M+2000*(fee:ℝ) := by
    field_simp [mPos.ne']
  rw [collected] at multiplied
  exact_mod_cast multiplied

/-- Actual path-piece counts reduce the lower peeling charge. -/
theorem regularization_list_frozen_half_five_of_fitted_rows_and_actual_row_charge {n p r M : ℕ}
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : p ≤ M)
    (few : 3*r ≤ 2*p)
    (lower : 57*M ≤ 115*(∑ i, (rows i).length))
    (upper : 3*(∑ i, (rows i).length) ≤ 2*M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, _, count⟩ :=
    exists_aligned_path_pieces_with_row_count_bound rows simple free unique hp long
  let J := Σₗ i : Fin r, Fin (sizes i)
  have mPos : 0 < M := by omega
  have room : (2*M)*r + p*(∑ i, (rows i).length) ≤ (2*M)*p := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    calc
      _ = (2*M)*(3*r)+p*(3*(∑ i, (rows i).length)) := by ring
      _ ≤ (2*M)*(2*p)+p*(2*M) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ few) (Nat.mul_le_mul_left _ upper)
      _ = _ := by ring
  have piecesFit : Fintype.card J ≤ p :=
    Nat.le_of_mul_le_mul_left (count.trans room) (by omega)
  have piecesUpper : (∑ i, (pieces i).length) ≤ M := by rw [mass]; omega
  have fee := actual_row_fee (n := n) hp mPos few count
  have capacity := packed_degree_trim_capacity hn dense
  have denominator : 15*M ≤ 4*((4*M/n-1)*n) := by omega
  refine regularization_list_frozen_half_five_of_packed_vertices_and_actual_row_charge pieces
    pieceSimple pieceFree pieceUnique hn hp dense long width piecesFit piecesUpper ?_
  intro R loss split paid
  rw [mass] at paid split
  exact concentrated_rows_margin mPos lower (by omega) split
    ((Nat.mul_le_mul_right loss denominator).trans paid) fee

/-- If at least nineteen twentieths of the original mass lies in at most two thirds
of the original rows, fit both budgets without a bound on overlap sizes. -/
theorem regularization_list_frozen_half_five_of_concentrated_rows_with_actual_row_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (heavy : Finset (Fin p)) (few : 3 * heavy.card ≤ 2 * p)
    (concentrated : 19 * (∑ i, (rows i).length) ≤ 20 * (∑ i ∈ heavy, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  · let r := heavy.card
    let order : Fin r ≃o heavy := Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)
    let selected (i : Fin r) := rows (order i).val
    have selectedMass : ∑ i, (selected i).length = ∑ i ∈ heavy, (rows i).length := by
      change (∑ i, (rows (order.toEquiv i).val).length) = _
      rw [Equiv.sum_comp order.toEquiv (fun i : heavy => (rows i.val).length)]
      exact sum_attach heavy (fun i => (rows i).length)
    have selectedFree : HalfBridgeFree (Before selected) 5 := by
      intro k limit b earlier
      exact free limit (b.mapPaths (fun i => (order i).val)
        (Subtype.val_injective.comp order.injective) (fun _ _ _ h => h)) (order.strictMono earlier)
    have selectedSimple (i : Fin r) : (selected i).Nodup := simple (order i).val
    have freeThree : HalfBridgeFree (Before selected) 3 := fun _ h => selectedFree (h.trans (by decide))
    obtain ⟨kept, sub, unique, mass⟩ := exists_twelve_twenty_thirds_partner_repair selected selectedSimple freeThree
    have keptSimple (i : Fin r) : (kept i).Nodup := (sub i).nodup (selectedSimple i)
    have keptFree := localOrderAdmissible_of_sublist (half := true) selectedSimple sub selectedFree
    have lower : 57*M ≤ 115*(∑ i, (kept i).length) := by
      rw [selectedMass] at mass
      omega
    let target := (57*M+114)/115
    obtain ⟨fitted, fittingSub, fittingUnique, exactMass⟩ :=
      exists_partner_unique_sublist_of_exact_mass kept keptSimple unique (S := target) (by dsimp [target]; omega)
    have nRoom : 8*n ≤ M := (Nat.mul_le_mul_left 8 (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    exact regularization_list_frozen_half_five_of_fitted_rows_and_actual_row_charge fitted
      (fun i => (fittingSub i).nodup (keptSimple i))
      (localOrderAdmissible_of_sublist (half := true) keptSimple fittingSub keptFree)
      fittingUnique hn hp nRoom long few (by rw [exactMass]; dsimp [target]; omega)
      (by rw [exactMass]; dsimp [target]; omega)

/-- The concentrated-row criterion for distinct nonempty original rows. -/
theorem regularization_literal_frozen_half_five_of_concentrated_rows_with_actual_row_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (heavy : Finset (Fin p)) (few : 3 * heavy.card ≤ 2 * p)
    (concentrated : 19 * (∑ i, (rows i).length) ≤ 20 * (∑ i ∈ heavy, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_concentrated_rows_with_actual_row_charge rows
        (fun i => (valid i).2) free hn hp dense long heavy few concentrated)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- The previous concentrated-row criterion follows from the actual row charge. -/
theorem regularization_list_frozen_half_five_of_concentrated_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (heavy : Finset (Fin p)) (few : 3 * heavy.card ≤ 2 * p)
    (concentrated : 161 * (∑ i, (rows i).length) ≤ 162 * (∑ i ∈ heavy, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_concentrated_rows_with_actual_row_charge
    rows simple free hn hp dense long heavy few (by omega)

/-- The previous concentrated-row criterion for distinct nonempty rows. -/
theorem regularization_literal_frozen_half_five_of_concentrated_rows {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (heavy : Finset (Fin p)) (few : 3 * heavy.card ≤ 2 * p)
    (concentrated : 161 * (∑ i, (rows i).length) ≤ 162 * (∑ i ∈ heavy, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_literal_frozen_half_five_of_concentrated_rows_with_actual_row_charge
    rows distinct valid free hn hp dense heavy few (by omega)

end OnlineReachabilityPreservers
