import OnlineReachabilityPreservers.HalfFivePartnerForestRepair

/-! A branching repair that retains three fifths pays for both
half-width fits and the original-average peeling. -/

namespace OnlineReachabilityPreservers

/-- The two half-width fits cost at most 4K²/(15M) in total. When the
repair retains three fifths, those losses and two M/4 peeling charges
leave at least one 250th of the original mass. -/
private theorem dense_partner_repair_margin {M K a b : ℝ}
    (positive : 0 < M) (lower : 3 * M ≤ 5 * K) (upper : K ≤ M)
    (rowCharge : 15 * M * a ≤ 2 * K ^ 2)
    (vertexCharge : 15 * M * b ≤ 2 * K ^ 2) :
    M / 250 ≤ K - a - b - M / 2 := by
  have product := mul_nonneg (sub_nonneg.mpr lower) (show 0 ≤ 63 * M - 20 * K by linarith)
  have paid : 15 * M * (M / 250) ≤ 15 * M * (K - a - b - M / 2) := by
    nlinarith only [product, rowCharge, vertexCharge]
  exact le_of_mul_le_mul_left paid (by positivity)


private theorem dense_half_width_loss {M q K loss : ℕ} (positive : 0 < q) (dense : 8 * q ≤ M)
    (quadratic : 4 * (((4 * M / q) / 2) * q) * loss ≤ K ^ 2) :
    15 * M * loss ≤ 2 * K ^ 2 := by
  let R := (4 * M / q) / 2
  have floor := originalHalfWidth_capacity (M := M) positive
  change 4 * M < 2 * (R * q) + 2 * q at floor
  have capacity : 15 * M ≤ 8 * (R * q) := by omega
  calc
    _ ≤ (8 * (R * q)) * loss := Nat.mul_le_mul_right _ capacity
    _ = 2 * (4 * (R * q) * loss) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ quadratic

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- Fit rows and vertices at the original widths using a bound on the two
quadratic fitting charges and the standard original-average peeling charge. -/
theorem regularization_list_frozen_half_five_of_dense_piece_mass_of_charge {n p M : ℕ}
    {J : Type*} [Fintype J] [LinearOrder J] {retention : ℕ}
    (retentionPos : 0 < retention) (pieces : J → List (Fin n))
    (free : HalfBridgeFree (Before pieces) 5) (unique : UniqueOppositePartnersAtVertices pieces)
    (simple : ∀ i, (pieces i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (denseVertices : 8 * n ≤ M) (denseRows : 8 * p ≤ M)
    (upper : ∑ i, (pieces i).length ≤ M)
    (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (profile : ∃ full : Finset J, (∀ i ∈ full, (4 * M / p) / 2 ≤ (pieces i).length) ∧
      (univ \ full).card ≤ p)
    (pay : let K : ℝ := ((∑ i, (pieces i).length : ℕ) : ℝ)
      ∀ a b : ℝ, 15 * (M : ℝ) * a ≤ 2 * K ^ 2 → 15 * (M : ℝ) * b ≤ 2 * K ^ 2 →
        (M : ℝ) / retention ≤ K - a - b - M / 2) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let K := ∑ i, (pieces i).length
  let R := (4 * M / p) / 2
  have nLe : n ≤ M := by omega
  have pLe : p ≤ M := by omega
  have floor := originalHalfWidth_capacity (M := M) hp
  change 4 * M < 2 * (R * p) + 2 * p at floor
  have fits : K ≤ R * p := by
    change K ≤ M at upper
    omega
  have Rpos : 0 < R := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, zero_mul] at floor
    omega
  obtain ⟨full, filled, rest⟩ := profile
  obtain ⟨B, budget, rowQuad⟩ := trim_full_weight_blocks_quadratic_of_lower_bound
    (fun i => (pieces i).length) full Rpos filled rest fits
  let omitted := ∑ i ∈ univ \ B, (pieces i).length
  have rowLoss : 15 * M * omitted ≤ 2 * K ^ 2 :=
    dense_half_width_loss hp denseRows rowQuad
  let chosen (i : B) := pieces i.val
  let K' := ∑ i : B, (chosen i).length
  have chosenMass : K' = ∑ i ∈ B, (pieces i).length :=
    sum_attach B (fun i => (pieces i).length)
  have account : omitted + K' = K := by
    rw [chosenMass]
    exact sum_sdiff (subset_univ B)
  have chosenFree : HalfBridgeFree (Before chosen) 5 := by
    intro r cutoff bridge earlier
    exact free cutoff (bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))
      earlier
  have chosenUnique : UniqueOppositePartnersAtVertices chosen := by
    intro x i j k a b
    exact Subtype.ext (unique (x := x) (i := i.val) (j := j.val) (k := k.val) a b)
  have cap : K' ≤ K := by omega
  refine regularization_list_frozen_half_five_of_fitted_local_partners_and_charge chosen
    (fun i => simple i.val) chosenFree chosenUnique hn hp nLe pLe
    ((Fintype.card_coe B).le.trans budget) (fun i => width i.val) retentionPos (cap.trans upper) ?_
  change ∀ loss : ℕ, _ → (M:ℝ) / retention ≤ (K':ℝ) - loss - (M:ℝ) / 2
  intro loss vertexQuad
  have vertexLoss : 15 * M * loss ≤ 2 * K ^ 2 :=
    (dense_half_width_loss hn denseVertices vertexQuad).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _))
  have rowLossReal : 15 * (M:ℝ) * omitted ≤ 2 * (K:ℝ)^2 := by exact_mod_cast rowLoss
  have vertexLossReal : 15 * (M:ℝ) * loss ≤ 2 * (K:ℝ)^2 := by exact_mod_cast vertexLoss
  have accountReal : (omitted:ℝ) + K' = K := by exact_mod_cast account
  have left := pay omitted loss rowLossReal vertexLossReal
  linarith only [left, accountReal]

/-- At the original widths, a dense half-width path profile of mass
at least three fifths pays both quadratic trims and the original
lower-cap peeling costs. -/
theorem regularization_list_frozen_half_five_of_dense_piece_mass {n p M : ℕ}
    {J : Type*} [Fintype J] [LinearOrder J] (pieces : J → List (Fin n))
    (free : HalfBridgeFree (Before pieces) 5) (unique : UniqueOppositePartnersAtVertices pieces)
    (simple : ∀ i, (pieces i).Nodup) (hn : 0 < n) (hp : 0 < p)
    (denseVertices : 8 * n ≤ M) (denseRows : 8 * p ≤ M)
    (lower : 3 * M ≤ 5 * ∑ i, (pieces i).length) (upper : ∑ i, (pieces i).length ≤ M)
    (width : ∀ i, (pieces i).length ≤ 4 * M / p)
    (profile : ∃ full : Finset J, (∀ i ∈ full, (4 * M / p) / 2 ≤ (pieces i).length) ∧
      (univ \ full).card ≤ p) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_dense_piece_mass_of_charge (by decide)
    pieces free unique simple hn hp denseVertices denseRows upper width profile
  dsimp only
  intro a b rowCharge vertexCharge
  exact dense_partner_repair_margin (by exact_mod_cast (show 0 < M by omega))
    (by exact_mod_cast lower) (by exact_mod_cast upper) rowCharge vertexCharge

/-- Split a locally repaired row system by the original width, then
fit both budgets using the supplied bound on the fitting charges. -/
theorem regularization_list_frozen_half_five_of_dense_local_partner_mass_of_charge {n p M retention : ℕ}
    (retentionPos : 0 < retention) (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (denseVertices : 8 * n ≤ M) (denseRows : 8 * p ≤ M)
    (upper : ∑ i, (rows i).length ≤ M)
    (pay : let K : ℝ := ((∑ i, (rows i).length : ℕ) : ℝ)
      ∀ a b : ℝ, 15 * (M : ℝ) * a ≤ 2 * K ^ 2 → 15 * (M : ℝ) * b ≤ 2 * K ^ 2 →
        (M : ℝ) / retention ≤ K - a - b - M / 2) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let L := 4 * M / p
  have lPos : 0 < L := (four_average_width hp (by omega : p ≤ M)).1
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, remainder⟩ :=
    split_of_local_opposite_partners_with_profile rows simple free unique lPos
  let full := (univ : Finset (Σₗ i : Fin p, Fin (sizes i))).filter (fun i => L / 2 < (pieces i).length)
  have rest : (univ \ full).card ≤ p := by
    have same : univ \ full = univ.filter (fun i => (pieces i).length ≤ L / 2) := by
      ext i
      simp [full]
    rwa [same]
  apply regularization_list_frozen_half_five_of_dense_piece_mass_of_charge retentionPos pieces
    pieceFree pieceUnique pieceSimple hn hp denseVertices denseRows (mass ▸ upper) width
    ⟨full, fun i on => (mem_filter.mp on).2.le, rest⟩
  simpa only [mass] using pay

/-- A repair with local opposite partners and sufficient mass can use
the original reference widths even when it has removed many incidences. -/
theorem regularization_list_frozen_half_five_of_dense_local_partner_mass {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (denseVertices : 8 * n ≤ M) (denseRows : 8 * p ≤ M)
    (lower : 3 * M ≤ 5 * ∑ i, (rows i).length) (upper : ∑ i, (rows i).length ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_dense_local_partner_mass_of_charge (by decide)
    rows simple free unique hn hp denseVertices denseRows upper
  dsimp only
  intro a b rowCharge vertexCharge
  exact dense_partner_repair_margin (by exact_mod_cast (show 0 < M by omega))
    (by exact_mod_cast lower) (by exact_mod_cast upper) rowCharge vertexCharge

/-- With at least 119/200 of the original mass, both fits and the
peeling still leave at least one two-thousandth. -/
theorem dense_partner_repair_margin_after_small_loss {M K a b : ℝ}
    (positive : 0 < M) (lower : 119 * M ≤ 200 * K) (upper : K ≤ M)
    (rowCharge : 15 * M * a ≤ 2 * K ^ 2)
    (vertexCharge : 15 * M * b ≤ 2 * K ^ 2) :
    M / 2000 ≤ K - a - b - M / 2 := by
  have product := mul_nonneg (sub_nonneg.mpr lower)
    (show 0 ≤ 631 * M - 200 * K by linarith)
  have squared := sq_nonneg M
  have paid : 15 * M * (M / 2000) ≤ 15 * M * (K - a - b - M / 2) := by
    nlinarith only [product, rowCharge, vertexCharge, squared]
  exact le_of_mul_le_mul_left paid (by positivity)

/-- A local opposite-partner repair retaining 119/200 suffices to meet
all original-average caps while retaining at least one two-thousandth. -/
theorem regularization_list_frozen_half_five_of_dense_local_partner_mass_after_small_loss
    {n p M : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (denseVertices : 8 * n ≤ M) (denseRows : 8 * p ≤ M)
    (lower : 119 * M ≤ 200 * ∑ i, (rows i).length) (upper : ∑ i, (rows i).length ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_dense_local_partner_mass_of_charge (by decide)
    rows simple free unique hn hp denseVertices denseRows upper
  dsimp only
  intro a b rowCharge vertexCharge
  exact dense_partner_repair_margin_after_small_loss (by exact_mod_cast (show 0 < M by omega))
    (by exact_mod_cast lower) (by exact_mod_cast upper) rowCharge vertexCharge

/-- A small number of branching incidences suffices for all four
original-average caps at half cutoff five. -/
theorem regularization_list_frozen_half_five_of_small_branching {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (few : 10 * multipleLaterPartnerCount rows ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ bound b _ => (allowed bound).false b,by omega,upper,caps⟩
  · obtain ⟨kept,sub,unique,lower⟩ := exists_local_opposite_partner_sublists_of_small_branching rows simple few
    have keptSimple (i : Fin p) := (sub i).nodup (simple i)
    have keptFree := localOrderAdmissible_of_sublist (half := true) simple sub free
    have denseV : 8 * n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
    have denseP : 8 * p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans (le_of_lt (not_le.mp low))
    exact regularization_list_frozen_half_five_of_dense_local_partner_mass kept keptSimple keptFree
      unique hn hp denseV denseP lower (sum_le_sum (fun i _ => (sub i).length_le))

/-- The small-branching theorem for the distinct nonempty convention. -/
theorem regularization_literal_frozen_half_five_of_small_branching {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (few : 10 * multipleLaterPartnerCount rows ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 250 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 250) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_small_branching
        rows (fun i => (valid i).2) free hn hp dense long few)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩


/-- Large shared supports imply a sufficiently small branching cost.
Simple half-five-free input with at least eleven common vertices in
each opposite pair admits the original-average witness. -/
theorem regularization_list_frozen_half_five_of_long_opposite_intersections {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (large : ∀ a ∈ orderedOppositePairs rows, 11 ≤ ((rows a.1).toFinset ∩ (rows a.2).toFinset).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 250 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_small_branching rows simple free hn hp dense long
    (multipleLaterPartnerCount_mul_le_mass_of_long_common (t := 10) rows free (by decide) large)

end OnlineReachabilityPreservers
