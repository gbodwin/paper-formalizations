import OnlineReachabilityPreservers.HalfFivePositiveCrop

/-! Integer parity gives additional mass after removing opposite intersections. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The number of vertices whose original occurrence count plus their
number of starts after opposite pruning is odd. -/
noncomputable def oppositePruningOddVertices {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (paths : Fin p → List V) : ℕ :=
  ∑ v, ((occurrences (fun i => (paths i).toFinset) v).card +
    (occurrences (fun i => ((removeOppositeIntersections paths i).take 1).toFinset) v).card)%2

theorem opposite_pruning_start_mass {V : Type*} [DecidableEq V] {p : ℕ}
    (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup) :
    (∑ i, ((removeOppositeIntersections paths i).take 1).toFinset.card) =
      (univ.filter fun i => paths i≠[]).card := by
  let starts (i : Fin p) := ((removeOppositeIntersections paths i).take 1).toFinset
  change (∑ i, (starts i).card) = _
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  by_cases nonempty : paths i≠[]
  · have keptNonempty : removeOppositeIntersections paths i≠[] :=
      List.ne_nil_of_mem (removeOppositeIntersections_getLast_mem simple i nonempty)
    cases survives : removeOppositeIntersections paths i with
    | nil => exact (keptNonempty survives).elim
    | cons v rest => simp [starts,survives,nonempty]
  · have empty : paths i=[] := not_ne_iff.mp nonempty
    have survives : removeOppositeIntersections paths i=[] :=
      List.eq_nil_of_sublist_nil (empty ▸ removeOppositeIntersections_sublist paths i)
    simp [starts,survives,nonempty]

/-- The local pruning inequality rounds independently at each vertex. -/
theorem removeOppositeIntersections_mass_with_parity {V : Type*} [Fintype V] [DecidableEq V] {p k : ℕ}
    (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (three : 3≤k) :
    (∑ i, (paths i).length) + (univ.filter fun i => paths i≠[]).card + oppositePruningOddVertices paths ≤
      2*(∑ i, (removeOppositeIntersections paths i).length) := by
  let orig (i : Fin p) := (paths i).toFinset
  let kept (i : Fin p) := (removeOppositeIntersections paths i).toFinset
  let starts (i : Fin p) := ((removeOppositeIntersections paths i).take 1).toFinset
  have oldLength (i : Fin p) : (orig i).card = (paths i).length :=
    List.toFinset_card_of_nodup (simple i)
  have newLength (i : Fin p) : (kept i).card = (removeOppositeIntersections paths i).length :=
    List.toFinset_card_of_nodup ((removeOppositeIntersections_sublist paths i).nodup (simple i))
  have startMass := opposite_pruning_start_mass paths simple
  change (∑ i, (starts i).card) = _ at startMass
  rw [← startMass]
  simp only [← oldLength, ← newLength, ← sum_occurrences orig, ← sum_occurrences kept,
    ← sum_occurrences starts, oppositePruningOddVertices, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro v _
  have localBound := removeOppositeIntersections_degree_with_starts simple free three v
  dsimp only [orig,kept,starts]
  omega

/-- The occupied-row and parity credits together are at least the number
of odd original degrees, which can be counted before any pruning. -/
theorem oppositePruningOddVertices_add_rows_ge_odd_degrees {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup) :
    (∑ v, (occurrences (fun i => (paths i).toFinset) v).card%2) ≤
      (univ.filter fun i => paths i≠[]).card + oppositePruningOddVertices paths := by
  let starts (i : Fin p) := ((removeOppositeIntersections paths i).take 1).toFinset
  have startMass := opposite_pruning_start_mass paths simple
  change (∑ i, (starts i).card) = _ at startMass
  simp only [← startMass, ← sum_occurrences starts, oppositePruningOddVertices, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  change (occurrences (fun i => (paths i).toFinset) v).card%2 ≤ (occurrences starts v).card +
    ((occurrences (fun i => (paths i).toFinset) v).card+(occurrences starts v).card)%2
  omega

/-- At half cutoff five, enough occupied rows and vertex rounding
credit pay the integer lower charges. -/
theorem regularization_list_frozen_half_five_of_pruning_parity {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (bonus : 3*(∑ i, (paths i).length)≤40*((univ.filter fun i => paths i≠[]).card+oppositePruningOddVertices paths)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let K := ∑ i, (removeOppositeIntersections paths i).length
  have positive : 0<M := hn.trans_le dense
  have mPos : 0<(M:ℝ) := Nat.cast_pos.mpr positive
  have retained : 43*M≤80*K := by
    have gain := removeOppositeIntersections_mass_with_parity paths simple free (by decide)
    change 3*M≤40*((univ.filter fun i => paths i≠[]).card+oppositePruningOddVertices paths) at bonus
    change M+(univ.filter fun i => paths i≠[]).card+oppositePruningOddVertices paths≤2*K at gain
    omega
  have upper : K≤M := sum_le_sum (fun i _ => (removeOppositeIntersections_sublist paths i).length_le)
  have ratio : (43/80:ℝ)*M≤(K:ℝ) := by
    have bound : 43*(M:ℝ)≤80*(K:ℝ) := by exact_mod_cast retained
    linarith only [bound]
  have lower := half_pruned_crop_score_ge positive ratio upper
  have calcScore : (M:ℝ)/2 < (43/80:ℝ)*M-4*((43/80:ℝ)*M)^2/(31*(M:ℝ)) := by
    apply (mul_lt_mul_iff_right₀ (show (0:ℝ)<31*(M:ℝ) by positivity)).mp
    rw [mul_sub,mul_comm (31*(M:ℝ)) (4*((43/80:ℝ)*M)^2/(31*(M:ℝ))),
      div_mul_cancel₀ _ (show (31:ℝ)*M≠0 by positivity)]
    nlinarith only [sq_pos_of_pos mPos]
  have chargeSide (q : ℕ) : 4*(q*((M-1)/(4*q)))≤M := calc
    _ = ((M-1)/(4*q))*(4*q) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have fee : (frozenLowerPeelCharge n p M:ℝ)≤(M:ℝ)/2 := by
    have nPaid : 4*((n:ℝ)*(((M-1)/(4*n):ℕ):ℝ))≤(M:ℝ) := by exact_mod_cast chargeSide n
    have pPaid : 4*((p:ℝ)*(((M-1)/(4*p):ℕ):ℝ))≤(M:ℝ) := by exact_mod_cast chargeSide p
    unfold frozenLowerPeelCharge
    push_cast
    linarith only [nPaid,pPaid]
  exact regularization_list_frozen_half_of_positive_crop_score paths simple free (by decide)
    (listRegularizedPaths_halfFree_five_after_opposite_pruning paths simple free) hn hp dense long
    ((fee.trans_lt calcScore).trans_le lower)

/-- Enough odd original degrees suffice for both original budgets and
all four caps at half cutoff five. The criterion uses only the input. -/
theorem regularization_list_frozen_half_five_of_odd_degree_count {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (oddCount : 3*(∑ i, (paths i).length)≤40*(∑ v, (occurrences (fun i => (paths i).toFinset) v).card%2)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_pruning_parity paths simple free hn hp dense long
    (oddCount.trans (Nat.mul_le_mul_left _ (oppositePruningOddVertices_add_rows_ge_odd_degrees paths simple)))

/-- Any certified lower bound on twice the pruned mass gives a half-five
witness when it pays the exact two lower charges in the crop score. -/
theorem regularization_list_frozen_half_five_of_pruned_mass_charge {n p T : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (credit : T ≤ 2*(∑ i, (removeOppositeIntersections paths i).length))
    (room : let M := ∑ i, (paths i).length
      4*T^2+124*M*frozenLowerPeelCharge n p M < 62*M*T) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let K := ∑ i, (removeOppositeIntersections paths i).length
  let C := frozenLowerPeelCharge n p M
  let u := (T:ℝ)/2
  have positive : 0<M := hn.trans_le dense
  have mPos : 0<(M:ℝ) := Nat.cast_pos.mpr positive
  change T≤2*K at credit
  have lower : u≤(K:ℝ) := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by exact_mod_cast (show T≤K*2 by omega))
  have upper : K≤M := sum_le_sum (fun i _ => (removeOppositeIntersections_sublist paths i).length_le)
  have realRoom : 4*(T:ℝ)^2+124*(M:ℝ)*(C:ℝ)<62*(M:ℝ)*(T:ℝ) := by exact_mod_cast room
  have penalty : (4*u^2/(31*(M:ℝ)))*(124*(M:ℝ))=16*u^2 := by
    field_simp
    ring
  have fits : (C:ℝ) < u-4*u^2/(31*(M:ℝ)) := by
    apply (mul_lt_mul_iff_right₀ (show (0:ℝ)<124*(M:ℝ) by positivity)).mp
    rw [mul_sub,mul_comm (124*(M:ℝ)) (4*u^2/(31*(M:ℝ))),penalty]
    dsimp only [u]
    nlinarith only [realRoom]
  exact regularization_list_frozen_half_of_positive_crop_score paths simple free (by decide)
    (listRegularizedPaths_halfFree_five_after_opposite_pruning paths simple free) hn hp dense long
    (fits.trans_le (half_pruned_crop_score_ge positive lower upper))

/-- At half cutoff five, use the exact two lower charges with the
rounded per-vertex lower bound on the mass after opposite pruning. -/
theorem regularization_list_frozen_half_five_of_pruning_parity_charge {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (room : let M := ∑ i, (paths i).length
      let T := M+(univ.filter fun i => paths i≠[]).card+oppositePruningOddVertices paths
      4*T^2+124*M*frozenLowerPeelCharge n p M < 62*M*T) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_pruned_mass_charge paths simple free hn hp dense long
    (removeOppositeIntersections_mass_with_parity paths simple free (by decide)) room

/-- The odd-degree test also gives distinct nonempty output from
simple distinct nonempty half-five-free input. -/
theorem regularization_literal_frozen_half_five_of_odd_degree_count {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (oddCount : 3*(∑ i, (paths i).length)≤40*(∑ v, (occurrences (fun i => (paths i).toFinset) v).card%2)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,oneToOne,nonempty,simple,allowed,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 8)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_odd_degree_count paths (fun i => (valid i).2)
        free hn hp dense long oddCount)
  exact ⟨v,vFit,q,qFit,clean,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,retention,upper,caps⟩

end OnlineReachabilityPreservers
