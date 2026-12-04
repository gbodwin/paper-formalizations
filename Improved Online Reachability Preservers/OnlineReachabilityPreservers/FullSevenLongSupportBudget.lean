import OnlineReachabilityPreservers.FullSevenCutTriangleSupport
import OnlineReachabilityPreservers.FullSevenMaskedExtensionPhases

/-! Pay for repairing long rows by the number of supporting roles
of their surviving directed triangles. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private noncomputable def closingTrianglePatterns {I V : Type*}
    [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (initial : Finset (I × V)) (i : I) : Finset (TriangleShiftPattern I V) :=
  (survivingTriangleShiftPatterns paths initial).filter (fun t => t.closing = i)

/-- The number of occupied supporting roles, less one, on a closing
row that needs width cuts. A row appearing in both roles is counted
once in each. -/
noncomputable def longRowTriangleSupportRoleCharge {I V : Type*}
    [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (initial : Finset (I × V)) (width : ℕ) (i : I) : ℕ :=
  if width < (paths i).length then
    let patterns := closingTrianglePatterns paths initial i
    (patterns.image TriangleShiftPattern.first).card + (patterns.image TriangleShiftPattern.second).card - 1
  else 0

private noncomputable def longRowTriangleStartCover {I V : Type*}
    [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (initial : Finset (I × V)) (width : ℕ) (i : I) : Finset V :=
  if width < (paths i).length then (closingTrianglePatterns paths initial i).image TriangleShiftPattern.x else ∅

private theorem longRowTriangleStartCover_card_le {I V : Type*}
    [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (initial : Finset (I × V)) (width : ℕ) (i : I)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 5) :
    (longRowTriangleStartCover paths initial width i).card ≤
      longRowTriangleSupportRoleCharge paths initial width i := by
  classical
  unfold longRowTriangleStartCover longRowTriangleSupportRoleCharge
  split_ifs with long
  · let patterns := closingTrianglePatterns paths initial i
    change (patterns.image TriangleShiftPattern.x).card ≤ _
    apply card_image_le.trans
    by_cases active : patterns.Nonempty
    · have exactCount := card_triangle_patterns_lt_occupied_support_roles paths i initial patterns active
        simple (@unique) free (filter_subset _ _) (fun _ on => (mem_filter.mp on).2)
      change patterns.card ≤ (patterns.image TriangleShiftPattern.first).card +
        (patterns.image TriangleShiftPattern.second).card - 1
      omega
    · rw [not_nonempty_iff_eq_empty.mp active, card_empty]
      exact Nat.zero_le _
  · simp

private theorem long_of_maskedExtendedClosingPhase {I V : Type*}
    [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]
    {paths : I → List V} {initial : Finset (I × V)} {L : ℕ} {phase : Fin L}
    {t : TriangleShiftPattern I V}
    (active : phase ∈ t.maskedExtendedClosingPhases paths initial L) :
    L < (paths t.closing).length := by
  classical
  have extended : phase ∈ t.extendedClosingPhases paths L := (mem_filter.mp active).1
  have crossing : phase ∈ t.closingPhases paths L := (mem_filter.mp extended).1
  unfold TriangleShiftPattern.closingPhases shiftedCrossingPhases at crossing
  split_ifs at crossing with fits
  · exact fits
  · cases notMem_empty phase crossing

/-- A phase-independent support-role budget gives full-seven frozen
cleaning without enumerating triangle events at individual shifts. -/
theorem regularization_list_frozen_full_seven_of_long_support_role_budget
    {n p : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M →
        3*(initial.card + ∑ i, longRowTriangleSupportRoleCharge paths initial L i) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  let cover (i : Fin p) (_phase : Fin L) := longRowTriangleStartCover paths initial L i
  refine regularization_list_frozen_full_seven_of_masked_extended_phase_covers
    paths simple (@unique) free hn hp dense long initial cover ?_ ?_
  · intro t occurs phase active _ _
    have fits : L < (paths t.closing).length := long_of_maskedExtendedClosingPhase active
    exact Or.inl (by
      unfold cover longRowTriangleStartCover closingTrianglePatterns
      rw [ite_eq_left fits]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨occurs, rfl⟩))
  · dsimp only
    intro high
    have sum_le : (∑ i, (longRowTriangleStartCover paths initial L i).card) ≤
        ∑ i, longRowTriangleSupportRoleCharge paths initial L i :=
      sum_le_sum (fun i _ => longRowTriangleStartCover_card_le paths initial L i simple (@unique)
        (fun _ k => free (by omega)))
    have total := (Nat.mul_le_mul_left 3 (Nat.add_le_add_left sum_le initial.card)).trans (budget high)
    change 3*(L*initial.card+(∑ i, ∑ phase, (cover i phase).card)) ≤ L*M
    simp only [cover, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, Nat.cast_id]
    calc
      _ = L*(3*(initial.card + ∑ i, (longRowTriangleStartCover paths initial L i).card)) := by ring
      _ ≤ L*M := Nat.mul_le_mul_left L total

/-- The same support-role budget gives the result for distinct
nonempty rows. -/
theorem regularization_literal_frozen_full_seven_of_long_support_role_budget
    {n p : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M →
        3*(initial.card + ∑ i, longRowTriangleSupportRoleCharge paths initial L i) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_long_support_role_budget paths simple (@unique)
        free hn hp dense long initial budget

end OnlineReachabilityPreservers
