import OnlineReachabilityPreservers.StripeBudget
import OnlineReachabilityPreservers.ExtremalCopyBounds
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! Exact comparison sizes and literal input/output paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p k M B : ℕ} {half : Bool}

/-- Empty padding is used only in the comparison systems. -/
theorem stripe_budget_iff :
    StripeBudget half k n p B ↔
    ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
      localOrderAdmissible half k rows → (∑ i, (rows i).length) ≤ B := by
  refine ⟨fun h => h n le_rfl p le_rfl,?_⟩
  intro test v hv r hr rows ss ok
  obtain ⟨out,si,ad,eq⟩ := exists_disjoint_copies_with_budgets rows ss ok
    (t := 1) (N := n) (P := p) (by simpa using hv) (by simpa using hr)
  simpa only [eq,one_mul] using test out si ad

theorem stripe_frozen_sixteenth_literal (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths) (nonempty : ∀ i, paths i ≠ []) (two : 2 ≤ k)
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (mass : (∑ i, (paths i).length) = M) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M)
    (row : StripeBudget half k n ((p+15)/16) (M/4))
    (col : StripeBudget half k ((n+15)/16) p (M/4)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  subst M
  apply regularization_list_frozen_distinct_of_indexed paths distinct nonempty simple allowed
    two hn hp dense (by decide)
  intro _ long
  exact stripe_frozen_sixteenth paths simple allowed rfl hn hp dense long row col

theorem stripe_frozen_full_literal (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths) (nonempty : ∀ i, paths i ≠ []) (two : 2 ≤ k)
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (mass : (∑ i, (paths i).length) = M) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ M) (long : 64*p ≤ M)
    (row : StripeBudget false k n ((p+15)/16) (7*M/15)) :
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  subst M
  apply regularization_list_frozen_distinct_of_indexed paths distinct nonempty simple allowed
    two hn hp dense (by decide)
  intro _ _
  exact stripe_frozen_full paths simple allowed rfl hn hp dense long row

end OnlineReachabilityPreservers
