import OnlineReachabilityPreservers.LedgerCount

/-! If each record can have only two exceptional first labels,
then each key occurs at most three times. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Summit
open Finset
variable {T I K : Type*} [DecidableEq I] [DecidableEq K]

theorem count [Fintype T] [Fintype K] (key : T → K) (i : T → I) (rank : T → ℕ)
    (A : T → Finset I) (few : ∀ t, (A t).card ≤ 2)
    (off : ∀ t, i t ∉ A t)
    (hit : ∀ t u, key t = key u → rank t ≤ rank u → t ≠ u → i t ∈ A u) :
    Fintype.card T ≤ 3*Fintype.card K := by
  classical
  rw [← card_univ,card_eq_sum_card_fiberwise (f := key) (t := univ) (fun _ _ => mem_univ _),mul_comm]
  have inj (t u) (same : key t = key u) (eq : i t = i u) : t = u := by
    by_contra ne
    rcases le_total (rank t) (rank u) with le | le
    · exact off u (eq ▸ hit t u same le ne)
    exact off t (eq.symm ▸ hit u t same.symm le (Ne.symm ne))
  have each (a : K) (_ : a ∈ univ) : (univ.filter fun t => key t = a).card ≤ 3 := by
    let s := univ.filter fun t => key t = a
    by_cases ne : s.Nonempty
    · obtain ⟨u,m,best⟩ := exists_max_image s rank ne
      refine (card_le_card_of_injOn (s := s) (t := insert (i u) (A u)) i ?_ ?_).trans
        ((card_insert_le ..).trans (Nat.succ_le_succ (few u)))
      · intro t mt
        by_cases e : t = u
        · subst t; exact mem_insert_self _ _
        exact mem_insert_of_mem (hit t u ((mem_filter.mp mt).2.trans (mem_filter.mp m).2.symm)
          (best t mt) e)
      intro t mt v mv
      exact inj _ _ ((mem_filter.mp mt).2.trans (mem_filter.mp mv).2.symm)
    change s.card ≤ 3
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp
  simpa using sum_le_sum each

end OnlineReachabilityPreservers.Detour.Summit
