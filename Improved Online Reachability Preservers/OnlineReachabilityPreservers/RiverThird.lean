import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! At a fixed vertex each retained row only has to avoid one outgoing
choice. A row with at most one predecessor costs at most three rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset

theorem third {I : Type*} [DecidableEq I] (s : Finset I) (f : I → I)
    (diff : ∀ i ∈ s, f i ≠ i) :
    ∃ u ⊆ s, s.card ≤ 3*u.card ∧ ∀ i ∈ u, f i ∉ u := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅,Subset.rfl,by simp,by simp⟩
  obtain ⟨i,hi,few⟩ : ∃ i ∈ s, (s.filter fun j => f j = i).card ≤ 1 := by
    by_contra! bad
    have grow : (∑ _i ∈ s, (1 : ℕ)) < ∑ i ∈ s, (s.filter fun j => f j = i).card :=
      sum_lt_sum_of_nonempty ne bad
    rw [← card_eq_sum_ones] at grow
    rw [sum_card_fiberwise_eq_card_filter] at grow
    have lim := card_filter_le s (fun i => f i ∈ s)
    exact grow.not_ge lim
  let cut := insert i (insert (f i) (s.filter fun j => f j = i))
  have small : cut.card ≤ 3 := (card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ few)))
  have gone : i ∉ s \ cut := fun m => (mem_sdiff.mp m).2 (mem_insert_self ..)
  have strict : s \ cut ⊂ s := ⟨sdiff_subset,fun h => gone (h hi)⟩
  obtain ⟨u,sub,mass,away⟩ := ih _ strict (fun j m => diff j (mem_sdiff.mp m).1)
  have off (j) (h : j ∈ u) := (mem_sdiff.mp (sub h)).2
  refine ⟨insert i u,insert_subset hi (sub.trans sdiff_subset),?_,?_⟩
  · rw [card_insert_of_notMem (fun m => gone (sub m))]
    have b : s.card ≤ (s \ cut).card + cut.card := by
      refine (card_le_card (show s ⊆ s \ cut ∪ cut from ?_)).trans (card_union_le ..)
      intro j m
      by_cases t : j ∈ cut
      · exact mem_union_right _ t
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,t⟩)
    omega
  intro j m h
  rcases mem_insert.mp m with rfl | on
  · exact (mem_insert.mp h).elim (diff _ hi) fun live =>
      off _ live (mem_insert_of_mem (mem_insert_self ..))
  rcases mem_insert.mp h with eq | live
  · exact off _ on (mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨(mem_sdiff.mp (sub on)).1,eq⟩)))
  exact away _ on live

end OnlineReachabilityPreservers.River
