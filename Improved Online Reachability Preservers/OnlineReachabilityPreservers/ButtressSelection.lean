import OnlineReachabilityPreservers.ButtressSample

/-! Extract one trial and one independent color. The forbidden family
can be recomputed separately in each trial. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset Peel
variable {α Ω : Type*} [DecidableEq α] [Fintype Ω] [Nonempty Ω]
  {E : Ω → Finset (Finset α)} {T : Ω → Finset α} {U : Finset α} {r t : ℕ}

def Large (E : Ω → Finset (Finset α)) (r t : ℕ) (T : Ω → Finset α) (U : Finset α) :=
  ∃ C ⊆ U, U.card < 2*C.card ∧ Stable E r t T C

theorem select (empty : ∀ i, ∅ ∉ E i) (pos : 0 < r) (small : ¬ Large E r t T U) :
    ∃ i, ∃ A ⊆ T i, U.card ≤ 2*(r*t)*A.card ∧ ∀ e ∈ E i, ¬ e ⊆ A := by
  classical
  obtain ⟨C,inside,ok,B,sub,paint,pay⟩ := recover T empty pos t U
  have low : 2*C.card ≤ U.card := le_of_not_gt fun big => small ⟨C,inside,big,ok⟩
  obtain ⟨i,_,best⟩ := exists_max_image univ (fun j => (B j).card) univ_nonempty
  have size : U.card - C.card ≤ t*(B i).card := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Ω))
    refine pay.trans ((Nat.mul_le_mul_left t (sum_le_sum best)).trans_eq ?_)
    rw [sum_const,card_univ,smul_eq_mul]
    ring
  obtain ⟨f,good⟩ := paint i
  let D (c : Fin r) := (B i).filter fun x => f x = c
  obtain ⟨c,_,win⟩ := exists_max_image univ (fun c => (D c).card) ⟨⟨0,pos⟩,mem_univ _⟩
  have gain : (B i).card ≤ r*(D c).card := by
    rw [card_eq_sum_card_fiberwise (s := B i) (t := univ) (f := f) (fun _ _ => mem_univ _)]
    exact (sum_le_sum win).trans_eq (by simp)
  have part : D c ⊆ B i := filter_subset ..
  refine ⟨i,D c,part.trans ((sub i).trans inter_subset_right),?_,?_⟩
  · calc
      _ ≤ 2*(U.card-C.card) := by omega
      _ ≤ 2*(t*(r*(D c).card)) := Nat.mul_le_mul_left 2 (size.trans (Nat.mul_le_mul_left _ gain))
      _ = _ := by ring
  intro e m contained
  obtain ⟨x,_,off⟩ := good e m (contained.trans part) c (fun _ h => (mem_filter.mp (contained h)).2)
  exact notMem_empty x off

end OnlineReachabilityPreservers.Buttress
