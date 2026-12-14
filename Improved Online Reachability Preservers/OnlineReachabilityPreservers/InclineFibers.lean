import OnlineReachabilityPreservers.InclineDepth
import OnlineReachabilityPreservers.HalfSixScoreGap

/-! If the first key predicts the second, keep a large subset where
the second also predicts the first. The second fibers have bounded size. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset

theorem reverseKey {α K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (S : Finset α) (a b : α → K) {L : ℕ}
    (predict : ∀ x ∈ S, ∀ y ∈ S, a x = a y → b x = b y)
    (width : ∀ j, (S.filter fun x => b x = j).card ≤ L) :
    ∃ T ⊆ S, S.card^2 ≤ Fintype.card K * L * T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, b x = b y → a x = a y := by
  let size := fun i => (S.filter fun x => a x = i).card
  let cell := fun j i => (S.filter fun x => b x = j ∧ a x = i).card
  choose best _ win using fun j => exists_max_image univ (cell j) univ_nonempty
  let T := S.filter fun x => a x = best (b x)
  let large := fun j => (T.filter fun x => b x = j).card
  have point (x) (m : x ∈ S) : size (a x) ≤ large (b x) := by
    have first : size (a x) ≤ cell (b x) (a x) := by
      apply card_le_card
      intro y hy
      obtain ⟨my,eq⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨my,predict y my x m eq,eq⟩
    refine first.trans ((win (b x) _ (mem_univ (a x))).trans (card_le_card ?_))
    intro y hy
    obtain ⟨my,eq,top⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨my,top.trans (congrArg best eq.symm)⟩,eq⟩
  refine ⟨T,filter_subset ..,?_,fun x mx y my eq =>
    (mem_filter.mp mx).2.trans ((congrArg best eq).trans (mem_filter.mp my).2.symm)⟩
  have sum : ∑ i, size i = S.card :=
    (card_eq_sum_card_fiberwise (s := S) (f := a) (t := univ) (fun _ _ => mem_univ _)).symm
  have ss : ∑ i, size i ^ 2 = ∑ x ∈ S, size (a x) := by
    rw [← sum_fiberwise_of_maps_to (s := S) (g := a) (t := univ)
      (fun _ _ => mem_univ _) (fun x => size (a x))]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (g := fun _ => size i) (fun x m => congrArg size (mem_filter.mp m).2)]
    rw [sum_const,smul_eq_mul,pow_two]
  have cap : ∑ x ∈ S, large (b x) ≤ L*T.card := by
    rw [← sum_fiberwise_of_maps_to (s := S) (g := b) (t := univ)
      (fun _ _ => mem_univ _) (fun x => large (b x)),
      card_eq_sum_card_fiberwise (s := T) (t := univ) (f := b) (fun _ _ => mem_univ _),mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => large j) (fun x m => congrArg large (mem_filter.mp m).2)]
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (width j)
  have cs : S.card^2 ≤ Fintype.card K * ∑ i, size i^2 := by
    simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_univ,sum] using
      sum_mul_sq_le_sq_mul_sq (R := ℕ) univ (fun _ => 1) size
  rw [ss] at cs
  rw [mul_assoc]
  exact cs.trans (Nat.mul_le_mul_left _ ((sum_le_sum point).trans cap))

end OnlineReachabilityPreservers.Incline
