import OnlineReachabilityPreservers.RaffleQuota

/-! Erase the first endpoint of each monochromatic mark on its own path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
variable {V I Ω : Type*} [DecidableEq V] [Fintype Ω] [Nonempty Ω]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)}
variable {T : Type*} [Fintype T] [Fintype I] [Fintype V]
  (j : T → I) (x y : T → V)

variable [DecidableEq I] {D : ℕ}

theorem quota (X : I → Finset V) (ok : Balanced c u) (ne : ∀ t, x t ≠ y t) (big : 30 ≤ D) :
    ∃ (f : V → Ω) (Z : I → Finset V), (∀ i, Z i ⊆ X i) ∧
      (∀ i b, load (Z i) (c i ∘ f) b ≤ D) ∧
      (∀ t, x t ∈ Z (j t) → c (j t) (f (x t)) ≠ c (j t) (f (y t))) ∧
      9*Fintype.card Ω*(∑ i, min (q i*D) (X i).card) ≤
        10*Fintype.card Ω*(∑ i, (Z i).card) + 10*∑ t, u (j t) := by
  obtain ⟨f,Y,part,cap,pay⟩ := clipped j x y X ok ne big
  let S := univ.filter fun t => c (j t) (f (x t)) = c (j t) (f (y t))
  let A i := S.filter fun t => j t = i
  let Z i := Y i \ (A i).image x
  have sub i : Z i ⊆ Y i := sdiff_subset
  refine ⟨f,Z,fun i => (sub i).trans (part i),?_,?_,?_⟩
  · intro i b
    exact (card_le_card (filter_subset_filter _ (sub i))).trans (cap i b)
  · intro t kept hit
    exact (mem_sdiff.mp kept).2 (mem_image.mpr
      ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩,rfl⟩)
  have total : ∑ i, (A i).card = hits j x y c f := by
    unfold hits
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := j) (fun _ _ => mem_univ _)).symm
  have delta (i) : (Y i).card ≤ (Z i).card + (A i).card := by
    have bound := card_le_card (show Y i ⊆ Z i ∪ (A i).image x by
      intro a ha
      by_cases m : a ∈ (A i).image x
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,m⟩))
    exact bound.trans (card_union_le .. |>.trans (Nat.add_le_add_left card_image_le _))
  have loss := sum_le_sum (s := univ) fun i _ => delta i
  rw [sum_add_distrib,total] at loss
  have scaled := Nat.mul_le_mul_left (10*Fintype.card Ω) loss
  rw [mul_add] at scaled
  omega

end OnlineReachabilityPreservers.Raffle
