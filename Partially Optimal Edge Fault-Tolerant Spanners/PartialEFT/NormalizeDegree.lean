import PartialEFT.Bisect

namespace PartialEFT.Graph
open Finset
variable {E V : Type} [LinearOrder E] [DecidableEq V] [Fintype V]
  (G : Graph V E) (H : Finset E) {n : ℕ}

def largeStars (n : ℕ) := univ.filter (fun v => 2*H.card ≤ n*G.deg H v)

omit [LinearOrder E] in
theorem large_limit (pos : 0 < H.card) (n : ℕ) : (G.largeStars H n).card ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) pos)
  calc
    _ = ∑ _v ∈ G.largeStars H n, 2*H.card := by simp
    _ ≤ ∑ v ∈ G.largeStars H n, n*G.deg H v :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ v, n*G.deg H v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := by rw [← mul_sum,G.handshake]

theorem increases (dense : n ≤ 2*H.card) (v : V)
    (big : 8*H.card ≤ n*G.deg H v) (A : Finset E)
    (part : A ⊆ G.starAt H v) (half : A.card = G.deg H v / 2) :
    (G.largeStars H n).card + 1 ≤ ((G.bisect v A).largeStars H n).card := by
  have small : 2*H.card ≤ n*A.card := by
    have := Nat.mul_le_mul_left n (show G.deg H v ≤ 2*A.card+1 by omega)
    rw [mul_add,mul_one,mul_left_comm] at this
    omega
  obtain ⟨a,b,c⟩ := G.new_stars H v A part
  let S := (G.largeStars H n).image some
  have eq : (insert none S).card = (G.largeStars H n).card+1 := by
    unfold S
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ => Option.some.inj)]
  rw [← eq]
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_insert.mp hx with rfl|m
  · unfold deg
    rw [a]
    exact small
  obtain ⟨u,i,rfl⟩ := mem_image.mp m
  by_cases e : u = v
  · subst u
    unfold deg
    rw [b,card_sdiff_of_subset part]
    exact small.trans (Nat.mul_le_mul_left _ (by unfold deg at half; omega))
  · unfold deg
    rw [c u e]
    exact (mem_filter.mp i).2

/-- At every stage there are at most n vertices of degree at least the
original average. An equitable split at four times that average adds one. -/
theorem terminate (pos : 0 < H.card) (dense : n ≤ 2*H.card) (fuel : ℕ)
    (room : n ≤ (G.largeStars H n).card + fuel) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (J : Graph W E),
      Splits H n G J ∧ Fintype.card V ≤ Fintype.card W ∧
      Fintype.card W ≤ Fintype.card V + fuel ∧ ∀ v, n*J.deg H v < 8*H.card := by
  induction fuel generalizing V with
  | zero =>
    refine ⟨V,inferInstance,inferInstance,G,.refl G,le_rfl,le_rfl,?_⟩
    intro v
    by_contra! big
    obtain ⟨A,part,half⟩ := exists_subset_card_eq
      (show G.deg H v / 2 ≤ (G.starAt H v).card from Nat.div_le_self _ _)
    have := G.increases H dense v big A part half
    have := (G.bisect v A).large_limit H pos n
    omega
  | succ fuel ih =>
    by_cases done : ∀ v, n*G.deg H v < 8*H.card
    · exact ⟨V,inferInstance,inferInstance,G,.refl G,le_rfl,Nat.le_add_right _ _,done⟩
    push Not at done
    obtain ⟨v,big⟩ := done
    obtain ⟨A,part,half⟩ := exists_subset_card_eq
      (show G.deg H v / 2 ≤ (G.starAt H v).card from Nat.div_le_self _ _)
    have := G.increases H dense v big A part half
    obtain ⟨W,fw,dw,J,t,l,h,b⟩ := ih (G.bisect v A) (by omega)
    rw [Fintype.card_option] at l h
    exact ⟨W,fw,dw,J,.step v A big part half t,by omega,by omega,b⟩

theorem degree_normalization {B : Finset (E × E)} {r : ℕ}
    (hn : 0 < Fintype.card V) (dense : Fintype.card V ≤ 2*H.card)
    (strong : G.Strong H B r) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (J : Graph W E),
      Splits H (Fintype.card V) G J ∧ Fintype.card V ≤ Fintype.card W ∧
      Fintype.card W ≤ 2*Fintype.card V ∧ J.Strong H B r ∧
      ∀ v, Fintype.card W*J.deg H v < 16*H.card := by
  obtain ⟨W,fw,dw,J,t,l,h,b⟩ := G.terminate H (n := Fintype.card V)
    (by omega) dense (Fintype.card V) (by omega)
  obtain ⟨π,proj⟩ := t.projects H
  refine ⟨W,fw,dw,J,t,l,by omega,proj.strong strong,fun v => ?_⟩
  have := Nat.mul_le_mul_right (J.deg H v) h
  rw [add_mul] at this
  have := b v
  omega

end PartialEFT.Graph
