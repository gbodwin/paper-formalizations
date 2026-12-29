import Spanning.SolidMoves

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {s h d : ℕ}
    {H : Pins V s} {a b p : PortPair V s} {A : Finset V}

theorem solid_rare (ab : (a,b) ∈ H) (cover : Covers H A) (hp : p.1 ∈ A) (free : ¬ Locked H p)
    (size : 2*d*A.card + 2*A.card ≤ h) (i : Bool) :
    d*(bad (solidSet (cloud H a b h i)) (reply p) (fresh A s)).card ≤
      (solidSet (cloud H a b h i)).card := by
  let S := solidSet (cloud H a b h i)
  let B := bad S (reply p) (fresh A s)
  let D : Finset (Move V s) := B.sigma (both A p)
  let U : Finset (PortPair V s) := A ×ˢ univ
  have cardU : U.card = A.card * (s*s) := by simp [U]
  have up : 0 < U.card := card_pos.mpr ⟨p,mem_product.mpr ⟨hp,mem_univ _⟩⟩
  have low : B.card * (2*d*U.card) ≤ D.card := by
    unfold D
    rw [cardU,card_sigma]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (s := B) (fun w m => many_both (p := p)
        (in_solid.mp (mem_filter.mp m).1).1 size))
  have opt (x : Move V s) (m : x ∈ D) :
      x.2.1 ∉ A ∧ (x.1.M.mate x.2).1 ∉ A ∧
      x.1.color x.2.1 = x.1.color (reply p x.1).1 := by
    obtain ⟨first,second⟩ := mem_filter.mp (mem_sigma.mp m).2
    have z := mem_sdiff.mp (mem_product.mp first).1
    exact ⟨z.2,second,(mem_filter.mp z.1).2⟩
  have ne (x : Move V s) (m : x ∈ D) : p ≠ x.2 ∧ p ≠ x.1.M.mate x.2 :=
    ⟨fun k => (opt x m).1 (k ▸ hp),fun k => (opt x m).2.1 (k ▸ hp)⟩
  have high : D.card ≤ ((S ×ˢ U) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (solidEncode p)
    · intro x m
      obtain ⟨hw,hr⟩ := mem_filter.mp (mem_sigma.mp m).1
      obtain ⟨old,con⟩ := in_solid.mp hw
      have hit : (reply p x.1).1 ∈ A := by
        by_contra no
        exact hr (mem_fresh.mpr no)
      refine mem_product.mpr ⟨mem_product.mpr ⟨?_,mem_product.mpr ⟨hit,mem_univ _⟩⟩,
        mem_univ _⟩
      change exchange x.1 p (chosen p x) ∈ S
      obtain ⟨u,v,col⟩ := opt x m
      classical
      by_cases g : (x.1.M.swapReply p x.2).Solid
      · have e : chosen p x = x.2 := by simp [chosen,flipFlag,g]
        rw [e]
        exact in_solid.mpr ⟨exchange_mem ab cover free old u col,g⟩
      · have e : chosen p x = x.1.M.mate x.2 := by simp [chosen,flipFlag,g]
        rw [e]
        have cc := (second_color ab cover old u).trans col
        exact in_solid.mpr ⟨exchange_mem ab cover free old v cc,
          (x.1.M.either_solid con (ne x m).1 (ne x m).2).resolve_left g⟩
    · intro x mx y my e
      have eq := congrArg (solidDecode p) e
      rwa [solid_inverse (ne x mx).1 (ne x mx).2,solid_inverse (ne y my).1 (ne y my).2] at eq
  rw [card_product,card_product,card_univ,Fintype.card_bool] at high
  change d*B.card ≤ S.card
  apply Nat.le_of_mul_le_mul_right _ (show 0 < U.card*2 from Nat.mul_pos up (by decide))
  linarith

end Spanning.Lower.Exposure
