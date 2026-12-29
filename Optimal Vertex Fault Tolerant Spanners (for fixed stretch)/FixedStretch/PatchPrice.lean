import FixedStretch.PayPack
namespace FixedStretch.Transfer
open Finset Grouping SimpleGraph
attribute [local instance] Classical.propDecidable

theorem patch_price (h n u t : ℕ) (hu : 1 ≤ u)
    (hw : width (u^20)^4 ≤ u) (hs : u^5 ≤ h^4)
    (hcost : width (u^20)*u^20 + width n*(2*h^4)*u^20*u^20 ≤ t) :
    patchCost n (u^20) t (u^10) (h^4)*u^11 ≤ factor*h*(u^20*t) := by
  have h₁ : width (u^20)*u ≤ h := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ hw).trans ((le_of_eq (by ring : u*u^4 = u^5)).trans hs)
  have h₂ : 1 ≤ width (u^20)*u^10 := Nat.mul_pos (by unfold width;omega) (by positivity)
  have hc : 3 ≤ factor := by decide
  unfold patchCost
  calc
    _ ≤ (3*(width (u^20)*u^10)*t)*u^11 := by
      apply Nat.mul_le_mul_right
      nlinarith only [hcost,Nat.mul_le_mul_right t h₂]
    _ = 3*(width (u^20)*u)*(u^20*t) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc h₁)

variable {X : Type} [Fintype X] [DecidableEq X]

theorem pay_patch (P : Finset (Point X)) (h u t : ℕ) (hu : 1 ≤ u) (ht : 0 < t)
    (hp : PatchIn P (u^20) t)
    (cost : patchCost (Fintype.card X) (u^20) t (u^10) (h^4)*u^11 ≤ factor*h*(u^20*t)) :
    Pay P (h^4) (u^11) (factor*h) := by
  obtain ⟨b,A,W,ha,hw,sub⟩ := hp
  obtain ⟨c,hc⟩ := patch A W (u^10) (h^4) (by rw [ha];exact le_of_eq (by ring))
    (by rw [ha]; exact Nat.pow_le_pow_right hu (by decide))
  refine ⟨_,c,fun H => ?_⟩
  have hpos : 0 < u^20*t := by positivity
  rw [← ha,← hw] at cost hpos
  cases b
  · refine ⟨A ×ˢ W,?_,by rw [card_product];exact hpos,by rw [card_product];exact cost,?_⟩
    · rintro ⟨x,y⟩ he
      exact sub _ (mem_product.mp he).1 _ (mem_product.mp he).2
    rintro G K e e' ⟨x,y⟩ he
    exact hc G K (e.trans e'.symm) _ (mem_product.mp he).1 _ (mem_product.mp he).2
  · refine ⟨W ×ˢ A,?_,by rw [card_product,mul_comm];exact hpos,
      by rw [card_product,mul_comm W.card];exact cost,?_⟩
    · rintro ⟨x,y⟩ he
      exact sub _ (mem_product.mp he).2 _ (mem_product.mp he).1
    rintro G K e e' ⟨x,y⟩ he
    exact flip (hc G K (e.trans e'.symm) _ (mem_product.mp he).2 _ (mem_product.mp he).1)
end FixedStretch.Transfer
