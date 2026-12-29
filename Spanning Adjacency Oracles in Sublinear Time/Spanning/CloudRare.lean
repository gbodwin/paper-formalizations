import Spanning.CloudUniform
import Spanning.CloudMoves

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {s h d : ℕ} {H : Pins V s}
    {a b p : PortPair V s} {A : Finset V}

theorem rare (ab : (a,b) ∈ H) (cover : Covers H A) (hp : p.1 ∈ A) (free : ¬ Locked H p)
    (size : d*A.card+A.card ≤ h) (i : Bool) :
    d*(bad (cloud H a b h i) (reply p) (fresh A s)).card ≤ (cloud H a b h i).card := by
  let S := cloud H a b h i
  let B := bad S (reply p) (fresh A s)
  let D : Finset (Move V s) := B.sigma (options A p)
  let U : Finset (PortPair V s) := A ×ˢ univ
  have cardU : U.card = A.card * (s*s) := by simp [U]
  have up : 0 < U.card := card_pos.mpr ⟨p,mem_product.mpr ⟨hp,mem_univ _⟩⟩
  have low : B.card * (d*U.card) ≤ D.card := by
    unfold D
    rw [cardU,card_sigma]
    exact (by simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (s := B) (fun w m => many_options (p := p) (mem_filter.mp m).1 size)))
  have opt (x : Move V s) (m : x ∈ D) :
      x.2.1 ∉ A ∧ x.1.color x.2.1 = x.1.color (reply p x.1).1 := by
    have z := mem_sdiff.mp (mem_product.mp (mem_sigma.mp m).2).1
    exact ⟨z.2,(mem_filter.mp z.1).2⟩
  have high : D.card ≤ (S ×ˢ U).card := by
    apply card_le_card_of_injOn (encode p)
    · intro x m
      obtain ⟨hw,hr⟩ := mem_filter.mp (mem_sigma.mp m).1
      have hit : (reply p x.1).1 ∈ A := by
        by_contra no
        exact hr (mem_fresh.mpr no)
      exact mem_product.mpr ⟨exchange_mem ab cover free hw (opt x m).1 (opt x m).2,
        mem_product.mpr ⟨hit,mem_univ _⟩⟩
    · intro x mx y my e
      have ne (z : Move V s) (m : z ∈ D) : p ≠ z.2 :=
        fun k => (opt z m).1 (k ▸ hp)
      have eq := congrArg (decode p) e
      rwa [inverse (ne x mx),inverse (ne y my)] at eq
  rw [card_product] at high
  change d*B.card ≤ S.card
  apply Nat.le_of_mul_le_mul_right _ up
  rw [show d*B.card*U.card = B.card*(d*U.card) by ring]
  exact low.trans high

end Spanning.Lower.Exposure
