import Spanning.Pairs

namespace Spanning
open Finset
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def trials_bad (E : Finset A) (F : Finset B) (X : Finset A) (Y : A → Finset B) :=
  (X ×ˢ F) ∪ E.biUnion fun a => ({a} ×ˢ Y a)

theorem trials_bound {E : Finset A} {F : Finset B} {X : Finset A} {Y : A → Finset B}
    {q x y : ℕ} (hx : q * X.card ≤ x * E.card)
    (hy : ∀ a ∈ E, q * (Y a).card ≤ y * F.card) :
    q * (trials_bad E F X Y).card ≤ (x+y) * (E ×ˢ F).card := by
  unfold trials_bad
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
  rw [Nat.mul_add,card_product,card_product,← Nat.mul_assoc]
  have b : ∀ a ∈ E, q * ({a} ×ˢ Y a).card ≤ y * F.card := by
    intro a h
    simpa using hy a h
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hx) (finite_union E _ b))
  exact le_of_eq (by ring)

theorem trials_safe {E : Finset A} {F : Finset B} {X : Finset A} {Y : A → Finset B}
    {z : A × B} (live : z ∈ E ×ˢ F) (ok : z ∉ trials_bad E F X Y) :
    z.1 ∉ X ∧ z.2 ∉ Y z.1 := by
  obtain ⟨ha,hb⟩ := mem_product.mp live
  refine ⟨fun h => ok (mem_union_left _ (mem_product.mpr ⟨h,hb⟩)),?_⟩
  exact fun h => ok (mem_union_right _ (mem_biUnion.mpr ⟨z.1,ha,
    mem_product.mpr ⟨mem_singleton_self _,h⟩⟩))

end Spanning
