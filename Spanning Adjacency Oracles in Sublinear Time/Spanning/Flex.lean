import Spanning.Reorder

namespace Spanning.Prepare
open Finset
variable {n D r : ℕ} {G : Graph (Vertex n)} {c : Vertex n → Vertex n}
  {A : Finset (Vertex n)} {w : Vertex n → Finset (Vertex n)}
  {es : List (Edge n)}

def response (G : Graph (Vertex n)) (m : Mode) (c : Vertex n → Vertex n)
    (es : List (Edge n)) :=
  let R := build G m c es
  G.filter fun e => e ∈ R.edges ∨ (c e.1 ≠ c e.2 ∧
    m.key c e.1 e.2 ∉ R.dict ∧ m.key c e.2 e.1 ∉ R.dict)

theorem three_any (s : Simple G) (sub : stream w ⊆ es) (ok : ∀ e ∈ es, Link G e.1 e.2)
    (all : Covered G c) (ha : ∀ x, c x ∈ A) (hit : HeavyHit G c D r w) :
    let H := response G .three c es
    Spanner G H 3 ∧ r * H.card ≤ r*(n+n*A.card) + n*A.card*D := by
  intro H
  refine ⟨regular_three all _ ok,?_⟩
  have bound : H ⊆ (build G .three c es).edges ∪
      ((univ ×ˢ A).biUnion fun p => light G c p D r) := by
    intro e he
    obtain ⟨g,saved|⟨ne,a,b⟩⟩ := mem_filter.mp he
    · exact mem_union_left _ saved
    refine mem_union_right _ (mem_biUnion.mpr
      ⟨(e.1,c e.2),mem_product.mpr ⟨mem_univ _,ha _⟩,?_⟩)
    rw [light,ite_eq_left (thin hit ne (missing sub a b))]
    exact mem_image.mpr ⟨e.2,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl g⟩,rfl⟩,rfl⟩
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card bound).trans (card_union_le ..)))
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (saved_three s
    (build_ok _ _ _ _ ok) ha)) (light_bound ..)

theorem five_any (s : Simple G) (sub : stream w ⊆ es) (ok : ∀ e ∈ es, Link G e.1 e.2)
    (all : Covered G c) (ha : ∀ x, c x ∈ A) (hit : RowHit (between G c) D r w) :
    let H := response G .five c es
    Spanner G H 5 ∧ r * H.card ≤ r*(n+A.card^2) + A.card^2*D := by
  intro H
  refine ⟨regular_five all _ ok,?_⟩
  have bound : H ⊆ (build G .five c es).edges ∪ thinRows (between G c) (A ×ˢ A) D r := by
    intro e he
    obtain ⟨g,saved|⟨ne,a,b⟩⟩ := mem_filter.mp he
    · exact mem_union_left _ saved
    refine mem_union_right _ (mem_biUnion.mpr ⟨(c e.1,c e.2),
      mem_filter.mpr ⟨mem_product.mpr ⟨ha _,ha _⟩,?_⟩,row_mem (between_self c g)⟩)
    by_contra! big
    exact (found_pair (hit _ big) ne).elim (missing sub a b) (missing sub b a)
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card bound).trans (card_union_le ..)))
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (saved_five s
    (build_ok _ _ _ _ ok) ha)) (pair_limit ..)

end Spanning.Prepare
