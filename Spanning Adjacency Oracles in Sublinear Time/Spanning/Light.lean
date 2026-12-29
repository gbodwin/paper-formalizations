import Spanning.Stream
import Spanning.SpokeCost

namespace Spanning
open Finset
variable {n : ℕ} {G : Graph (Vertex n)} {c : Vertex n → Vertex n}
  {A : Finset (Vertex n)} {D r k : ℕ} {w : Vertex n → Finset (Vertex n)}

def light (G : Graph (Vertex n)) (c : Vertex n → Vertex n)
    (p : Vertex n × Vertex n) (D r : ℕ) : Graph (Vertex n) :=
  if r*(fiber G c p.1 p.2).card < D then
    (fiber G c p.1 p.2).image fun x => (p.1,x)
  else ∅

theorem light_bound (G : Graph (Vertex n)) (c : Vertex n → Vertex n)
    (A : Finset (Vertex n)) (D r : ℕ) :
    r * ((univ ×ˢ A).biUnion fun p => light G c p D r).card ≤ n*A.card*D := by
  have per : ∀ p ∈ univ ×ˢ A, r*(light G c p D r).card ≤ D := by
    intro p _
    unfold light
    split
    · rename_i a
      exact (Nat.mul_le_mul_left _ card_image_le).trans a.le
    · simp
  simpa only [card_product,card_univ,Fintype.card_fin] using finite_union _ _ per

theorem three_count (s : Simple G) (ok : w ∈ pool G k)
    (all : Covered G c) (ha : ∀ x, c x ∈ A) (hit : HeavyHit G c D r w) :
    let R := build G .three c (stream w)
    let stars := (build_ok G .three c (stream w) (stream_ok ok)).stars all
    r * (stars.query3 R.dict).card ≤ r*(n+n*A.card) + n*A.card*D := by
  intro R stars
  have sub : stars.query3 R.dict ⊆ R.edges ∪
      ((univ ×ˢ A).biUnion fun p => light G c p D r) := by
    intro e he
    obtain ⟨g,yes⟩ := mem_filter.mp he
    rcases yes with saved|⟨ne,absent,_⟩
    · exact mem_union_left _ saved
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨(e.1,c e.2),mem_product.mpr ⟨mem_univ _,ha _⟩,?_⟩
    rw [light,ite_eq_left (thin hit (x := e.1) (y := e.2) ne absent)]
    apply mem_image.mpr
    exact ⟨e.2,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl g⟩,rfl⟩,rfl⟩
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..)))
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (saved_three s
    (build_ok _ _ _ _ (stream_ok ok)) ha)) (light_bound ..)

end Spanning
