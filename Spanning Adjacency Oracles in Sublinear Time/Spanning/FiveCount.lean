import Spanning.HeavyRows
import Spanning.ScanFive
import Spanning.SpokeCost

namespace Spanning
open Finset
variable {n : ℕ} {G : Graph (Vertex n)} {c : Vertex n → Vertex n}
  {A : Finset (Vertex n)} {D r k : ℕ} {w : Vertex n → Finset (Vertex n)}

theorem pair_limit (G : Graph (Vertex n)) (c : Vertex n → Vertex n)
    (A : Finset (Vertex n)) (D r : ℕ) :
    r*(thinRows (between G c) (A ×ˢ A) D r).card ≤ A.card^2*D := by
  simpa only [card_product,pow_two] using row_limit (between G c) (A ×ˢ A) D r

theorem five_count (s : Simple G) (ok : w ∈ pool G k)
    (all : Covered G c) (ha : ∀ x, c x ∈ A) (hit : RowHit (between G c) D r w) :
    let R := build G .five c (stream w)
    let stars := (build_ok G .five c (stream w) (stream_ok ok)).stars all
    r * (stars.query5 R.dict).card ≤ r*(n+A.card^2) + A.card^2*D := by
  intro R stars
  have sub : stars.query5 R.dict ⊆ R.edges ∪ thinRows (between G c) (A ×ˢ A) D r := by
    intro e he
    obtain ⟨g,yes⟩ := mem_filter.mp he
    rcases yes with saved|⟨ne,left,right⟩
    · exact mem_union_left _ saved
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨(c e.1,c e.2),mem_filter.mpr ⟨mem_product.mpr ⟨ha _,ha _⟩,?_⟩,
      row_mem (between_self c g)⟩
    by_contra! b
    exact (found_pair (hit _ b) ne).elim left right
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..)))
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (saved_five s
    (build_ok _ _ _ _ (stream_ok ok)) ha)) (pair_limit ..)

end Spanning
