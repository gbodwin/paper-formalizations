import Spanning.Witness

namespace Spanning.Table
open Finset
variable {n L r : ℕ} {G : Graph (Vertex n)} {m : Mode}
  {A : Finset (Vertex n)} {w : Vertex n → Finset (Vertex n)}

def output (t : Table G m) (L : ℕ) :=
  G.filter fun e => t.accepts (Color.deg G) L e = true

theorem output_sub (s : Simple G) (t : Table G m)
    (valid : ∀ v, t.assigned v = true → t.c v ∈ A)
    (data : t.data = build G m t.c (keptStream w t.assigned))
    (hit : RowHit (targets G m t.c t.assigned L) L r w) :
    t.output L ⊆ t.data.edges ∪
      canonicalRows (targets G m t.c t.assigned L) (boxes m A) L r := by
  intro e h
  obtain ⟨g,accept⟩ := mem_filter.mp h
  by_cases mem : e ∈ t.data.edges
  · exact mem_union_left _ mem
  apply mem_union_right
  simp only [accepts,test,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,Bool.or_eq_false_iff,decide_eq_false_iff_not,mem,false_or] at accept
  obtain ⟨⟨⟨a,b⟩,deg⟩,ne,p,q⟩ := accept
  rw [data] at p q
  have eq := canonical s g
  rcases le_total (Color.deg G e.1) (Color.deg G e.2) with le|le
  · rw [min_eq_left le] at deg
    have z := off_cluster (.inl g) valid hit a b deg ne p q
    rwa [eq] at z
  · rw [min_eq_right le] at deg
    have z := off_cluster (.inr g) valid hit b a deg (Ne.symm ne) q p
    rwa [key_swap,eq] at z

theorem output_size (s : Simple G) (t : Table G m)
    (valid : ∀ v, t.assigned v = true → t.c v ∈ A)
    (data : t.data = build G m t.c (keptStream w t.assigned))
    (hit : RowHit (targets G m t.c t.assigned L) L r w) :
    r*(t.output L).card ≤ r*(n+(boxes m A).card)+(boxes m A).card*L := by
  have sub := output_sub s t valid data hit
  have d : t.data.dict ⊆ boxes m A := by rw [data]; exact boxed G m w valid
  have count := t.ok.count.trans (Nat.add_le_add (spoke_count s _) (card_le_card d))
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..)))
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ count) (canonical_bound ..)

end Spanning.Table
