import Spanning.Reorder

namespace Spanning.Prepare
open Finset
variable {n L r : ℕ} {G : Graph (Vertex n)} {m : Mode}
  {A : Finset (Vertex n)} {w : Vertex n → Finset (Vertex n)}
  {es : List (Edge n)}

theorem layer_bound (s : Simple G) (t : Table G m)
    (valid : ∀ v, t.assigned v = true → t.c v ∈ A)
    (data : t.data = build G m t.c es)
    (sub : keptStream w t.assigned ⊆ es)
    (live : ∀ e ∈ es, t.assigned e.1 = true ∧ t.assigned e.2 = true)
    (hit : RowHit (targets G m t.c t.assigned L) L r w) :
    r*(t.output L).card ≤ r*(n+(boxes m A).card)+(boxes m A).card*L := by
  have cover : t.output L ⊆ t.data.edges ∪
      canonicalRows (targets G m t.c t.assigned L) (boxes m A) L r := by
    intro e he
    obtain ⟨g,accept⟩ := mem_filter.mp he
    by_cases mem : e ∈ t.data.edges
    · exact mem_union_left _ mem
    apply mem_union_right
    simp only [Table.accepts,Table.test,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,Bool.or_eq_false_iff,decide_eq_false_iff_not,mem,false_or] at accept
    obtain ⟨⟨⟨a,b⟩,lo⟩,ne,p,q⟩ := accept
    rw [data] at p q
    have eq := canonical s g
    have front := missing sub p q
    have back := missing sub q p
    rcases le_total (Color.deg G e.1) (Color.deg G e.2) with le|le
    · rw [min_eq_left le] at lo
      have z := off_cluster (.inl g) valid hit a b lo ne front back
      rwa [eq] at z
    · rw [min_eq_right le] at lo
      have z := off_cluster (.inr g) valid hit b a lo (Ne.symm ne) back front
      rwa [key_swap,eq] at z
  have d : t.data.dict ⊆ boxes m A := by
    rw [data]
    apply dict_subset _ _ _ _ _ (empty_subset _)
    exact fun e h => ⟨valid _ (live e h).1,valid _ (live e h).2⟩
  have count := t.ok.count.trans (Nat.add_le_add (spoke_count s _) (card_le_card d))
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le ..)))
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ count) (canonical_bound ..)

end Spanning.Prepare
