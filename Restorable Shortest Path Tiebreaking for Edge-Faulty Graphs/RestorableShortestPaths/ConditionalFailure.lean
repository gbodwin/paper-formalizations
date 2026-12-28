import RestorableShortestPaths.DelayTail

/-! # Combining a bad cover and a cover-dependent bad schedule -/

namespace RestorableShortestPaths.Schedule

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def failed (A : Finset X) (B : X → Finset Y) : Finset (X × Y) :=
  Finset.univ.filter (fun z => z.1 ∈ A ∨ z.2 ∈ B z.1)

theorem conditional_tail {n c : Nat} (hn : 2 ≤ n) (A : Finset X) (B : X → Finset Y)
    (ha : A.card*n^(c+1) ≤ Fintype.card X)
    (hb : ∀ x, x ∉ A → (B x).card*n^(c+1) ≤ Fintype.card Y) :
    (failed A B).card*n^c ≤ Fintype.card (X × Y) := by
  classical
  let good := Aᶜ
  have hs : failed A B ⊆ A ×ˢ Finset.univ ∪ good.biUnion (fun x => {x} ×ˢ B x) := by
    intro z hz
    rcases z with ⟨x,y⟩
    by_cases hx : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩)
    · have hy := (Finset.mem_filter.mp hz).2.resolve_left hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_compl.mpr hx,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,hy⟩⟩)
  have hh : (failed A B).card ≤ A.card*Fintype.card Y + ∑ x ∈ good, (B x).card := by
    apply (Finset.card_le_card hs).trans
    apply (Finset.card_union_le ..).trans
    rw [Finset.card_product,Finset.card_univ]
    apply Nat.add_le_add_left
    exact Finset.card_biUnion_le.trans (by simp)
  rw [Fintype.card_prod]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  calc
    _ = (failed A B).card*n^(c+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ (A.card*Fintype.card Y + ∑ x ∈ good, (B x).card)*n^(c+1) := Nat.mul_le_mul_right _ hh
    _ = (A.card*n^(c+1))*Fintype.card Y + ∑ x ∈ good, (B x).card*n^(c+1) := by
      rw [Nat.add_mul,Finset.sum_mul];ring
    _ ≤ Fintype.card X*Fintype.card Y + ∑ _ ∈ good, Fintype.card Y :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Finset.sum_le_sum (fun x hx => hb x (Finset.mem_compl.mp hx)))
    _ ≤ Fintype.card X*Fintype.card Y + Fintype.card X*Fintype.card Y := by
      simp only [Finset.sum_const,smul_eq_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ good.card_le_univ) _
    _ ≤ _ := by rw [← Nat.mul_two];exact Nat.mul_le_mul_left _ hn

end RestorableShortestPaths.Schedule
