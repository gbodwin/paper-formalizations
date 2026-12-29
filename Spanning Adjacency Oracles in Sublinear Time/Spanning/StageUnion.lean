import Spanning.StageFair

namespace Spanning.Stage
open Finset Multi Color Scan

open Classical in
theorem same_time {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ i, Fintype (X i)] (P : ∀ i, X i → Prop) {q : ℕ}
    (bound : ∀ i, q*(univ.filter fun x => ¬P i x).card ≤ Fintype.card (X i)) :
    q*(univ.filter fun x : ∀ i, X i => ¬∀ i, P i (x i)).card ≤
      Fintype.card J * Fintype.card (∀ i, X i) := by
  let B := fun i => univ.filter fun x => ¬P i x
  let S := fun i => Fintype.piFinset fun t => if t = i then B t else univ
  have incl : (univ.filter fun x : ∀ i, X i => ¬∀ i, P i (x i)) ⊆ univ.biUnion S := by
    intro x h
    obtain ⟨i,b⟩ := not_forall.mp (mem_filter.mp h).2
    refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro t
    by_cases e : t = i
    · subst t; rw [ite_eq_left rfl]; exact mem_filter.mpr ⟨mem_univ _,b⟩
    · rw [ite_eq_right e]; exact mem_univ _
  apply le_trans (Nat.mul_le_mul_left _ (card_le_card incl))
  rw [← card_univ]
  apply finite_union
  intro i hi
  rw [show (S i).card = (B i).card * ∏ t ∈ univ.erase i, Fintype.card (X t) by
    unfold S
    rw [Fintype.card_piFinset,← mul_prod_erase _ _ hi]
    simp only [ite_true]
    congr 1
    apply prod_congr rfl
    intro t ht
    rw [ite_eq_right (mem_erase.mp ht).1,card_univ]]
  rw [Fintype.card_pi,← mul_prod_erase _ _ hi,← mul_assoc]
  exact Nat.mul_le_mul_right _ (bound i)

end Spanning.Stage
