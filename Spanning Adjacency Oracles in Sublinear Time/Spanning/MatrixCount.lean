import Spanning.TraceFix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Spanning.Lower
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem filter_sum (s : Finset X) (P : X → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by
  rw [← sum_filter]
  simp

open Classical in
theorem transport_count (W B G : X → Finset Y) (f : X → Y → X)
    (inv : ∀ x y, f (f x y) y = x) (b g : ℕ)
    (bc : ∀ x, (B x).card ≤ b) (gc : ∀ x, (G x).card ≤ g)
    (maps : ∀ x y, y ∈ W x → y ∉ B x → y ∈ G (f x y)) :
    ∑ x, (W x).card ≤ Fintype.card X * (b+g) := by
  let A := fun (x : X) (y : Y) => if y ∈ G x then 1 else (0:ℕ)
  have sw (y : Y) : ∑ x, A (f x y) y = ∑ x, A x y := by
    refine sum_bij' (fun x _ => f x y) (fun x _ => f x y)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun x _ => inv x y) (fun x _ => inv x y) (fun _ _ => rfl)
  have upper (x : X) : (W x).card ≤ (B x).card + ∑ y, A (f x y) y := by
    let U := univ.filter fun y => y ∈ G (f x y)
    have sub : W x ⊆ B x ∪ U := by
      intro y m
      by_cases e : y ∈ B x
      · exact mem_union_left _ e
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,maps x y m e⟩)
    apply (card_le_card sub).trans
    apply (card_union_le ..).trans
    rw [show U.card = ∑ y, A (f x y) y from filter_sum ..]
  have eq : (∑ x, ∑ y, A (f x y) y) = ∑ x, (G x).card := by
    rw [sum_comm]
    simp_rw [sw]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simpa only [filter_mem_eq_inter,univ_inter] using (filter_sum univ (fun y => y ∈ G x)).symm
  apply le_trans (sum_le_sum (fun x _ => upper x))
  rw [sum_add_distrib,eq,← sum_add_distrib]
  simpa using sum_le_sum (s := (univ : Finset X)) (fun x _ => Nat.add_le_add (bc x) (gc x))

end Spanning.Lower
