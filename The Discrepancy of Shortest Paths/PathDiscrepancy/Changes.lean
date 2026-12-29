import PathDiscrepancy.PathNets
import PathDiscrepancy.EntropyRule

namespace PathDiscrepancy.Entropy
open Finset Packing
variable {X : Type*} [DecidableEq X] {A D x y : Finset X} {c : X → Bool}

theorem decompose (D x y : Finset X) (c : X → Bool) :
    linearAnswer D x c = linearAnswer D (x \ y) c + linearAnswer D (x ∩ y) c := by
  rw [linearAnswer,linearAnswer,linearAnswer,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ y <;> simp [incidence,h]

theorem triangle (D x y : Finset X) (c : X → Bool) :
    (linearAnswer D x c).natAbs ≤ (linearAnswer D y c).natAbs +
      ((linearAnswer D (x \ y) c).natAbs + (linearAnswer D (y \ x) c).natAbs) := by
  have a := decompose D x y c
  have b := decompose D y x c
  rw [inter_comm y x] at b
  omega

theorem unit (D x : Finset X) (c : X → Bool) : (linearAnswer D x c).natAbs ≤ x.card := by
  rw [linearAnswer_eq]
  have bound (T : Finset X) : (∑ i ∈ T, sign (c i)).natAbs ≤ T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [sum_insert ha,card_insert_of_notMem ha]
      have e : (sign (c a)).natAbs = 1 := by cases c a <;> rfl
      omega
  exact (bound _).trans (card_le_card inter_subset_right)

theorem differences {M N : Finset (Finset X)} {r : ℕ}
    (sub : ∀ x ∈ M, x ⊆ A) (par : ∀ y ∈ N, y ⊆ A)
    (cover : ∀ x ∈ M, ∃ y ∈ insert ∅ N, Close x y r) :
    ∃ F : Finset (Finset X), F.card ≤ 2*M.card ∧ (∀ z ∈ F, z ⊆ A ∧ z.card ≤ r) ∧
      ∀ x ∈ M, ∃ y ∈ insert ∅ N, x \ y ∈ F ∧ y \ x ∈ F := by
  classical
  choose! f hf near using cover
  have incl (x : Finset X) (hx : x ∈ M) : f x ⊆ A := by
    rcases mem_insert.mp (hf x hx) with e|m
    · rw [e]; exact empty_subset _
    exact par _ m
  let L := M.image fun x => x \ f x
  let R := M.image fun x => f x \ x
  refine ⟨L ∪ R,(card_union_le _ _).trans ?_,?_,?_⟩
  · rw [two_mul]
    exact Nat.add_le_add card_image_le card_image_le
  · intro z hz
    rcases mem_union.mp hz with m|m
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact ⟨sdiff_subset.trans (sub _ hx),(near _ hx).1⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact ⟨sdiff_subset.trans (incl _ hx),(near _ hx).2⟩
  intro x hx
  exact ⟨_,hf _ hx,mem_union_left _ (mem_image_of_mem (fun x => x \ f x) hx),
    mem_union_right _ (mem_image_of_mem (fun x => f x \ x) hx)⟩

end PathDiscrepancy.Entropy
