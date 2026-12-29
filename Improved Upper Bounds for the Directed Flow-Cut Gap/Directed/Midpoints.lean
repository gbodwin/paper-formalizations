import Directed.Packing

namespace Directed.Witness
open Finset

private theorem tree (d a b : ℕ) (h : b ≤ a+2^d) :
    ∃ P : ℕ → Finset ℕ, (∀ x, (P x).card ≤ d+1) ∧
    ∀ x y, a ≤ x → x ≤ y → y < b → ∃ z ∈ P x, z ∈ P y ∧ x ≤ z ∧ z ≤ y := by
  induction d generalizing a b with
  | zero =>
    exact ⟨fun x => {x},by simp, fun x y hx hxy hy =>
      ⟨x,mem_singleton_self _,mem_singleton.mpr (by simp only [pow_zero] at h; omega),le_rfl,hxy⟩⟩
  | succ d ih =>
    rw [pow_succ] at h
    let m := a+2^d
    obtain ⟨P,hp,ep⟩ := ih a m le_rfl
    obtain ⟨Q,hq,eq⟩ := ih m b (by unfold m; omega)
    let C (x : ℕ) := insert m (if x < m then P x else Q x)
    refine ⟨C,?_,?_⟩
    · intro x
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      split
      · exact hp x
      · exact hq x
    · intro x y hx hxy hy
      by_cases hm : y < m
      · obtain ⟨z,hx',hy',h'⟩ := ep x y hx hxy hm
        exact ⟨z,mem_insert_of_mem (by simpa [hxy.trans_lt hm] using hx'),
          mem_insert_of_mem (by simpa [hm] using hy'),h'⟩
      by_cases h' : x < m
      · exact ⟨m,mem_insert_self _ _,mem_insert_self _ _,h'.le,le_of_not_gt hm⟩
      obtain ⟨z,hx',hy',hz⟩ := eq x y (le_of_not_gt h') hxy hy
      exact ⟨z,mem_insert_of_mem (by simpa [h'] using hx'),
        mem_insert_of_mem (by simpa [hm] using hy'),hz⟩

theorem centers {h d : ℕ} (hD : h ≤ 2^d) :
    ∃ P : Fin h → Finset (Fin h), (∀ x, (P x).card ≤ d+1) ∧
    ∀ x y, x ≤ y → ∃ z ∈ P x, z ∈ P y ∧ x ≤ z ∧ z ≤ y := by
  obtain ⟨P,hp,hm⟩ := tree d 0 h (by simpa)
  let Q (x : Fin h) := univ.filter (fun i : Fin h => i.val ∈ P x)
  refine ⟨Q,?_,?_⟩
  · intro x
    have he : (Q x).image Fin.val ⊆ P x := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    rw [← card_image_of_injective _ Fin.val_injective]
    exact (card_le_card he).trans (hp _)
  · intro x y hxy
    obtain ⟨z,hx,hy,h1,h2⟩ := hm x y (by omega) hxy y.isLt
    exact ⟨⟨z,h2.trans_lt y.isLt⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,
      mem_filter.mpr ⟨mem_univ _,hy⟩,h1,h2⟩
end Directed.Witness
