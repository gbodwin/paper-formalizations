import Spanning.Fair
import Spanning.Dice

namespace Spanning.Random
open Finset
variable {b m j : ℕ}

def score (b m j : ℕ) (f : ℕ → ℚ) (w : Fin j → Block b) :=
  match select m w with
  | none => 1
  | some a => f (number b a)

theorem score_split (b m j : ℕ) (f : ℕ → ℚ) :
    (∑ w, score b m j f w) = (timeout b m j).card +
      ∑ a ∈ valid b m, (out m j a).card * f (number b a) := by
  have disj : (valid b m : Set (Block b)).PairwiseDisjoint (out m j) := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun _ i k =>
      ne (Option.some.inj ((mem_filter.mp i).2.symm.trans (mem_filter.mp k).2))
  have eq : (valid b m).biUnion (out m j) =
      (univ : Finset (Fin j → Block b)).filter fun w => ¬select m w = none := by
    ext w
    rw [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨x,_,h⟩
      exact ⟨mem_univ _,by rw [(mem_filter.mp h).2]; simp⟩
    · rintro ⟨_,h⟩
      cases a : select m w with
      | none => exact (h a).elim
      | some x => exact ⟨x,select_some a,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  rw [← sum_filter_add_sum_filter_not (s := univ) (fun w => select m w = none),← eq,
    sum_biUnion disj]
  congr 1
  · change (∑ w ∈ timeout b m j, score b m j f w) = _
    rw [sum_congr (s₂ := timeout b m j) (g := fun _ => 1) rfl (by
      intro w h
      simp [score,(mem_filter.mp h).2])]
    simp
  · apply sum_congr rfl
    intro a _
    rw [sum_congr (s₂ := out m j a) (g := fun _ => f (number b a)) rfl (by
      intro w h
      simp [score,(mem_filter.mp h).2])]
    simp

theorem score_mass {x : Block b} (good : x ∈ valid b m) (le : m ≤ 2^b)
    (j : ℕ) (f : ℕ → ℚ) :
    (∑ w, score b m j f w) = (timeout b m j).card +
      (out m j x).card * ∑ i ∈ range m, f i := by
  rw [score_split,mul_sum]
  congr 1
  apply sum_bij (fun a _ => number b a)
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ h => number_inj b h
  · intro y h
    have l := mem_range.mp h
    obtain ⟨v,e⟩ := (code_bij b).surjective ⟨y,l.trans_le le⟩
    have eq : number b v = y := congrArg Fin.val e
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩
  · intro a h
    rw [out_card h good]

end Spanning.Random
