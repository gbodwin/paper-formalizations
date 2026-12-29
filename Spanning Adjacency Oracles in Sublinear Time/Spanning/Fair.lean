import Spanning.Swap

namespace Spanning.Random
open Finset
variable {b m j : ℕ}

theorem split_tapes (b m j : ℕ) :
    (timeout b m j).card + ∑ x ∈ valid b m, (out m j x).card = (2^b)^j := by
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
  rw [← card_biUnion disj,eq,timeout,card_filter_add_card_filter_not]
  simp [Block]

/-- All integers below m occur equally often, with the remaining mass
charged to the timeout event. The condition uses j consecutive blocks of
b independent bits each, including b=0 for a singleton choice. -/
theorem fair_integer (p : 0 < m) (j : ℕ) :
    let b := Nat.clog 2 m
    2^j * (timeout b m j).card ≤ (2^b)^j ∧
    ∀ x < m, ∃! a : Block b, number b a = x ∧
      (timeout b m j).card + m*(out m j a).card = (2^b)^j := by
  intro b
  refine ⟨timeout_bound p j,?_⟩
  intro x h
  have le : m ≤ 2^b := Nat.le_pow_clog (by decide) m
  obtain ⟨a,e⟩ := (code_bij b).surjective ⟨x,h.trans_le le⟩
  have eq : number b a = x := congrArg Fin.val e
  refine ⟨a,⟨eq,?_⟩,fun c k => number_inj b (k.1.trans eq.symm)⟩
  have good : a ∈ valid b m := mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩
  have z := split_tapes b m j
  rw [sum_congr (s₂ := valid b m) (g := fun _ => (out m j a).card) rfl
    (fun _ t => out_card t good j),sum_const,valid_card le] at z
  simpa using z

end Spanning.Random
