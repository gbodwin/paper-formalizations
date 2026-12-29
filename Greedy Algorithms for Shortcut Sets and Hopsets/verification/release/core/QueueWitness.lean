import BlockLaw

namespace ShortcutRAM.Queue
open GreedyShortcuts PathOutput PathFour PathBlocks ChainUnion

def emits (n m : ℕ) (e : Pair) :=
  adjacent m e ∨ (block n).run n ((block n).keep (0,m)) e

theorem emits_iff (n m : ℕ) (hm : m ≤ n) (e : Pair) :
    emits n m e ↔ e ∈ (generate m).output := by
  by_cases h : adjacent m e
  · obtain ⟨i,j⟩ := e
    have h' : i+1=j := h.1
    subst j
    exact iff_of_true (Or.inl h) (List.mem_toFinset.mp (generate_consecutive m i h.2))
  rw [emits,or_iff_right h,(block_law m n hm e h).root (0,m) (by simp) n
    (show m-1 ≤ n by omega)]
  by_cases z : m = 0
  · subst m
    simp only [generate,ite_true,Program.output_done,List.not_mem_nil,iff_false]
    intro bad
    have := path_forward _ _ _ bad
    dsimp at this;omega
  simp only [generate,ite_eq_right z,Program.output_localWork,(heightWithWork_spec m).1,chainGoal]

noncomputable def rate (n : ℕ) := 1+1130*(height n+1)
noncomputable def pathWitness (n m : ℕ) (hm : m ≤ n) : PathWitness m (rate n) :=
  witness m (rate n) (generate m).output.toFinset
    (fun _ he => generate_forward _ (List.mem_toFinset.mp he))
    (by
      by_cases z : m = 0
      · simp [z,generate]
      have le := Nat.mul_le_mul_left m (Nat.add_le_add_right
        (height_min (hm.trans (height_spec n))) 1)
      unfold rate
      nlinarith [generate_size m,show 1 ≤ m by omega])
    (fun _ _ hij hj => generate_route _ hij hj)

theorem witness_exact (n m : ℕ) (hm : m ≤ n) (i j : Fin m) :
    (i,j) ∈ (pathWitness n m hm).edges ↔ emits n m (i.val,j.val) := by
  rw [emits_iff _ _ hm]
  simp [pathWitness,witness,finEdges]
end ShortcutRAM.Queue
