import Applications
namespace BH.Source
open Classical
noncomputable def wx (i : ℕ) : ℝ := if i=0 then 4 else if i=1 then 3 else 1
noncomputable def wy (i : ℕ) : ℝ := if i=0 then 1 else if i=1 then 3 else 4

theorem three_vectors : ConvexData 1 2 wx wy := by
  have cases (i : ℕ) (h : i < 1+2) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  constructor
  · intro i hi
    rcases cases i hi with rfl|rfl|rfl
    · exact ⟨⟨4,by norm_num [wv,wx]⟩,⟨1,by norm_num [wv,wy]⟩⟩
    · exact ⟨⟨3,by norm_num [wv,wx]⟩,⟨3,by norm_num [wv,wy]⟩⟩
    exact ⟨⟨1,by norm_num [wv,wx]⟩,⟨4,by norm_num [wv,wy]⟩⟩
  · intro i hi
    rcases cases i hi with rfl|rfl|rfl <;> norm_num [wx,wy]
  · intro i j ij hj
    rcases cases i (by omega) with rfl|rfl|rfl <;>
      rcases cases j hj with rfl|rfl|rfl <;> first | omega | norm_num [wx,wy]
  intro i j hi hj ne
  rcases cases i hi with rfl|rfl|rfl <;>
    rcases cases j hj with rfl|rfl|rfl <;> first | omega | norm_num [wx,wy]

theorem budget_log : 16 * (↑(3:ℕ):ℝ) * Real.log ↑(2^55:ℕ) ≤ ↑(3072:ℕ)+1 := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem shifted_test :
    ∃ w : Space 3072 ℝ, Packed (shifted 3072 3 w) 3072 (family4 40000 3 3) ∧
       (family4 40000 3 3).card = 140000 := by
  obtain ⟨w,_,_,pack⟩ := assemble4 40000 3 3072 3 (2^55) (by decide) (by decide) (by decide)
    (by decide) (by decide) budget_log
  exact ⟨w,pack,by rw [count4]⟩

theorem chord_test :
    ∃ w : ChSpace 3072 1, Packed (chordSteps 3072 1 wx wy w) 3072 (family5 (2^21) 1) ∧
       1000000000000 ≤ (family5 (2^21) 1).card := by
  obtain ⟨w,_,_,pack⟩ := assemble5 3072 1 (2^55) (2^21) (by decide) (by decide)
    wx wy 2 three_vectors (by decide) (by norm_num) (by decide) budget_log
  exact ⟨w,pack,by rw [count5]; decide⟩
end BH.Source
