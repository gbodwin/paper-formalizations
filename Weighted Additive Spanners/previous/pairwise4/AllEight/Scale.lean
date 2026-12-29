import AllTwo.Tape
open Finset
namespace WA.Exec.Eight

/-- Number of nonnegative integers strictly below the real cube root. -/
def cube (n : ℕ) := #((range n).filter fun k => k^3 < n)

theorem cube_min (n k : ℕ) : cube n ≤ k ↔ n ≤ k^3 := by
  constructor
  · intro h
    by_contra! bad
    have sub : range (k+1) ⊆ (range n).filter (fun i => i^3 < n) := by
      intro i hi
      have le : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have p := Nat.le_self_pow (by decide : 3 ≠ 0) k
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.pow_le_pow_left le _).trans_lt bad⟩
    have := (card_le_card sub).trans h
    simp at this
  intro h
  have sub : (range n).filter (fun i => i^3 < n) ⊆ range k := by
    intro i hi
    apply mem_range.mpr
    exact Nat.lt_of_not_ge fun hki =>
      (Nat.not_lt.mpr (h.trans (Nat.pow_le_pow_left hki _))) (mem_filter.mp hi).2
  exact (card_le_card sub).trans (card_range _).le

theorem cube_bounds (n : ℕ) : n ≤ (cube n)^3 ∧ (cube n)^3 ≤ 2^3*n := by
  obtain ⟨q,lo,hi⟩ := ceilRoot (n := n) (k := 3) (by decide)
  exact ⟨(cube_min ..).mp le_rfl,(Nat.pow_le_pow_left ((cube_min ..).mpr lo) 3).trans hi⟩

theorem cube_pos {n : ℕ} (h : 0 < n) : 0 < cube n := by
  have := (cube_bounds n).1
  exact Nat.pos_of_ne_zero fun hz => by simp [hz] at this; omega

theorem degree_le {s d : ℕ} (le : s ≤ d^2) : degree s ≤ d := by
  by_cases h : s = 0
  · simp [degree,h]
  rw [degree,ite_eq_right h]
  have u : Nat.sqrt (s-1)^2 ≤ s-1 := by simpa [sq] using Nat.sqrt_le (s-1)
  exact Nat.lt_of_not_ge fun hd => by have := Nat.pow_le_pow_left hd 2; omega

end WA.Exec.Eight
