import AllFour.Output
open Finset
namespace WA.Exec.Demand

/-- Number of nonnegative integers strictly below the real seventh root. -/
def seventh (n : ℕ) := #((range n).filter fun k => k^7 < n)

theorem seventh_min (n k : ℕ) : seventh n ≤ k ↔ n ≤ k^7 := by
  constructor
  · intro h
    by_contra! bad
    have sub : range (k+1) ⊆ (range n).filter (fun i => i^7 < n) := by
      intro i hi
      have le : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have p := Nat.le_self_pow (by decide : 7 ≠ 0) k
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.pow_le_pow_left le _).trans_lt bad⟩
    have := (card_le_card sub).trans h
    simp at this
  intro h
  have sub : (range n).filter (fun i => i^7 < n) ⊆ range k := by
    intro i hi
    apply mem_range.mpr
    exact Nat.lt_of_not_ge fun hki =>
      (Nat.not_lt.mpr (h.trans (Nat.pow_le_pow_left hki _))) (mem_filter.mp hi).2
  exact (card_le_card sub).trans (card_range _).le

theorem seventh_bounds (n : ℕ) : n ≤ (seventh n)^7 ∧ (seventh n)^7 ≤ 2^7*n := by
  obtain ⟨q,lo,hi⟩ := ceilRoot (n := n) (k := 7) (by decide)
  exact ⟨(seventh_min ..).mp le_rfl,(Nat.pow_le_pow_left ((seventh_min ..).mpr lo) 7).trans hi⟩

theorem seventh_pos {n : ℕ} (h : 0 < n) : 0 < seventh n := by
  have := (seventh_bounds n).1
  exact Nat.pos_of_ne_zero fun hz => by simp [hz] at this; omega

end WA.Exec.Demand
