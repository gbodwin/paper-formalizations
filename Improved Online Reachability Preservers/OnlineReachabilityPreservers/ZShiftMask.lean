import OnlineReachabilityPreservers.ZFixedResult

/-! In a row of copies, protect all positions in the first block
and the second half of every later block. The discarded positions
inject into the preceding protected positions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
open Finset
variable {W j l : ℕ}

def Safe (W j : ℕ) := j < W ∨ W/2 ≤ j%W

theorem shift (pos : 0 < W) (bad : ¬ Safe W j) :
    W/2 ≤ j ∧ Safe W (j-W/2) := by
  unfold Safe at *
  have low : W ≤ j := by omega
  have d := Nat.mod_add_div j W
  have a : 0 < j/W := Nat.div_pos low pos
  have eq : j-W/2 = (W-W/2+j%W) + W * (j/W-1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right W a
    omega
  refine ⟨by omega,Or.inr ?_⟩
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : W-W/2+j%W < W)]
  omega

open scoped Classical in
theorem count (pos : 0 < W) (l : ℕ) :
    l ≤ 2*((range l).filter (Safe W)).card := by
  classical
  have le : ((range l).filter (fun j => ¬ Safe W j)).card ≤ ((range l).filter (Safe W)).card := by
    apply card_le_card_of_injOn (fun j => j-W/2)
    · intro j m
      obtain ⟨a,b⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le ..) (mem_range.mp a)),
        (shift pos b).2⟩
    intro i mi j mj e
    have := (shift pos (mem_filter.mp mi).2).1
    have := (shift pos (mem_filter.mp mj).2).1
    change i-W/2 = j-W/2 at e
    omega
  have h := card_filter_add_card_filter_not (s := range l) (Safe W)
  rw [card_range] at h
  omega

theorem gap (pos : 0 < W) (mark : Safe W j) (prior : l/W < j/W) : l+W/2 < j := by
  have a := Nat.lt_mul_div_succ l pos
  have b : W*(l/W+1) ≤ W*(j/W) := Nat.mul_le_mul_left W prior
  have c := Nat.mod_add_div j W
  rcases mark with early|late
  · rw [Nat.div_eq_of_lt early] at prior
    exact (Nat.not_lt_zero _ prior).elim
  omega

end OnlineReachabilityPreservers.ShiftWidth
