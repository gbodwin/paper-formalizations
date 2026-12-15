import OnlineReachabilityPreservers.FerryBundle

/-! A label crossing many cuts pays for each of them from its own interval. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator.Ferry
open Finset
variable {n p H : ℕ} {S T E : Finset (Point n p)}
  {u v : Label n p → ℕ} {f : Equiv.Perm (Label n p)} {W : Finset (Label n p)}

def loadAt (u v : Label n p → ℕ) (r : ℕ) :=
  ∑ i, if u i ≤ r ∧ r < v i then 1 else 0

theorem charge_all (plan : Assignment (Touch S) (Touch T) (Along E) H u v f W) :
    ∑ r ∈ range (H+1), loadAt u v r ≤ W.card * H := by
  unfold loadAt
  rw [sum_comm]
  apply le_trans _ plan.pay
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply le_trans _ (Nat.card_Ico (u i) (v i)).le
  exact card_le_card fun r m => mem_Ico.mpr (mem_filter.mp m).2

def delays {α : Type*} [Fintype α] (tag : α → Label n p)
    (u v : Label n p → ℕ) (r : ℕ) :=
  univ.filter fun i => u (tag i) ≤ r ∧ r < v (tag i)

theorem charge_one (M : ℕ) (u v : Label n p → ℕ) (r : ℕ) :
    toll M (delays Sum.inl u v r) (delays Sum.inr u v r) ≤
      loadAt u v r * (M/(min n p+1)) := by
  have count : loadAt u v r =
      (delays Sum.inl u v r).card + (delays Sum.inr u v r).card := by
    unfold loadAt delays
    rw [Fintype.sum_sum_type]
    simp only [card_filter]
  rw [count,toll,add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.div_le_div_left (by omega) (Nat.succ_pos _)))
    (Nat.mul_le_mul_left _ (Nat.div_le_div_left (by omega) (Nat.succ_pos _)))

end OnlineReachabilityPreservers.Comparison.Separator.Ferry
