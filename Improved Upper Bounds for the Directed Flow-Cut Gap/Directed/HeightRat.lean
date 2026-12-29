import Directed.MakeSize

namespace Directed.Height
open Finset

def Small (b : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^b ∧ q.den ≤ 2^b
def bits (q : ℚ) := (max q.num.natAbs q.den).log2+1

theorem input (q : ℚ) : Small (bits q) q := by
  have h : max q.num.natAbs q.den < 2 ^ bits q := Nat.lt_log2_self
  exact max_le_iff.mp h.le

variable {b c : ℕ} {x y : ℚ}

theorem Small.mono (h : Small b x) (e : b ≤ c) : Small c x :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) e),h.2.trans (Nat.pow_le_pow_right (by decide) e)⟩

theorem zero (b : ℕ) : Small b 0 :=
  Small.mono (b:=0) (by unfold Small; decide) (Nat.zero_le b)
theorem one (b : ℕ) : Small b 1 :=
  Small.mono (b:=0) (by unfold Small; decide) (Nat.zero_le b)
theorem four : Small 2 4 := by unfold Small; decide

theorem Small.neg (h : Small b x) : Small b (-x) := by
  simpa only [Small,Rat.neg_num,Rat.neg_den,Int.natAbs_neg] using h

theorem Small.mul (h : Small b x) (k : Small c y) : Small (b+c) (x*y) := by
  unfold Small
  rw [Rat.num_mul,Rat.den_mul,pow_add]
  refine ⟨(Int.natAbs_ediv_le_natAbs ..).trans ?_,(Nat.div_le_self ..).trans (Nat.mul_le_mul h.2 k.2)⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul h.1 k.1

theorem Small.add (h : Small b x) (k : Small c y) : Small (b+c+1) (x+y) := by
  unfold Small
  rw [Rat.num_add,Rat.den_add,pow_succ,pow_add,mul_two]
  refine ⟨(Int.natAbs_ediv_le_natAbs ..).trans ((Int.natAbs_add_le ..).trans ?_),
    (Nat.div_le_self ..).trans ((Nat.mul_le_mul h.2 k.2).trans (Nat.le_add_right ..))⟩
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.mul_le_mul h.1 k.2) (by rw [mul_comm]; exact Nat.mul_le_mul h.2 k.1)

theorem Small.inv (h : Small b x) : Small b x⁻¹ := by
  unfold Small
  rw [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · have e : x.num.sign.natAbs ≤ 1 := by
      rw [Int.natAbs_sign]; split <;> decide
    exact (Nat.mul_le_mul e h.2).trans (by simp)
  split
  · exact Nat.one_le_pow _ _ (by decide)
  exact h.1

theorem Small.div (h : Small b x) (k : Small c y) : Small (b+c) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

theorem small_sum {J : Type} (S : Finset J) (f : J → ℚ)
    (h : ∀ j ∈ S, Small b (f j)) : Small (S.card*(b+1)) (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert j S hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj,Nat.succ_mul]
    exact ((h j (mem_insert_self ..)).add (ih (fun k hk => h k (mem_insert_of_mem hk)))).mono (by omega)

end Directed.Height
