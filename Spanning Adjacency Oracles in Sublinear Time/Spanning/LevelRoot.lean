import Spanning.LevelBound

namespace Spanning.Levels
open Finset
variable {n k B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : K}

def selection (h : 1 ≤ r) : Bias K :=
  ⟨r⁻¹,inv_pos.mpr (zero_lt_one.trans_le h),inv_le_one_of_one_le₀ h⟩

theorem selected_enough (h : 1 ≤ r) {Z : ℕ} (le : r ≤ Z) :
    2 ≤ ((2*Z : ℕ) : K)*(selection h).p := by
  change _ ≤ _ * r⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (zero_lt_one.trans_le h)]
  push_cast
  linarith

theorem final_rate (h : 1 ≤ r) (e : r^(k+1) = n) :
    n*(selection h).p^k = r := by
  change (n:K)*(r⁻¹)^k = r
  rw [← e,pow_succ,inv_pow,mul_comm _ r,mul_assoc,mul_inv_cancel₀
    (pow_pos (zero_lt_one.trans_le h) k).ne',mul_one]

def quota (Z B j : ℕ) := 4*Z+j+2*Z*(B+j)

theorem rooted (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n) (bp : 0 < B)
    (h : 1 ≤ r) (e : r^(k+1) = n) {Z : ℕ} (round : r ≤ Z) :
    let j := Nat.clog 2 n * 100
    (random (selection h) I k B j).prob (fun a => ¬result I (quota Z B j) B a) ≤
      1/(n:K)^95 := by
  intro j
  refine le_trans (size_bound (selection h) I bp (selected_enough h round)
    (Nat.le_add_left ..) ((final_rate h e).le.trans round) (Nat.le_add_right ..))
    (round_error hn le)

end Spanning.Levels
