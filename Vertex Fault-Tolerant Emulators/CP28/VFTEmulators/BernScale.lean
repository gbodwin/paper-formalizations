import VFTEmulators.BernObstruction
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

def vertices (t : ℕ) := (t^2+1)^3
def family (t : ℕ) : Shape :=
  ⟨t^3,t,vertices t - (2*(t+1)+t^3)⟩
def rate (n d : ℕ) : ℝ := 12*d*Real.log n/n
def claim (n f : ℕ) : ℝ := 1 - 1/(n:ℝ)^(3*f)

variable {t : ℕ}
theorem dval (t : ℕ) : (family t).d = t*(t^2+1) := by
  change t^3+t = _;ring
theorem cube (t : ℕ) : (family t).d^3 = (family t).f * vertices t := by
  rw [dval,mul_pow];rfl
theorem strict (t : ℕ) : (family t).f^2 < vertices t := by
  change (t^3)^2 < (t^2+1)^3
  rw [← pow_mul,show 3*2=2*3 by decide,pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
theorem enough (ht : 2 ≤ t) : 2 ≤ (family t).d := by
  rw [dval];exact ht.trans (Nat.le_mul_of_pos_right t (by omega))
theorem fits (ht : 2 ≤ t) : Fintype.card (Pt (family t)) = vertices t := by
  rw [order]
  change 2*(t+1)+(t^3+(vertices t - (2*(t+1)+t^3))) = _
  rw [← add_assoc]
  apply Nat.add_sub_of_le
  have hp : 0 < t := by omega
  have h0 := Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  rw [pow_one] at h0
  have h1 : 4 ≤ t^3 := (show 4 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left ht 3)
  have h2 := strict t
  change (t^3)^2 < vertices t at h2
  nlinarith
theorem largeClaim (ht : 2 ≤ t) : 3/4 ≤ claim (vertices t) (family t).f := by
  have h := strict t
  have h1 : 4 ≤ (family t).f := (show 4 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left ht 3)
  have h2 : 4 ≤ (vertices t)^(3*(family t).f) := by
    have a : 4 ≤ vertices t := by nlinarith
    exact a.trans (Nat.le_self_pow (by omega) _)
  have h3 : (4:ℝ) ≤ (vertices t:ℝ)^(3*(family t).f) := by exact_mod_cast h2
  unfold claim
  have q := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) h3
  linarith
theorem expRatio {r : ℕ} (hr : 16 ≤ r) : 1728*r ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r h ih => rw [pow_succ];omega

end
end VFTEmulators.Bern
