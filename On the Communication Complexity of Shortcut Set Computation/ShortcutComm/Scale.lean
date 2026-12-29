import ShortcutComm.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Integer choices for the bridge-system size bound. N and S will be
the (d+2)-nd root of n and the (d+1)-st root of the path budget. -/

namespace ShortcutComm.Grid
noncomputable section
variable {L r d : ℕ} {N S : ℝ}

theorem box_bound (hl : 1 ≤ L) (d r : ℕ) :
    volume d L r ≤ (4*(L*r))^(d+2) := by
  have he : d+1 ≤ 2^(d+1) := Nat.lt_two_pow_self.le
  have hb : 2^(d+1)*(d+1) ≤ 4^(d+2) := by
    apply le_trans (Nat.mul_le_mul_left _ he)
    rw [← mul_pow]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2*L * ((2*(L*r))^d * ((d+1)*(L*r^2))) := Nat.mul_le_mul_right _ (by omega)
    _ = (2^(d+1)*(d+1)) * (L*r)^(d+2) := by rw [mul_pow]; ring
    _ ≤ 4^(d+2) * (L*r)^(d+2) := Nat.mul_le_mul_right _ hb
    _ = _ := (mul_pow _ _ _).symm

theorem scales (hn : 8 ≤ N) (hs : N ≤ S) (hu : S ≤ N^2) :
    ∃ L r : ℕ, 1 ≤ L ∧ 1 ≤ r ∧ 4*((L:ℝ)*r) ≤ N ∧ N ≤ 8*((L:ℝ)*r) ∧
      (L:ℝ)*r^2 ≤ S ∧ S ≤ 64*((L:ℝ)*r^2) := by
  have hn0 : 0 < N := by linarith
  have hs0 : 0 < S := by linarith
  have h8 : 0 < 8*N := by positivity
  let r := ⌈S/(8*N)⌉₊
  have hr0 : S/(8*N) ≤ (r:ℝ) := Nat.le_ceil _
  have hr1 : (r:ℝ) < S/(8*N)+1 := Nat.ceil_lt_add_one (div_pos hs0 h8).le
  have hr : 0 < (r:ℝ) := lt_of_lt_of_le (div_pos hs0 h8) hr0
  have hr2 : S ≤ r * (8*N) := (div_le_iff₀ h8).mp hr0
  have hr3 : ((r:ℝ)-1)*(8*N) < S :=
    (lt_div_iff₀ h8).mp (by linarith)
  have hr4 : 4 * (r:ℝ) ≤ N := by
    apply le_of_mul_le_mul_left _ hn0
    nlinarith
  have hr5 : 0 < 4 * (r:ℝ) := by positivity
  let L := ⌊N/(4*r)⌋₊
  have hl : 1 ≤ L := Nat.floor_pos.mpr ((one_le_div hr5).mpr hr4)
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h1 := (le_div_iff₀ hr5).mp (show (L:ℝ) ≤ N/(4*r) from
    Nat.floor_le (div_pos hn0 hr5).le)
  have h2 := (div_lt_iff₀ hr5).mp (show N/(4*r) < (L:ℝ)+1 from Nat.lt_floor_add_one _)
  have h3 : N ≤ 8 * ((L:ℝ)*r) := by nlinarith
  refine ⟨L,r,hl,by exact_mod_cast hr,by linarith,h3,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right h1 hr.le]
  · linarith [mul_le_mul_of_nonneg_right h3 hr.le]

def factor (d : ℕ) := 2 * (64:ℝ)^(d+1)
def kappa (d : ℕ) := (factor d)⁻¹

theorem kappa_pos (d : ℕ) : 0 < kappa d := by unfold kappa factor; positivity

theorem factor_ge (d : ℕ) : 2 ≤ factor d := by
  have h : 1 ≤ (64:ℝ)^(d+1) := one_le_pow₀ (by norm_num)
  unfold factor
  linarith

theorem lower_size (hn : 8 ≤ N) (hs : N ≤ S)
    (h1 : N ≤ 8*((L:ℝ)*r)) (h2 : S ≤ 64*((L:ℝ)*r^2)) (d : ℕ) :
    N^2 * S^d ≤ 64^(d+1) * (((L:ℝ)*r^2)^(d+1) * (L+1)) := by
  have hn' : 0 ≤ N := by linarith
  have hs' : 0 ≤ S := by linarith
  calc
    _ ≤ (8*((L:ℝ)*r))^2 * (64*((L:ℝ)*r^2))^d :=
      mul_le_mul (pow_le_pow_left₀ hn' h1 _) (pow_le_pow_left₀ hs' h2 _)
        (pow_nonneg hs' _) (sq_nonneg _)
    _ = 64^(d+1) * (((L:ℝ)*r^2)^(d+1) * L) := by rw [mul_pow 64]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

end
end ShortcutComm.Grid
