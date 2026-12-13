import OnlineReachabilityPreservers.ShortFullCopies

/-! Charge every copy slot of each retained vertex, even an empty slot.
If this exceeds the vertex budget, enough mass remains to
use the quadratic degree trimming bound instead. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

variable {M T q s a : ℕ}

theorem score (hn : 0 < n) (hp : 0 < p) (tall : 8*n ≤ M)
    (fit : q ≤ p) (space : s ≤ n) (copies : 31*a ≤ 31*s + 8*n)
    (paid : 31*(10*M) ≤ 39*(10*T)+31*(40*(n-s)+n)) :
    (M:ℝ)/64 ≤ (T:ℝ) - (M:ℝ)/(4*(n:ℝ))*a - (M:ℝ)/(4*(p:ℝ))*q := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have bound : (M:ℝ)/(4*(p:ℝ))*q ≤ (M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(p:ℝ))*p := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fit) (by positivity)
    _ = _ := by field_simp
  have cost : (310:ℝ)*M ≤ 390*T + 1240*((n:ℝ)-s)+31*n := by
    have nat : 310*M ≤ 390*T+1240*(n-s)+31*n := by omega
    have real : (310:ℝ)*M ≤ 390*T+1240*(((n-s:ℕ):ℝ))+31*n := by exact_mod_cast nat
    rwa [Nat.cast_sub space] at real
  have cap : 31*(a:ℝ) ≤ 31*s+8*n := by exact_mod_cast copies
  have tall' : 8*(n:ℝ) ≤ M := by exact_mod_cast tall
  have pos : (0:ℝ) ≤ (n:ℝ)-s := sub_nonneg.mpr (Nat.cast_le.mpr space)
  refine le_trans ?_ (sub_le_sub_left bound ((T:ℝ)-(M:ℝ)/(4*(n:ℝ))*a))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left cost np.le,
    mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_left tall' pos,mul_le_mul_of_nonneg_left tall' np.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) M),
    mul_nonneg np.le (Nat.cast_nonneg (α := ℝ) M)]

theorem spare (tall : 8*n ≤ M) (copies : 31*a ≤ 31*s + 8*n)
    (paid : 31*(10*M) ≤ 39*(10*T)+31*(40*(n-s)+n)) (big : n < a) :
    (3/5:ℝ)*M ≤ T := by
  have e : 3*M ≤ 5*T := by omega
  have scaled : 3*(M:ℝ) ≤ 5*T := by exact_mod_cast e
  linarith

end OnlineReachabilityPreservers.ShortFull
