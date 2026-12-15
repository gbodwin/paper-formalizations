import OnlineReachabilityPreservers.ZoneDunePlaces

/-! Pay the two lower cutoffs when the retained mass is below the threshold for unconditional degree trimming. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}

variable {q a : ℕ}

theorem score (hn : 0 < n) (hp : 0 < p) (fit : q ≤ p)
    (count : 7*a ≤ 7*s+n) (paid : Paid n s M T) (low : 1000*T < 535*M) :
    a ≤ n ∧ (M:ℝ)/64 ≤ (T:ℝ) - (M:ℝ)/(4*(n:ℝ))*a - (M:ℝ)/(4*(p:ℝ))*q := by
  rcases paid with ⟨lo,mid,hi⟩
  have few : 20*s < 17*n := by omega
  refine ⟨by omega,?_⟩
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have bound : (M:ℝ)/(4*(p:ℝ))*q ≤ (M:ℝ)/4 := calc
    _ ≤ (M:ℝ)/(4*(p:ℝ))*p := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fit) (by positivity)
    _ = _ := by field_simp
  refine le_trans ?_ (sub_le_sub_left bound ((T:ℝ)-(M:ℝ)/(4*(n:ℝ))*a))
  field_simp
  by_cases split : 3*n ≤ 5*s
  · have cost : 140*(a:ℝ) ≤ 139*(n:ℝ) := by
      exact_mod_cast (show 140*a ≤ 139*n by omega)
    have keep : 514*(M:ℝ) ≤ 1000*(T:ℝ) := by exact_mod_cast mid split
    nlinarith only [mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α:=ℝ) M),
      mul_le_mul_of_nonneg_right keep np.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) np.le]
  have cost : 35*(a:ℝ) ≤ 26*(n:ℝ) := by
    exact_mod_cast (show 35*a ≤ 26*n by omega)
  have keep : 464*(M:ℝ) ≤ 1000*(T:ℝ) := by exact_mod_cast lo
  nlinarith only [mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α:=ℝ) M),
    mul_le_mul_of_nonneg_right keep np.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) np.le]

end OnlineReachabilityPreservers.Detour.Dune
