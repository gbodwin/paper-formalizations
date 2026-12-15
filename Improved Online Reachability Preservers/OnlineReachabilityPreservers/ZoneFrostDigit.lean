import OnlineReachabilityPreservers.ZoneFrostGap

/-! Record small offsets with one flag. For a large offset, record the distance of its binary scale from the top. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
open RankSchedule (Digit)
variable {e h N D : ℕ}

def Match (x y L h e D c : ℕ) : Prop :=
  let W := L*2^e
  if c = 0 then y/W ≤ x/W+1 else
    let d := h+1-c-(e+D)
    y/W/2^D/2^d ≤ x/W/2^D/2^d+3 ∧ x/W/2^D/2^d < y/W/2^D/2^d

theorem encode_digit {x y : ℕ}
    (bound : Nat.log 2 (y/L-x/L) ≤ h)
    (hit : e ≤ Nat.log 2 (y/L-x/L) → h - Nat.log 2 (y/L-x/L) < N)
    (gap : e ≤ Nat.log 2 (y/L-x/L) → e+D ≤ Nat.log 2 (y/L-x/L)) :
    ∃ c : Digit N, Match x y L h e D c.1.val := by
  let a := x/L
  let b := y/L
  by_cases near : b-a < 2^e
  · have small : b/2^e ≤ a/2^e + 1 := by
      have ht := Nat.lt_mul_div_succ a (by positivity : 0 < 2^e)
      have le := Nat.div_mul_le_self b (2^e)
      by_contra! large
      have step := Nat.mul_le_mul_right (2^e) (show a/2^e+2 ≤ b/2^e by omega)
      rw [add_mul,mul_comm (2:ℕ)] at step
      rw [mul_add,mul_one,mul_comm (2^e)] at ht
      omega
    refine ⟨(0,0),?_⟩
    change y/(L*2^e) ≤ x/(L*2^e)+1
    rwa [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  let j := Nat.log 2 (b-a)
  have pos : b-a ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 2^e) (le_of_not_gt near))
  have ej : e ≤ j := Nat.le_log_of_pow_le (by decide) (le_of_not_gt near)
  have under : j ≤ h := bound
  have tiny : h-j < N := hit ej
  have lower : e + D ≤ j := gap ej
  have s : a + 2^j ≤ b := by have : 2^j ≤ b-a := Nat.pow_log_le_self 2 pos; omega
  have l : b < a + 2*2^j := by
    have : b-a < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b-a)
    rw [pow_succ,mul_comm] at this
    omega
  have shift (z : ℕ) : z/(L*2^e)/2^D/2^(j-(e+D)) = z/L/2^j := by
    rw [← Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul _ (2^e),← pow_add,
      Nat.div_div_eq_div_mul _ (2^(e+D)),← pow_add,Nat.add_sub_of_le lower]
  refine ⟨(⟨h+1-j,by omega⟩,0),?_⟩
  simp only [Match,ite_eq_right (show h+1-j ≠ 0 by omega),show h+1-(h+1-j) = j by omega,shift]
  change b/2^j ≤ a/2^j+3 ∧ a/2^j < b/2^j
  rcases gap_quotient (by positivity : 0 < 2^j) s l with one|two <;> omega

end OnlineReachabilityPreservers.RankMesh
