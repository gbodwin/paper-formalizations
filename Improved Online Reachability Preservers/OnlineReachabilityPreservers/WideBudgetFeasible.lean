import OnlineReachabilityPreservers.WideBudgetThreshold
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility

/-! Explicit unbounded sequences of feasible budgets at both exponents.
The distinct-path existence hypotheses hold even under all-size exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
open Finset
variable {mode : Bool} {k t : ℕ}

def factor (mode : Bool) (k : ℕ) := coefficient mode k + 1

theorem feasible (large : cutoff mode ≤ k) (scale : 4*factor mode k ≤ t) :
    let n := t^denominator mode
    let p := factor mode k*t^numerator mode
    0 < n ∧ 0 < p ∧ Region mode n p k ∧
      ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible mode k rows := by
  intro n p
  have f : 0 < factor mode k := Nat.succ_pos _
  have ht : 0 < t := by omega
  have b : denominator mode ≠ 0 := by cases mode <;> decide
  have upper : numerator mode + 1 ≤ denominator mode * 2 := by cases mode <;> decide
  refine ⟨pow_pos ht _,Nat.mul_pos f (pow_pos ht _),region large ?_,?_⟩
  · calc
      _ ≤ (factor mode k)^denominator mode * (t^denominator mode)^numerator mode :=
        Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_self_pow b _))
      _ = p^denominator mode := by unfold p; rw [mul_pow,← pow_mul,← pow_mul,mul_comm (denominator mode)]
  have cap : p ≤ n^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    calc
      p*4 = (4*factor mode k)*t^numerator mode := by unfold p; ring
      _ ≤ t*t^numerator mode := Nat.mul_le_mul_right _ scale
      _ = t^(numerator mode + 1) := by rw [pow_succ,mul_comm]
      _ ≤ t^(denominator mode*2) := Nat.pow_le_pow_right ht upper
      _ = n^2 := pow_mul ..
  obtain ⟨rows,d,v,free⟩ := (literal_full_all_feasible_iff (n:=n) (p:=p)).mpr (by omega)
  have ok : BridgeFree (SourceAudit.BeforeIn rows) k := fun j _ => free j
  exact ⟨rows,d,v,by cases mode; exact ok; exact ok.halfFree⟩

end OnlineReachabilityPreservers.WideBudget
