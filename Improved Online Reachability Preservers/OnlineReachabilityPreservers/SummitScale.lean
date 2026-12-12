import OnlineReachabilityPreservers.SummitCount
import OnlineReachabilityPreservers.ForkScale

/-! Divide the degree and length budgets using integer floors.
The lower bounds pay for the choices discarded at each long return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Summit
open Finset Ledger Fork
local notation "Before" => SourceAudit.BeforeIn

theorem far_bound {n p h D : ℕ} {rows : Fin p → List (Fin n)}
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows (D+h+4)) (L : ℕ) :
    (far rows h D L).card * (L-h) * (D-h) * L * (D-h) ≤ 3*(n*p) := by
  classical
  exact long_count ss free rich _ (fun t => (mem_filter.mp t.property).2.1)
    (fun t => (mem_filter.mp t.property).2.2)

theorem room {p M h : ℕ} (hp : 0 < p) (long : 100*p*(2*h+1) ≤ M) :
    M ≤ 2*(100*p)*(M/(100*p)-h) := by
  let L := M/(100*p)
  have hi : 2*h+1 ≤ L := (Nat.le_div_iff_mul_le (by omega : 0 < 100*p)).mpr
    (by rw [mul_comm]; exact long)
  calc
    _ ≤ 100*p*(L+1) := (Nat.lt_mul_div_succ M (by omega : 0 < 100*p)).le
    _ ≤ 100*p*(2*(L-h)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold L; ring

theorem charge {n p M h B : ℕ} (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n*(2*h+1) ≤ M) (long : 100*p*(2*h+1) ≤ M)
    (volume : 100 * 3 * 200^4 * n^3 * p^3 ≤ M^5)
    (counted : B * (M/(100*p)-h) * (M/(100*n)-h) * (M/(100*p)) * (M/(100*n)-h)
      ≤ 3*(n*p)) : 100*B ≤ M := by
  let D := M/(100*n)
  let L := M/(100*p)
  have d : M ≤ 2*(100*n)*(D-h) := room hn dense
  have g : M ≤ 2*(100*p)*(L-h) := room hp long
  have l : M ≤ 2*(100*p)*L := g.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have pos : 0 < M := lt_of_lt_of_le (by positivity) long
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^4 by positivity)
  calc
    _ ≤ 100*B*((2*(100*n)*(D-h))^2*(2*(100*p)*(L-h)*(2*(100*p)*L))) := by
      rw [show M^4 = M^2*(M*M) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left d 2) (Nat.mul_le_mul g l))
    _ = 100*200^4*n^2*p^2*(B*(L-h)*(D-h)*L*(D-h)) := by ring
    _ ≤ 100*200^4*n^2*p^2*(3*(n*p)) := Nat.mul_le_mul_left _ counted
    _ = 100 * 3 * 200^4 * n^3 * p^3 := by ring
    _ ≤ M^5 := volume
    _ = _ := by ring

end OnlineReachabilityPreservers.Detour.Summit
