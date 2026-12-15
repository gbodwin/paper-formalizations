import OnlineReachabilityPreservers.ZoneCitrineDense

/-! When the input mean length is below 128 the fifth-power test already implies the fourth-power test. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open WideBudget (Clean)
variable {M k : ℕ}

theorem short (hp : 0 < p) (small : M ≤ 128*p) (volume : 2^53*n^3*p^3 ≤ M^5) :
    2^24*n^3*p^2 ≤ M^4 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 128*p by omega)
  calc
    _ = 2^31*n^3*p^3 := by ring
    _ ≤ 2^53*n^3*p^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ M^5 := volume
    _ = M^4*M := by ring
    _ ≤ M^4*(128*p) := Nat.mul_le_mul_left _ small

theorem clean (ss : ∀ i, (rows i).Nodup) (large : 7 ≤ k)
    (ok : BridgeFree (Before rows) k) (hn : 0 < n) (hp : 0 < p)
    (tall : 16384*n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (volume : 2^53*n^3*p^3 ≤ (∑ i, (rows i).length)^5) :
    Clean false n p k (∑ i, (rows i).length) := by
  by_cases high : 128*p ≤ ∑ i, (rows i).length
  · have eq : k-5+5 = k := by omega
    have free : BridgeFree (Before rows) (k-5+5) := by rw [eq];exact ok
    have bound := dense ss free (by omega) hn hp tall high volume
    rw [eq] at bound
    obtain ⟨v,hv,q,hq,out,nd,good,le,ub,caps⟩ := bound
    exact ⟨v,hv,q,hq,out,nd,good,by omega,ub,caps⟩
  exact Beryl.clean ss (by omega) ok hn hp (by omega) long (short hp (le_of_not_ge high) volume)

def Region (n p : ℕ) := 2^192 * n^4 ≤ p^3

theorem tall (hn : 0 < n) (room : Region n p) : 16384*n ≤ p := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul (by decide : 16384^3 ≤ 2^192)
    (Nat.pow_le_pow_right hn (by decide : 3 ≤ 4))).trans room

theorem overlap (room : Region n p) : LiftedPowerRange n p M ∨ 2^53*n^3*p^3 ≤ M^5 := by
  by_cases large : 2^53*n^3*p^3 ≤ M^5
  · exact .inr large
  left
  refine ⟨3,by decide,?_⟩
  change M^20 ≤ 2^20*n^8*p^15
  calc
    M^20 = (M^5)^4 := by ring
    _ ≤ (2^53*n^3*p^3)^4 := Nat.pow_le_pow_left (le_of_not_ge large) _
    _ = (2^20*n^8*p^12)*(2^192*n^4) := by ring
    _ ≤ (2^20*n^8*p^12)*p^3 := Nat.mul_le_mul_left _ room
    _ = 2^20*n^8*p^15 := by ring

end OnlineReachabilityPreservers.Detour.Citrine
