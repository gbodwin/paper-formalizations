import OnlineReachabilityPreservers.WideBudgetMaximum
import OnlineReachabilityPreservers.ZoneBerylVolume

/-! Starting-average caps for arbitrary half and full inputs. Full cleaning is relative to the full input mass. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open WideBudget
variable {mode : Bool} {k M : ℕ}

theorem clean (ss : ∀ i, (rows i).Nodup) (large : 6 ≤ k)
    (ok : localOrderAdmissible mode k rows) (hn : 0 < n) (hp : 0 < p)
    (tall : 1024*n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (vol : 2^24*n^3*p^2 ≤ (∑ i, (rows i).length)^4) :
    Clean mode n p k (∑ i, (rows i).length) := by
  have free : HalfBridgeFree (Before rows) k := by
    cases mode
    · exact (show BridgeFree (Before rows) k from ok).halfFree
    exact ok
  have dense : n ≤ ∑ i, (rows i).length := by omega
  by_cases low : (∑ i, (rows i).length) ≤ 8*p
  · obtain ⟨v,hv,q,hq,out,nd,good,le,ub,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free (by omega) hn hp dense long (by omega)
    refine ⟨v,hv,q,hq,out,nd,?_,by omega,ub,caps⟩
    cases mode
    · exact good
    exact good.halfFree
  have eq : k-4+4 = k := by omega
  obtain ⟨out,c,keep⟩ := core_exists ss (h := k-4) (by omega)
    (by rw [eq];exact free) hn hp tall (by omega) vol
  cases mode
  · have safe : NoCycle out (k-5) :=
      fun _ _ _ _ step r nd off size => c.clean step r nd off (by omega)
    have back : k-5+5 = k := by omega
    have full : BridgeFree (Before rows) (k-5+5) := by rw [back];exact ok
    have result : Clean false n p (k-5+5) (∑ i, (rows i).length) :=
      frozen rows out ss (by omega) full hn hp dense long c.sub keep safe
    rwa [back] at result
  exact half_frozen rows out ss (by omega) (by omega) free hn hp dense long c.sub keep c.clean

set_option exponentiation.threshold 400

def Region (n p : ℕ) := 2^300*n^25 ≤ p^18

theorem tall (hn : 0 < n) (room : Region n p) : 1024*n ≤ p := by
  apply (Nat.pow_le_pow_iff_left (by decide : 18 ≠ 0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul (by decide : 1024^18 ≤ 2^300)
    (Nat.pow_le_pow_right hn (by decide : 18 ≤ 25))).trans room

theorem overlap (room : Region n p) : LiftedPowerRange n p M ∨ 2^24*n^3*p^2 ≤ M^4 := by
  by_cases high : 2^24*n^3*p^2 ≤ M^4
  · exact .inr high
  left
  refine ⟨4,by decide,?_⟩
  change M^30 ≤ 2^30*n^10*p^24
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (M^30)^2 = (M^4)^15 := by ring
    _ ≤ (2^24*n^3*p^2)^15 := Nat.pow_le_pow_left (le_of_not_ge high) _
    _ = (2^60*n^20*p^30)*(2^300*n^25) := by ring
    _ ≤ (2^60*n^20*p^30)*p^18 := Nat.mul_le_mul_left _ room
    _ = (2^30*n^10*p^24)^2 := by ring

end OnlineReachabilityPreservers.Detour.Beryl
