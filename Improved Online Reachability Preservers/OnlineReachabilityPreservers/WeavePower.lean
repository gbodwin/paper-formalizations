import OnlineReachabilityPreservers.WeaveTranspose
import OnlineReachabilityPreservers.ThirdBudgetComparison
import OnlineReachabilityPreservers.LiftedBoxPower

/-! Full-three extrema in both orientations dominate every regular
lifted-box rate, including the rate in the reverse orientation. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Weave
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ}

def Ceiling (n p M : ℕ) : Prop :=
  ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
    BridgeFree (Before rows) 3 → (∑ i, (rows i).length) ≤ M

theorem Ceiling.smaller (top : Ceiling n p M) {v q : ℕ} (fit : v ≤ n) (room : q ≤ p) :
    Ceiling v q M := by
  intro rows nd free
  simpa using scaled_rectangle_mass_bound (half := false) (k := 3) (a := 1) (b := 1)
    (by decide) (by decide) top (by simpa using fit) (by simpa using room) rows nd free

theorem Ceiling.both (top : Ceiling n p M)
    {v q : ℕ} (fit : v ≤ min n p) (room : q ≤ max n p)
    (rows : Fin q → List (Fin v)) (nd : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 7) :
    (∑ i, (rows i).length) ≤ 50*M := by
  rcases le_total n p with le | le
  · rw [max_eq_right le] at room
    have h := top.smaller (fit.trans (min_le_left ..)) room rows nd (fun _ h => free (by omega))
    omega
  rw [max_eq_left le] at room
  obtain ⟨out,ss,ok,lo⟩ := transpose rows nd free
  exact lo.trans (Nat.mul_le_mul_left _ (top.smaller room (fit.trans (min_le_right ..)) out ss ok))

theorem power (hn : 0 < n) (hp : 0 < p) (top : Ceiling n p M)
    (big : max n p ≤ M) {h : ℕ} (pos : 0 < h) :
    (min n p)^(2*h+2)*(max n p)^(h*(h+2)) ≤ (256*M)^((h+1)*(h+2)) := by
  have small := (min_le_left n p).trans (le_max_left n p)
  by_contra! high
  have room : LiftedPowerRange (min n p) (max n p) (512*M) := by
    refine ⟨h,pos,?_⟩
    rw [show 512*M = 2*(256*M) by ring,mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ high.le
  obtain ⟨v,vn,q,qp,out,_,nd,ok,low,_,_⟩ := exists_frozen_full_all_of_lifted_power_range
    (lt_min hn hp) (lt_of_lt_of_le hn (le_max_left ..)) (by omega) (by omega) room
  have le := top.both vn qp out (fun i => (nd i).2) (fun j _ => ok j)
  omega

theorem eighth (hn : 0 < n) (hp : 0 < p) (top : Ceiling n p M)
    (big : max n p ≤ M) :
    (max n p)^40*(min n p)^9 ≤ (256*M)^45 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm]
  exact power hn hp top big (by decide : 0 < 8)

end OnlineReachabilityPreservers.Weave
