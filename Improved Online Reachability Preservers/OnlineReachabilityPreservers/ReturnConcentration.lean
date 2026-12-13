import OnlineReachabilityPreservers.WideBudgetScaled
import OnlineReachabilityPreservers.PowerProjection
import OnlineReachabilityPreservers.SpreadCleaning

/-! Apply the fourth-power sufficient condition to any concentrated
part of the family. Otherwise the two-sided spread estimate applies. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p u v h M H C : ℕ}

def logLoss (h C : ℕ) := max (44*(h+6)) (spreadLoss C)

theorem logLoss_large (h C : ℕ) : 4*(294*25600) ≤ logLoss h C := by
  unfold logLoss spreadLoss
  omega

theorem density_restrict (nu : u ≤ n) (pv : v ≤ p)
    (tiny : C*v ≤ p ∨ C*u ≤ n)
    (share : M ≤ 4*H)
    (scale : 40960000*(h-1)*n^3*p^2 ≤ C^2*M^4) (pos : 0 < C) :
    160000*(h-1)*u^3*v^2 ≤ H^4 := by
  have shrink : C^2*(u^3*v^2) ≤ n^3*p^2 := by
    rcases tiny with small|small
    · rw [mul_left_comm,← mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left nu _) (Nat.pow_le_pow_left small _)
    rw [show C^2*(u^3*v^2) = ((C*u)^2*u)*v^2 by ring,
        show n^3 = n^2*n by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left small _) nu)
      (Nat.pow_le_pow_left pv _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^4*C^2 by positivity)
  calc
    _ = 40960000*(h-1)*(C^2*(u^3*v^2)) := by ring
    _ ≤ 40960000*(h-1)*(n^3*p^2) := Nat.mul_le_mul_left _ shrink
    _ = 40960000*(h-1)*n^3*p^2 := by ring
    _ ≤ C^2*M^4 := scale
    _ ≤ C^2*(4*H)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left share _)
    _ = _ := by ring

theorem concentrated (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (dense : 44*(h+6)*max n p ≤ ∑ i, (rows i).length)
    (scale : 40960000*(h-1)*n^3*p^2 ≤ C^2*(∑ i, (rows i).length)^4)
    (pos : 0 < C) (bad : ¬ IncidenceSpread rows C) :
    RowBand.Clean n p (h+4) (∑ i, (rows i).length) (4*(294*25600)) := by
  unfold IncidenceSpread at bad
  push Not at bad
  obtain ⟨T,sub,tiny,share⟩ := bad
  let u := (T.image Prod.snd).card
  let v := (T.image Prod.fst).card
  have nu : u ≤ n := by simpa using card_le_univ (T.image Prod.snd)
  have pv : v ≤ p := by simpa using card_le_univ (T.image Prod.fst)
  have nonempty : T.Nonempty := card_pos.mp (by omega)
  have hu : 0 < u := card_pos.mpr (nonempty.image _)
  have hv : 0 < v := card_pos.mpr (nonempty.image _)
  obtain ⟨cut,simple,ok,mass⟩ := power_restrict_incidences (half := true) (k := h+4) rows ss free T sub
  have enough := dense.trans share.le
  rw [mul_assoc 44] at enough
  have big : 11*(h+6)*max n p ≤ T.card := by rw [mul_assoc]; omega
  have tall : 11*u*(h+6) ≤ ∑ i, (cut i).length := by
    rw [mass,mul_right_comm]
    exact (Nat.mul_le_mul_left _ (nu.trans (le_max_left ..))).trans big
  have long : v ≤ ∑ i, (cut i).length := by
    rw [mass]
    exact (pv.trans (le_max_right ..)).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans big)
  have vol := density_restrict nu pv tiny share.le scale pos
  rw [← mass] at vol
  have cleaned : WideBudget.Clean true u v (h+4) (∑ i, (cut i).length) :=
    regularization_list_frozen_half_interior cut simple large ok hu hv tall long vol
  obtain ⟨a,ha,b,hb,out,nd,allowed,keep,cap,bounds⟩ := cleaned.output (hv.trans_le long)
  have high := card_le_card sub
  rw [pieceIncidences_card ss] at high
  rw [mass] at keep cap
  exact ⟨a,ha.trans nu,b,hb.trans pv,out,nd,allowed,by omega,cap.trans high,bounds⟩

end OnlineReachabilityPreservers.Detour.Interior
