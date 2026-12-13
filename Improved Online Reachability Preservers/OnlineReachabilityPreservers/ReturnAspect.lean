import OnlineReachabilityPreservers.ReturnLog

/-! Below the wide-budget threshold a logarithmic dependence on the
scaling factor suffices. Use the unscaled box whenever the mass is small. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h r M : ℕ}

theorem box_of_ratio (pr : 0 < r) (aspect : n^25 ≤ r^60*p^18)
    (low : r^4*M^4 ≤ n^3*p^2) : LiftedPowerRange n p M := by
  refine ⟨4,by decide,?_⟩
  change M^30 ≤ 2^30*n^10*p^24
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply le_of_mul_le_mul_left _ (pow_pos pr 60)
  calc
    _ = (r^4*M^4)^15 := by ring
    _ ≤ (n^3*p^2)^15 := Nat.pow_le_pow_left low _
    _ = n^20*p^30*n^25 := by ring
    _ ≤ n^20*p^30*(r^60*p^18) := Nat.mul_le_mul_left _ aspect
    _ ≤ 2^60*(n^20*p^30*(r^60*p^18)) := Nat.le_mul_of_pos_left _ (by positivity)
    _ = _ := by ring

def aspectLoss (h r : ℕ) := logLoss h (6400*(h-1)*r^2)

theorem aspect_output (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (positive : 0 < ∑ i, (rows i).length) (pr : 0 < r) (aspect : n^25 ≤ r^60*p^18) :
    RowBand.Clean n p (h+4) (∑ i, (rows i).length) (aspectLoss h r) := by
  let M := ∑ i, (rows i).length
  have hp1 : 0 < h-1 := by omega
  have cost : 4*(294*25600) ≤ aspectLoss h r := logLoss_large ..
  rcases le_total (n^3*p^2) (r^4*M^4) with high|low
  · apply log_output rows ss free large positive (show 0 < 6400*(h-1)*r^2 by positivity)
    calc
      _ = 40960000*(h-1)*(n^3*p^2) := by ring
      _ ≤ 40960000*(h-1)*(r^4*M^4) := Nat.mul_le_mul_left _ high
      _ ≤ (h-1)*(40960000*(h-1)*(r^4*M^4)) := Nat.le_mul_of_pos_left _ hp1
      _ = (6400*(h-1)*r^2)^2*M^4 := by ring
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases short : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,freeOut,keep,cap,caps⟩ :=
      Cascade.linear (k:=h+4) hn hp positive (by omega : 0 < aspectLoss h r)
        (short.trans (Nat.mul_le_mul_right _ (by omega)))
    exact ⟨v,hv,q,hq,out,nd,freeOut.halfFree,keep,cap,caps⟩
  obtain ⟨v,hv,q,hq,out,_,valid,freeOut,lo,hi,bounds⟩ :=
    exists_frozen_full_all_of_lifted_power_range hn hp (by omega) (by omega)
      (box_of_ratio pr aspect low)
  have raw : WideBudget.Clean true n p (h+4) M :=
    ⟨v,hv,q,hq,out,fun j => (valid j).2,
      (show BridgeFree (Before out) (h+4) from fun j _ => freeOut j).halfFree,by omega,hi,bounds⟩
  obtain ⟨v,hv,q,hq,out,nd,allowed,keep,cap,caps⟩ := raw.output positive
  exact ⟨v,hv,q,hq,out,nd,allowed,keep.trans
    (Nat.mul_le_mul_right _ (show 294*25600 ≤ aspectLoss h r by omega)),cap,caps⟩

end OnlineReachabilityPreservers.Detour.Interior
