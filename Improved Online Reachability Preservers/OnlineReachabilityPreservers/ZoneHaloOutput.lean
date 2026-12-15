import OnlineReachabilityPreservers.ZoneHaloCap
import OnlineReachabilityPreservers.TailRatio
import OnlineReachabilityPreservers.TailAspect

/-! An unconditional square-root logarithmic loss at seven, using either budget or the actual total length. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open RowBand Comparison
variable {M r : ℕ}

/-- Only the final term depends on the ratio parameter. -/
def fixed := max (2*Tail.threshold 3)
  (max (294*25600) (max 2 (2*Tail.flatCost 3)*RowBand.loss 7 1))

def cost (r : ℕ) := max fixed (2*capped (2*(Tail.scale 3*r)))

theorem output (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 7)
    (positive : 0 < mass rows) (pr : 0 < r) (test : Tail.Fits n p (mass rows) r) :
    Clean n p 7 (mass rows) (cost r) := by
  by_cases low : mass rows ≤ 2*Tail.threshold 3*max n p
  · obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp (positive.trans_eq (pieceIncidences_card ss univ).symm)
    have base : 2*Tail.threshold 3 ≤ cost r := (le_max_left ..).trans (le_max_left ..)
    exact linear (Nat.zero_lt_of_lt z.isLt) (Nat.zero_lt_of_lt i.isLt) positive
      ((Nat.pos_of_mul_pos_right (positive.trans_le low)).trans_le base)
      (low.trans (Nat.mul_le_mul_right _ base))
  have long : p ≤ mass rows := (le_max_right n p).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 2*Tail.threshold 3 by unfold Tail.threshold;omega)).trans
      (le_of_not_ge low))
  rcases Tail.alternative (h:=3) rows ss free (by decide) positive pr test (lt_of_not_ge low)
    with ⟨v,hv,q,hq,out,nd,legal,share,high,short⟩ | flat
  · have pos := Nat.pos_of_mul_pos_left (positive.trans_le share)
    obtain ⟨w,hw,k,hk,part,s,f,lower,up,caps⟩ := cap nd legal pos short
    refine ⟨w,hw.trans hv,k,hk.trans hq,part,s,f,?_,up.trans high,caps⟩
    exact share.trans (((Nat.mul_le_mul_left _ lower).trans_eq (mul_assoc ..).symm).trans
      (Nat.mul_le_mul_right _ (le_max_right ..)))
  exact Tail.raise (flat.clean long positive (by decide) (by decide))
    ((le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..)))

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 7)
    (positive : 0 < mass rows) :
    Clean n p 7 (mass rows) (cost (Tail.factor n p (mass rows))) :=
  output ss free positive (Nat.succ_pos _) (Tail.factor_fits n p positive)

theorem aspect (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 7)
    (positive : 0 < mass rows) (pr : 0 < r) (near : Tail.Near n p r) :
    Clean n p 7 (mass rows) (cost (r^2)) := by
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp (positive.trans_eq (pieceIncidences_card ss univ).symm)
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases small : mass rows ≤ 8*max n p
  · have base : 8 ≤ cost (r^2) := (show 8 ≤ 2*Tail.threshold 3 by unfold Tail.threshold;omega).trans
      ((le_max_left ..).trans (le_max_left ..))
    exact linear hn hp positive ((by decide : 0 < 8).trans_le base)
      (small.trans (Nat.mul_le_mul_right _ base))
  rcases Tail.fit_or_box (show n ≤ mass rows by omega) pr near with fit|box
  · exact output ss free positive (by positivity) fit
  obtain ⟨v,hv,q,hq,out,_,valid,full,lo,hi,bounds⟩ :=
    exists_frozen_full_all_of_lifted_power_range hn hp (by omega) (by omega) box
  have raw : WideBudget.Clean true n p 7 (mass rows) :=
    ⟨v,hv,q,hq,out,fun j => (valid j).2,
      (show BridgeFree (Before out) 7 from fun j _ => full j).halfFree,by omega,hi,bounds⟩
  exact Tail.raise (raw.output positive)
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..)))

end OnlineReachabilityPreservers.SevenRanks
