import OnlineReachabilityPreservers.WideBudgetConvert

/-! Small multiples of the path threshold suffice for output averages.
Divide the target mass first, then take a box. This rescaling is legitimate
only when the means refer to the output. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
open Finset
variable {n p k h M D : ℕ}

theorem scaled_fourth (pos : 0 < D)
    (room : (10000*(h-1))^15*n^25 ≤ D^60*p^18)
    (small : M^4 ≤ 160000*(h-1)*n^3*p^2) :
    LiftedPowerRange n p (M/D) := by
  refine ⟨4,by decide,?_⟩
  change (M/D)^30 ≤ 2^30*n^10*p^24
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply le_of_mul_le_mul_left _ (pow_pos pos 60)
  calc
    _ = ((D*(M/D))^4)^15 := by ring
    _ ≤ (M^4)^15 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_div_le M D) _) _
    _ ≤ (160000*(h-1)*n^3*p^2)^15 := Nat.pow_le_pow_left small _
    _ = (2^60*n^20*p^30)*((10000*(h-1))^15*n^25) := by ring
    _ ≤ (2^60*n^20*p^30)*(D^60*p^18) := Nat.mul_le_mul_left _ room
    _ = D^60*(2^30*n^10*p^24)^2 := by ring

def cost (D : ℕ) := 2*D*(294*25600)

theorem scaled (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : HalfBridgeFree (SourceAudit.BeforeIn rows) (h+4)) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < ∑ i, (rows i).length)
    (big : 11*(h+6) ≤ D) (room : (10000*(h-1))^15*n^25 ≤ D^60*p^18) :
    RowBand.Clean n p (h+4) (∑ i, (rows i).length) (cost D) := by
  let M := ∑ i, (rows i).length
  have dp : 0 < D := by omega
  by_cases short : M ≤ 8*D*max n p
  · have bound := short.trans (Nat.mul_le_mul_right (max n p)
      (show 8*D ≤ cost D by unfold cost; omega))
    obtain ⟨v,hv,q,hq,out,nd,free,keep,cap,caps⟩ :=
      Cascade.linear (k:=h+4) hn hp positive (by unfold cost; positivity) bound
    exact ⟨v,hv,q,hq,out,nd,free.halfFree,keep,cap,caps⟩
  have fit (x : ℕ) (le : x ≤ max n p) : 8*x ≤ M/D := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_left (8*D) le).trans (le_of_not_ge short)
  have dn := fit n (le_max_left ..)
  have pp := fit p (le_max_right ..)
  by_cases high : 160000*(h-1)*n^3*p^2 ≤ M^4
  · have dense : 11*n*(h+6) ≤ M := by
      rw [mul_right_comm]
      exact (Nat.mul_le_mul big (by omega : n ≤ M/D)).trans (Nat.mul_div_le ..)
    have long : p ≤ M := (show p ≤ M/D by omega).trans (Nat.div_le_self ..)
    have clean : Clean true n p (h+4) M :=
      Detour.Interior.regularization_list_frozen_half_interior rows ss large ok hn hp dense long high
    obtain ⟨v,hv,q,hq,out,nd,free,keep,cap,caps⟩ := clean.output positive
    exact ⟨v,hv,q,hq,out,nd,free,keep.trans
      (Nat.mul_le_mul_right _ (show 294*25600 ≤ cost D by unfold cost; omega)),cap,caps⟩
  obtain ⟨v,hv,q,hq,out,_,valid,free,keep,cap,caps⟩ :=
    exists_frozen_full_all_of_lifted_power_range hn hp dn pp
      (scaled_fourth dp room (le_of_not_ge high))
  have clean : Clean true n p (h+4) (M/D) :=
    ⟨v,hv,q,hq,out,fun i => (valid i).2,
      (show BridgeFree (SourceAudit.BeforeIn out) (h+4) from fun j _ => free j).halfFree,
      by omega,cap,caps⟩
  obtain ⟨a,ha,b,hb,base,nd,ok',lo,hi,bounds⟩ := clean.output (by omega)
  refine ⟨a,ha,b,hb,base,nd,ok',?_,hi.trans (Nat.div_le_self ..),bounds⟩
  calc
    M ≤ D*(M/D+1) := (Nat.lt_mul_div_succ M dp).le
    _ ≤ D*(2*(M/D)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*D*(M/D) := by ring
    _ ≤ _ := by unfold cost; rw [mul_assoc (2*D)]; exact Nat.mul_le_mul_left _ lo

end OnlineReachabilityPreservers.WideBudget
