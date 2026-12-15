import OnlineReachabilityPreservers.RungsLevels

/-! Charge a coarse class to the whole row and a fine class to a fraction of it. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L t j g : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}

theorem fits (pos : 0 < L) (hi : j ≤ ceiling rows L i) :
    L*2^j ≤ (rows i).length + L := by
  by_cases e : (rows i).length / L = 0
  · have z : j = 0 := by simpa [ceiling,e] using hi
    simp [z]
  rw [mul_comm]
  exact ((Nat.le_div_iff_mul_le pos).mp
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
      (Nat.pow_log_le_self 2 e))).trans (Nat.le_add_right ..)

theorem at_top (pos : 0 < L) {x : Fin n} :
    rowScoreLevel rows i (L*2^(ceiling rows L i)) x ≤ 1 := by
  let W := L*2^(ceiling rows L i)
  have pw : 0 < W := by unfold W; positivity
  have size : (rows i).length < 2*W := by
    have h := (Nat.div_lt_iff_lt_mul pos).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((rows i).length / L))
    rw [pow_succ] at h
    exact h.trans_eq (by unfold W ceiling; ring)
  have small : rowStartRank rows i (RowEarlyStart rows i x) / W < 2 :=
    (Nat.div_lt_iff_lt_mul pw).mpr
      (lt_of_le_of_lt (Finset.sup_le fun _ _ => List.idxOf_le_length) size)
  change rowScoreLevel rows i W x ≤ 1
  unfold rowScoreLevel
  split
  · exact Nat.zero_le _
  have eq : Nat.log 2 (rowStartRank rows i (RowEarlyStart rows i x) / W -
      rowStartRank rows i (RowArcStart rows i x) / W) = 0 :=
    Nat.log_of_lt (lt_of_le_of_lt (Nat.sub_le ..) small)
  rw [eq]

variable (simple : (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (pos : 0 < L)
include simple free unique safe pos

theorem coarse (hi : j ≤ ceiling rows L i) (k : ℕ) :
    ChargedRowPack rows i (L*2^j) (rowScoreClass rows i (L*2^j) k).card
      (4*((rows i).length+L)) := by
  let W := L*2^j
  obtain ⟨q,hq,parts,sub,disj,width,mass,arc,river⟩ :=
    halfSixRowPacking_of_score_class free unique safe simple
      (show 0 < W by unfold W; positivity) k 1
  refine ⟨q,?_,parts,sub,disj,width,by simpa [W] using mass,arc,river⟩
  have h := Nat.mul_le_mul_right W hq
  rw [mul_assoc,add_mul,one_mul] at h
  have := Nat.div_mul_le_self (rows i).length W
  have bound : W ≤ (rows i).length + L := fits pos hi
  change q*W ≤ _
  omega

theorem fine (ht : 0 < t) (lo : t ≤ g) (hi : g ≤ ceiling rows L i) :
    ChargedRowPack rows i L (rowScoreClass rows i L (g+1)).card
      (2*((rows i).length/t)) := by
  obtain ⟨q,hq,pieces,rest⟩ := halfSix_sparse_gap simple pos (by positivity : 0 < 2^g) _
    (rowScoreClass_succ_subset free unique safe i L g)
  refine ⟨q,?_,pieces,rest⟩
  have cost := Nat.mul_le_mul_right L hq
  rw [add_mul,add_mul,mul_assoc 2,one_mul] at cost
  have pay := Nat.div_mul_le_self (rowScoreClass rows i L (g+1)).card L
  have size : (rows i).length / L ≠ 0 := by
    intro z
    have := lo.trans hi
    simp [ceiling,z] at this
    omega
  have gap : t ≤ 2^g := lo.trans (Nat.lt_two_pow_self (n := g)).le
  have large : L ≤ (rows i).length/t := (Nat.le_div_iff_mul_le ht).mpr (by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp
      (gap.trans ((Nat.pow_le_pow_right (by decide) hi).trans (Nat.pow_log_le_self 2 size))))
  have small : (rows i).length/L/2^g*L ≤ (rows i).length/t := by
    rw [Nat.div_div_eq_div_mul]
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left L gap)).trans (Nat.div_mul_le_self ..)
  omega

end OnlineReachabilityPreservers.Rungs
