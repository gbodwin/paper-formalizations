import OnlineReachabilityPreservers.TurnCleaning
import OnlineReachabilityPreservers.TerminalCutDegree

/-! Five-step entrances suffice on the small path side, at every half
cutoff from seven onward. The degree statement has no aspect restriction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair.Turn
open Finset Comparison Detour RowBand TerminalCut AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p w k h r : ℕ} {rows pool : Family n p}

def vertexCost (w r : ℕ) := 100*(r*((w+1)*20))

theorem degree (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (large : 7 ≤ k) (hn : 0 < n) (dense : n ≤ mass rows)
    (sub : ∀ i, (pool i).Sublist (rows i)) (share : mass rows ≤ r * mass pool)
    (recent : Recent rows pool 4 w) : UpperDegree rows k (vertexCost w r) := by
  obtain ⟨kept,inside,pay,safe⟩ := core ss free sub recent (l:=k-6) (by omega)
  let c := r*((w+1)*20)
  have retain : mass rows ≤ c*mass kept := by
    unfold c
    rw [mul_assoc]
    exact share.trans (Nat.mul_le_mul_left _ pay)
  refine upper_degree (C:=c * (4*(2+1)) * 5) hn dense (fun D pos => ?_) ?_
  · exact budgeted (t:=2) ss inside retain free safe (by omega) (by omega) le_rfl
      (by omega) (by omega) (by omega) pos
  unfold c vertexCost
  omega

def threshold (h w r : ℕ) := vertexCost w r * (40 * factor h)
def narrowCost (h w r : ℕ) :=
  max (threshold h w r) (TerminalNine.bandCost (3 * vertexCost w r))

theorem narrow (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (large : 3 ≤ h) (hn : 0 < n) (hp : 0 < p) (few : p^3 ≤ n^2)
    (pos : 0 < mass rows)
    (sub : ∀ i, (pool i).Sublist (rows i)) (share : mass rows ≤ r * mass pool)
    (recent : Recent rows pool 4 w) :
    Clean n p (h+4) (mass rows) (narrowCost h w r) := by
  have hr := Nat.pos_of_mul_pos_right (pos.trans_le share)
  have vc : 0 < vertexCost w r := by unfold vertexCost; positivity
  have fc : 0 < 40 * factor h := by unfold factor; positivity
  have positive : 0 < threshold h w r := Nat.mul_pos vc fc
  by_cases rich : threshold h w r * n ≤ mass rows
  case neg =>
    have pay : mass rows ≤ narrowCost h w r * max n p :=
      (le_of_not_ge rich).trans (Nat.mul_le_mul (le_max_left ..) (le_max_left ..))
    obtain ⟨v,hv,q,hq,out,nd,good,lo,hi,caps⟩ :=
      Cascade.linear (k:=h+4) hn hp pos (positive.trans_le (le_max_left ..)) pay
    exact ⟨v,hv,q,hq,out,nd,good.halfFree,lo,hi,caps⟩
  have dense : n ≤ mass rows := (Nat.le_mul_of_pos_left _ positive).trans rich
  obtain ⟨size,A,kept,fit,part,nd,valid,_,cap,keptMass⟩ :=
    degree ss free (by omega) hn dense sub share recent
  have top : (∑ i, (kept i).length) ≤ mass rows := by
    apply sum_le_sum
    intro i _
    simpa only [List.length_map] using (part i).length_le
  have room : Fintype.card A ≤ n := by simpa only [Fintype.card_coe] using fit
  have thick : 40 * factor h * n ≤ ∑ i, (kept i).length := by
    apply Nat.le_of_mul_le_mul_left _ vc
    rw [← mul_assoc]
    exact rich.trans keptMass
  obtain ⟨q,hq,out,simple,ok,retained,under,len,deg⟩ :=
    TerminalNine.fit_both nd (h:=h) valid hp (by omega) room few thick top cap
  have paid : mass rows ≤ 3*vertexCost w r * ∑ i, (out i).length := by
    rw [mul_comm 3,mul_assoc]
    exact keptMass.trans (Nat.mul_le_mul_left _ retained)
  obtain ⟨v,hv,l,hl,result,base,allowed,lo,hi,caps⟩ :=
    TerminalNine.from_caps simple ok pos paid under len deg
  exact ⟨v,hv.trans room,l,hl.trans hq,result,base,allowed,
    lo.trans (Nat.mul_le_mul_right _ (le_max_right ..)),hi,caps⟩

theorem narrow_literal (valid : LiteralHalf (h+4) rows) (large : 3 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (few : p^3 ≤ n^2) (dense : n ≤ mass rows)
    (sub : ∀ i, (pool i).Sublist (rows i)) (share : mass rows ≤ r * mass pool)
    (recent : Recent rows pool 4 w) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q, LiteralHalf (h+4) out ∧
      mass rows ≤ (18*narrowCost h w r)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out :=
  distinct valid (by omega) hn hp dense
    (narrow (fun i => (valid.2.1 i).2) valid.2.2 large hn hp few (hn.trans_le dense) sub share recent)

end OnlineReachabilityPreservers.WindowPair.Turn
