import OnlineReachabilityPreservers.TerminalNineDegree
import OnlineReachabilityPreservers.TerminalNineSplit
import OnlineReachabilityPreservers.TerminalNineBands
import OnlineReachabilityPreservers.NarrowBudgetMaximum

/-! Half exclusion through nine in the small path budget range.
All four bounds use the output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Finset RowBand Comparison AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p r : ℕ} {rows : Family n p}

def threshold (r : ℕ) := (2184534*r) * (40 * factor 5)
def loss (r : ℕ) := max (threshold r) (bandCost (3*(2184534*r)))

theorem high (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (hn : 0 < n) (hp : 0 < p) (hr : 0 < r) (few : p^3 ≤ n^2)
    (share : Sparse rows r) (rich : threshold r * n ≤ mass rows) :
    Clean n p 9 (mass rows) (bandCost (3*(2184534*r))) := by
  have fc : 0 < 40 * factor 5 := by decide
  have rc : 0 < 2184534*r := by positivity
  have dense : n ≤ mass rows :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos rc fc)).trans rich
  obtain ⟨size,A,kept,fit,sub,nd,valid,_,cap,keptMass⟩ := degree ss free hn dense share
  have top : (∑ i, (kept i).length) ≤ mass rows := by
    apply sum_le_sum
    intro i _
    simpa only [List.length_map] using (sub i).length_le
  have room : Fintype.card A ≤ n := by simpa only [Fintype.card_coe] using fit
  have thick : 40 * factor 5 * n ≤ ∑ i, (kept i).length := by
    apply Nat.le_of_mul_le_mul_left _ rc
    rw [← mul_assoc]
    exact rich.trans keptMass
  obtain ⟨q,hq,out,simple,ok,retained,under,len,deg⟩ :=
    fit_both nd (h:=5) valid hp (by decide) room few thick top cap
  have paid : mass rows ≤ 3*(2184534*r) * ∑ i, (out i).length := by
    rw [mul_comm 3,mul_assoc]
    exact keptMass.trans (Nat.mul_le_mul_left _ retained)
  obtain ⟨v,hv,l,hl,result,good⟩ := from_caps simple ok (hn.trans_le dense) paid under len deg
  exact ⟨v,hv.trans room,l,hl.trans hq,result,good⟩

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (hn : 0 < n) (hp : 0 < p) (hr : 0 < r) (few : p^3 ≤ n^2)
    (pos : 0 < mass rows) (share : Sparse rows r) : Clean n p 9 (mass rows) (loss r) := by
  by_cases rich : threshold r * n ≤ mass rows
  · obtain ⟨v,hv,l,hl,out,nd,ok,lo,hi,caps⟩ := high ss free hn hp hr few share rich
    exact ⟨v,hv,l,hl,out,nd,ok,lo.trans (Nat.mul_le_mul_right _ (le_max_right ..)),hi,caps⟩
  have pc : 0 < threshold r := Nat.mul_pos (by positivity) (by decide)
  have pay : mass rows ≤ loss r * max n p :=
    (le_of_not_ge rich).trans (Nat.mul_le_mul (le_max_left ..) (le_max_left ..))
  obtain ⟨v,hv,l,hl,out,nd,ok,lo,hi,caps⟩ :=
    Cascade.linear (k:=9) hn hp pos (pc.trans_le (le_max_left ..)) pay
  exact ⟨v,hv,l,hl,out,nd,ok.halfFree,lo,hi,caps⟩

theorem literal (valid : LiteralHalf 9 rows) (hn : 0 < n) (hp : 0 < p)
    (hr : 0 < r) (few : p^3 ≤ n^2) (dense : n ≤ mass rows) (share : Sparse rows r) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 9 out ∧
      mass rows ≤ (18*loss r)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=loss r) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp hr few (hn.trans_le dense) share)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.TerminalNine
