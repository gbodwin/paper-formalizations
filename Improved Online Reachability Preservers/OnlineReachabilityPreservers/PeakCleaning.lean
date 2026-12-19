import OnlineReachabilityPreservers.PeakArithmetic
import OnlineReachabilityPreservers.HalfSixCapacityTrim

/-! A sufficient fourth-power bound for output-average cleaning at six. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

open Comparison RowBand IncidenceSample
open scoped Sigma.Lex

def price : ℕ := 768000*(3*(4*63))

theorem indexed (nd : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (volume : n^3*p^2 ≤ (mass rows)^4) :
    Clean n p 6 (mass rows) price := by
  by_cases small : mass rows ≤ 256 * max n p
  · obtain ⟨v,hv,l,hl,out,ss,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos
      (by decide : 0 < price) (small.trans (Nat.mul_le_mul_right _ (by decide : 256 ≤ price)))
    exact ⟨v,hv,l,hl,out,ss,allowed.halfFree,low,high,caps⟩
  have dense : 256*n ≤ mass rows := by
    have := Nat.mul_le_mul_left 256 (le_max_left n p)
    omega
  have long : 256*p ≤ mass rows := by
    have := Nat.mul_le_mul_left 256 (le_max_right n p)
    omega
  let W := 10*mass rows/p
  have wide : mass rows/p ≤ W := Nat.div_le_div_right (by omega)
  obtain ⟨src,_,r,lists,ok,count,upper,loss⟩ :=
    split_any nd free ((Nat.div_pos (by omega : p ≤ mass rows) hp).trans_le wide)
  have miss : (missed src).card ≤ n^2 := by
    simpa [sq] using card_le_univ (missed src)
  have credit := estimate hp dense long volume miss rfl loss
  have room : Fintype.card (Slot src r)*W ≤ 63*(∑ j, (pieces src r j).length) := by
    have : p*W ≤ 10*mass rows := Nat.mul_div_le _ _
    rw [mul_assoc 2 p] at count
    omega
  exact halfSix_capacity_trim (pieces src r) (fun j => (lists j).1) ok hn hp
    (by omega) (by omega) wide (by decide : 0 < 63) room (fun j => (lists j).2.2) credit upper

theorem literal (valid : LiteralHalf 6 rows) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (volume : n^3*p^2 ≤ (mass rows)^4) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass rows ≤ (18*price)*mass out ∧ mass out ≤ mass rows ∧
      listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=price) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp (hn.trans_le dense) volume)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.PeakCount
