import OnlineReachabilityPreservers.TurnSpacing
import OnlineReachabilityPreservers.HalfSixRepairOutputAverage
import OnlineReachabilityPreservers.DetourHalfOutput

/-! Constant loss at every cutoff at least five from three-step entrances.
There is no restriction on the relative path and vertex budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair.Turn
open Finset Comparison Detour RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p w k r : ℕ} {rows pool : Family n p}

def shortCost (w r : ℕ) := 392*(r*((w+1)*12))

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (large : 5 ≤ k) (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (sub : ∀ i, (pool i).Sublist (rows i)) (share : mass rows ≤ r * mass pool)
    (recent : Recent rows pool 2 w) : Clean n p k (mass rows) (shortCost w r) := by
  obtain ⟨kept,inside,pay,safe⟩ := core ss free sub recent (l:=k-4) (by omega)
  have retain : mass rows ≤ (r*((w+1)*12))*mass kept := by
    rw [mul_assoc]
    exact share.trans (Nat.mul_le_mul_left _ pay)
  have above : mass kept ≤ mass rows := sum_le_sum fun i _ => (inside i).length_le
  by_cases enough : max n p ≤ mass rows
  · have nd (i) := (inside i).nodup (ss i)
    have ok : HalfBridgeFree (Before kept) k :=
      localOrderAdmissible_of_sublist (half:=true) ss inside free
    exact regularization_list_output_average_of_retained_rectangle_splits (k:=k) kept nd true
      (half_rectangles nd ok (by omega) (by omega) safe)
      hn hp ((le_max_left ..).trans enough) ((le_max_right ..).trans enough) retain above
  have factor : 0 < shortCost w r := Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_right (pos.trans_le retain))
  obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ := Cascade.linear (k:=k) hn hp pos factor
    ((le_of_not_ge enough).trans (Nat.le_mul_of_pos_left _ factor))
  exact ⟨v,hv,q,hq,out,nd,ok.halfFree,lo,hi,caps⟩

theorem distinct {C : ℕ} (valid : LiteralHalf k rows) (large : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (proof : Clean n p k (mass rows) C) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q, LiteralHalf k out ∧
      mass rows ≤ (18*C)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,lo,hi,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=C) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 large hn hp dense (fun _ => proof)
  exact ⟨v,hv,q,hq,out,⟨inj,fun i => ⟨ne i,nd i⟩,ok⟩,lo,hi,caps⟩

theorem literal (valid : LiteralHalf k rows) (large : 5 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (sub : ∀ i, (pool i).Sublist (rows i)) (share : mass rows ≤ r * mass pool)
    (recent : Recent rows pool 2 w) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q, LiteralHalf k out ∧
      mass rows ≤ (18*shortCost w r)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out :=
  distinct valid (by omega) hn hp dense
    (indexed (fun i => (valid.2.1 i).2) valid.2.2 large hn hp (hn.trans_le dense) sub share recent)

end OnlineReachabilityPreservers.WindowPair.Turn
