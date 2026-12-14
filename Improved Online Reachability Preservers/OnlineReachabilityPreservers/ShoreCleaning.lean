import OnlineReachabilityPreservers.ShoreBudget

/-! The test can be applied on any linear restriction. Its width,
retention and admissible sizes all refer to the original input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p q r : ℕ} {rows : Family n p}

def price (q r : ℕ) := max 2 (fee q r) * RowBand.loss 6 1

def Test (rows : Family n p) (q r : ℕ) :=
  ∃ src : Family n p, (∀ i, (src i).Sublist (rows i)) ∧ Unique src ∧
    mass rows ≤ r * count src (mass rows/p) q

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (pos : 0 < mass rows)
    (test : p ≤ mass rows → Test rows q r) :
    Clean n p 6 (mass rows) (price q r) := by
  by_cases long : p ≤ mass rows
  · obtain ⟨src,sub,one,paid⟩ := test long
    have ok : HalfBridgeFree (Before src) 6 :=
      localOrderAdmissible_of_sublist (half:=true) ss sub free
    have upper : mass src ≤ mass rows := sum_le_sum fun i _ => (sub i).length_le
    exact (budget (fun i => (sub i).nodup (ss i)) ok one hp long upper hq paid).clean
      long pos (by decide) (by decide)
  have big : 0 < price q r := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass rows ≤ price q r * max n p :=
    (show mass rows ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem necessary (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (pos : 0 < mass rows)
    (fail : ¬ Clean n p 6 (mass rows) (price q r)) :
    p ≤ mass rows ∧
      ∀ src : Family n p, (∀ i, (src i).Sublist (rows i)) → Unique src →
        r * count src (mass rows/p) q < mass rows := by
  have no := mt (indexed ss free hn hp hq pos (r:=r)) fail
  unfold Test at no
  push Not at no
  exact no

theorem literal (valid : LiteralHalf 6 rows)
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (dense : n ≤ mass rows)
    (test : Test rows q r) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass rows ≤ (18*price q r)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=price q r) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp hq (hn.trans_le dense) (fun _ => test))
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Shore
