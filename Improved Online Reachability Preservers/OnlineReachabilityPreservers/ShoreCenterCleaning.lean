import OnlineReachabilityPreservers.ShoreCenters

/-! The width and the retention are measured against the original
input even after two successive choices of sublists. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p g q r : ℕ} {paths : Family n p}

def CenterTest (paths : Family n p) (g q r : ℕ) :=
  ∃ src rows : Family n p, (∀ i, (src i).Sublist (paths i)) ∧ Unique src ∧
    (∀ i, (rows i).Sublist (src i)) ∧ ∃ f, Between src (mass paths/p) f ∧
      mass paths ≤ r*outside src rows (mass paths/p) g q f

theorem center_indexed (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0 < n) (hp : 0 < p) (pg : 0 < g) (pq : 0 < q) (pos : 0 < mass paths)
    (test : p ≤ mass paths → CenterTest paths g q r) :
    Clean n p 6 (mass paths) (Crest.price 6 (rate g q r)) := by
  by_cases long : p ≤ mass paths
  · obtain ⟨src,rows,sub,one,part,f,score,many⟩ := test long
    have ok : HalfBridgeFree (Before src) 6 :=
      localOrderAdmissible_of_sublist (half:=true) ss sub free
    have cap : mass src ≤ mass paths := sum_le_sum fun i _ => (sub i).length_le
    exact (outside_flat (fun i => (sub i).nodup (ss i)) ok one hp long cap part score pg pq many).clean
      long pos (by decide) (by decide)
  have big : 0 < Crest.price 6 (rate g q r) := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass paths ≤ Crest.price 6 (rate g q r) * max n p :=
    (show mass paths ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem center_necessary (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0 < n) (hp : 0 < p) (pg : 0 < g) (pq : 0 < q) (pos : 0 < mass paths)
    (fail : ¬ Clean n p 6 (mass paths) (Crest.price 6 (rate g q r))) :
    p ≤ mass paths ∧ ∀ src rows : Family n p, (∀ i, (src i).Sublist (paths i)) →
      Unique src → (∀ i, (rows i).Sublist (src i)) →
      ∀ f, Between src (mass paths/p) f →
        r*outside src rows (mass paths/p) g q f < mass paths := by
  have no := mt (center_indexed ss free hn hp pg pq pos (r:=r)) fail
  unfold CenterTest at no
  push Not at no
  exact no

theorem center_literal (valid : LiteralHalf 6 paths) (hn : 0 < n) (hp : 0 < p)
    (pg : 0 < g) (pq : 0 < q) (dense : n ≤ mass paths) (test : p ≤ mass paths → CenterTest paths g q r) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass paths ≤ (18*Crest.price 6 (rate g q r))*mass out ∧ mass out ≤ mass paths ∧
      listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=Crest.price 6 (rate g q r)) paths valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => center_indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp pg pq (hn.trans_le dense)
        test)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Shore
