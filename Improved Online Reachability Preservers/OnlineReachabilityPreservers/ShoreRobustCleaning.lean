import OnlineReachabilityPreservers.ShoreRobustFlat
import OnlineReachabilityPreservers.CrestCleaning

/-! A conditional extraction test for half cutoff six. All paths use the
same bin width, which can be chosen after the input and the marking. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p b q h r : ℕ} {paths : Family n p}

def RobustTest (paths : Family n p) (b q h r : ℕ) :=
  ∃ src rows : Family n p, (∀ i, (src i).Sublist (paths i)) ∧ Unique src ∧
    (∀ i, (rows i).Sublist (src i)) ∧ ∃ g, 0 < g ∧ BinLabels src rows (mass paths/p) g b ∧
      mass paths ≤ r*weakMass src rows (mass paths/p) g q h

theorem robust_indexed (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0 < n) (hp : 0 < p) (pb : 0 < b) (pq : 0 < q) (pos : 0 < mass paths)
    (test : p ≤ mass paths → RobustTest paths b q h r) :
    Clean n p 6 (mass paths) (Crest.price 6 (robustCost b q h r)) := by
  by_cases long : p ≤ mass paths
  · obtain ⟨src,rows,sub,one,part,g,_,score,many⟩ := test long
    have ok : HalfBridgeFree (Before src) 6 :=
      localOrderAdmissible_of_sublist (half:=true) ss sub free
    have cap : mass src ≤ mass paths := sum_le_sum fun i _ => (sub i).length_le
    exact (robust_flat (fun i => (sub i).nodup (ss i)) ok one hp long cap part score pb pq many).clean
      long pos (by decide) (by decide)
  have big : 0 < Crest.price 6 (robustCost b q h r) := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass paths ≤ Crest.price 6 (robustCost b q h r) * max n p :=
    (show mass paths ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem robust_necessary (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0 < n) (hp : 0 < p) (pb : 0 < b) (pq : 0 < q) (pos : 0 < mass paths)
    (fail : ¬ Clean n p 6 (mass paths) (Crest.price 6 (robustCost b q h r))) :
    p ≤ mass paths ∧ ∀ src rows : Family n p, (∀ i, (src i).Sublist (paths i)) →
      Unique src → (∀ i, (rows i).Sublist (src i)) →
      ∀ g, 0 < g → BinLabels src rows (mass paths/p) g b →
        r*weakMass src rows (mass paths/p) g q h < mass paths := by
  have no := mt (robust_indexed ss free hn hp pb pq pos (r:=r)) fail
  unfold RobustTest at no
  push Not at no
  exact no

theorem robust_literal (valid : LiteralHalf 6 paths) (hn : 0 < n) (hp : 0 < p)
    (pb : 0 < b) (pq : 0 < q) (dense : n ≤ mass paths) (test : p ≤ mass paths → RobustTest paths b q h r) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass paths ≤ (18*Crest.price 6 (robustCost b q h r))*mass out ∧ mass out ≤ mass paths ∧
      listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=Crest.price 6 (robustCost b q h r)) paths valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => robust_indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp pb pq (hn.trans_le dense)
        test)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Shore
