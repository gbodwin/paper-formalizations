import OnlineReachabilityPreservers.ShoreWeighted
import OnlineReachabilityPreservers.CrestCleaning

/-! A numerical sufficient condition at half cutoff six. The loss is
independent of the weights and the clipping threshold. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p r : ℕ} {paths : Family n p}

def WeightedTest (paths : Family n p) (r : ℕ) :=
  ∃ src : Family n p, (∀ i, (src i).Sublist (paths i)) ∧ Unique src ∧
    ∃ (c : Fin n → ℕ) (T : ℕ), 0 < T ∧
      mass paths * T + r * capacity src c ≤ r * clipped src (mass paths/p) c T

theorem weighted_indexed (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass paths)
    (test : p ≤ mass paths → WeightedTest paths r) :
    Clean n p 6 (mass paths) (Crest.price 6 (roleCost 4 r)) := by
  by_cases long : p ≤ mass paths
  · obtain ⟨src,sub,one,c,T,pt,high⟩ := test long
    have ok : HalfBridgeFree (Before src) 6 :=
      localOrderAdmissible_of_sublist (half:=true) ss sub free
    have cap : mass src ≤ mass paths := sum_le_sum fun i _ => (sub i).length_le
    have flat : Flat n p 6 (mass paths) (Crest.fee (roleCost 4 r)) :=
      Classical.byContradiction fun fail => high.not_gt
        (clipped_bound (fun i => (sub i).nodup (ss i)) ok one hp long cap fail c pt)
    exact flat.clean long pos (by decide) (by decide)
  have big : 0 < Crest.price 6 (roleCost 4 r) := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass paths ≤ Crest.price 6 (roleCost 4 r) * max n p :=
    (show mass paths ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem weighted_necessary (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass paths)
    (fail : ¬ Clean n p 6 (mass paths) (Crest.price 6 (roleCost 4 r))) :
    p ≤ mass paths ∧ ∀ src : Family n p, (∀ i, (src i).Sublist (paths i)) → Unique src →
      ∀ (c : Fin n → ℕ) (T : ℕ), 0 < T →
        r * clipped src (mass paths/p) c T < mass paths * T + r * capacity src c := by
  have no := mt (weighted_indexed ss free hn hp pos (r:=r)) fail
  unfold WeightedTest at no
  push Not at no
  exact no

theorem weighted_literal (valid : LiteralHalf 6 paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass paths) (test : p ≤ mass paths → WeightedTest paths r) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass paths ≤ (18*Crest.price 6 (roleCost 4 r))*mass out ∧ mass out ≤ mass paths ∧
      listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=Crest.price 6 (roleCost 4 r)) paths valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => weighted_indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp (hn.trans_le dense)
        test)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Shore
