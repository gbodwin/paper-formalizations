import OnlineReachabilityPreservers.RungsPacking
import OnlineReachabilityPreservers.CrestBoundary

/-! What failure at a chosen denominator would require on every repair. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset Comparison Crest
local notation "Before" => SourceAudit.BeforeIn
variable {n p t : ℕ} {rows kept : Family n p}

structure Repair (rows kept : Family n p) : Prop where
  sub : ∀ i, (kept i).Sublist (rows i)
  one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y
  safe : ∀ P z B, ¬ SharedDeparture kept P z B

theorem repair (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6) :
    ∃ kept, Repair rows kept ∧ mass rows ≤ 10*mass kept := by
  obtain ⟨out,sub,_,_,one,pay,safe⟩ := exists_half_six_row_endpoint_repair rows ss ok
  exact ⟨out,⟨sub,one,safe⟩,(Nat.le_add_right _ _).trans pay⟩

def Obstructed (rows : Family n p) (t : ℕ) :=
  let M := mass rows
  ∀ kept, Repair rows kept →
    Packed kept M t ∧
    ∀ S ⊆ pieceIncidences kept univ, M ≤ 20*S.card → Trace kept (M/p) t t t S

theorem failure (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (ht : 0 < t)
    (bad : ¬ RowBand.Clean n p 6 (mass rows) (loss t)) : Obstructed rows t := by
  have big : max n p ≤ mass rows := by
    by_contra! small
    have pay : mass rows ≤ loss t * max n p := small.le.trans
      (Nat.le_mul_of_pos_left _ (show 0 < loss t by unfold loss; positivity))
    obtain ⟨v,hv,q,hq,out,simple,free,low,high,caps⟩ :=
      Cascade.linear (k := 6) hn hp pos (by unfold loss; positivity) pay
    exact bad ⟨v,hv,q,hq,out,simple,free.halfFree,low,high,caps⟩
  intro kept witness
  have nd (i) := (witness.sub i).nodup (ss i)
  have free : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) ss witness.sub ok
  have all := forced nd free witness.one witness.safe hn hp
    ((le_max_left ..).trans big) ((le_max_right ..).trans big)
    (sum_le_sum fun i _ => (witness.sub i).length_le) ht bad
  exact ⟨pack ht nd all,all⟩

theorem indexed (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (ht : 0 < t)
    (test : ¬ Obstructed rows t) : RowBand.Clean n p 6 (mass rows) (loss t) :=
  Classical.byContradiction fun bad => test (failure ss ok hn hp pos ht bad)

theorem literal (valid : LiteralHalf 6 rows) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (ht : 0 < t) (test : ¬ Obstructed rows t) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass rows ≤ (18*loss t)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=loss t) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp (hn.trans_le dense) ht test)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Rungs
