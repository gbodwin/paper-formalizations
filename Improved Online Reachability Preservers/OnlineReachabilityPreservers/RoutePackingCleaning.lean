import OnlineReachabilityPreservers.RoutePacking

/-! A sufficient test for the output-average assertion of Lemma 23 at
half cutoff six. Deleting a position removes its two sets of charges,
without changing any of the source paths used to calculate them. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p r W : ℕ} {paths src : Family n p}

def PackingTest (paths : Family n p) (r : ℕ) :=
  ∃ src : Family n p, (∀ i, (src i).Sublist (paths i)) ∧ Unique src ∧
    ∀ A ⊆ pieceIncidences src univ, Packed src (mass paths/p) A →
      mass paths ≤ r * (pieceIncidences src univ \ A).card

theorem Packed.charge_le {A : Finset (Fin p × Fin n)} (h : Packed src W A) (c : Fin n → ℕ) :
    ∑ t ∈ A, charge src W c t ≤ capacity src c := by
  unfold charge capacity
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter, ← mul_sum]
  apply Nat.mul_le_mul_left
  let S := A.filter (opening src W x)
  have sep : Set.PairwiseDisjoint (↑S) (tails src) := by
    intro t ht u hu ne
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨d,e⟩ := mem_filter.mp hu
    exact disjoint_left.mpr fun {z} i j => ne (h.forward_unique x z t u a d b e i j)
  have clear : Disjoint (direct src x) (S.biUnion (tails src)) := by
    refine disjoint_left.mpr fun {z} i j => ?_
    obtain ⟨t,ht,on⟩ := mem_biUnion.mp j
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact disjoint_left.mp (h.forward_clear x t a b) i on
  apply Nat.le_sub_of_add_le'
  rw [← card_biUnion sep,← card_union_of_disjoint clear]
  simpa using card_le_univ (direct src x ∪ S.biUnion (tails src))

/-- This test includes every choice of weights and threshold in the
one-sided test, at the very same r. -/
theorem WeightedTest.packing (test : WeightedTest paths r) : PackingTest paths r := by
  obtain ⟨src,part,one,c,T,pt,cost⟩ := test
  refine ⟨src,part,one,?_⟩
  intro A sub h
  let S := pieceIncidences src univ
  have bound := h.charge_le c
  have le : clipped src (mass paths/p) c T ≤ (S \ A).card*T + capacity src c := by
    unfold clipped
    rw [← sum_sdiff sub]
    apply Nat.add_le_add
    · simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=S \ A)
        (fun t _ => min_le_left T (charge src (mass paths/p) c t))
    exact (sum_le_sum fun t _ => min_le_right T (charge src (mass paths/p) c t)).trans bound
  have high := cost.trans (Nat.mul_le_mul_left r le)
  rw [mul_add,← mul_assoc] at high
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right high) pt

theorem packing_indexed (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass paths)
    (test : p ≤ mass paths → PackingTest paths r) :
    Clean n p 6 (mass paths) (Crest.price 6 (roleCost 4 r)) := by
  by_cases long : p ≤ mass paths
  · obtain ⟨src,sub,one,high⟩ := test long
    have ok : HalfBridgeFree (Before src) 6 :=
      localOrderAdmissible_of_sublist (half:=true) ss sub free
    have cap : mass src ≤ mass paths := sum_le_sum fun i _ => (sub i).length_le
    have flat : Flat n p 6 (mass paths) (Crest.fee (roleCost 4 r)) :=
      Classical.byContradiction fun fail => by
        obtain ⟨A,subA,okA,small⟩ := packed_remainder (fun i => (sub i).nodup (ss i))
          ok one hp long cap fail
        exact small.not_ge (high A subA okA)
    exact flat.clean long pos (by decide) (by decide)
  have big : 0 < Crest.price 6 (roleCost 4 r) := Nat.mul_pos (by omega) (RowBand.loss_pos ..)
  have pay : mass paths ≤ Crest.price 6 (roleCost 4 r) * max n p :=
    (show mass paths ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ big)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos big pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem packing_necessary (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass paths)
    (fail : ¬ Clean n p 6 (mass paths) (Crest.price 6 (roleCost 4 r))) :
    p ≤ mass paths ∧ ∀ src : Family n p, (∀ i, (src i).Sublist (paths i)) → Unique src →
      ∃ A ⊆ pieceIncidences src univ, Packed src (mass paths/p) A ∧
        r * (pieceIncidences src univ \ A).card < mass paths := by
  have no := mt (packing_indexed ss free hn hp pos (r:=r)) fail
  unfold PackingTest at no
  push Not at no
  exact no

theorem packing_literal (valid : LiteralHalf 6 paths) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass paths) (test : p ≤ mass paths → PackingTest paths r) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass paths ≤ (18*Crest.price 6 (roleCost 4 r))*mass out ∧ mass out ≤ mass paths ∧
      listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=Crest.price 6 (roleCost 4 r)) paths valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => packing_indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp (hn.trans_le dense)
        test)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Shore
