import OnlineReachabilityPreservers.ZoneLindenScale

/-! A dense balanced selection of any positive size, with both means measured
on the selection, suffices for cleaning at the two original averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

def Dense (rows : Fin p → List (Fin n)) : Prop :=
  let M := mass rows
  ∃ (out : Fin p → List (Fin n)) (C : Finset (Fin n)) (B : Finset (Fin p)),
    (∀ i, (out i).Sublist (rows i)) ∧ On out C B ∧ 0 < mass out ∧
    0 < C.card ∧ 0 < B.card ∧
    16*(M*C.card) ≤ 13*(mass out*n) ∧ 16*(M*B.card) ≤ 13*(mass out*p) ∧
    (∀ v, (hits out v).card*C.card ≤ 6*mass out) ∧
    (∀ i, (SharedBins.marks out i).card*B.card ≤ 6*mass out)

theorem denseIndexed (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (test : Dense rows) : Clean half n p k (mass rows) := by
  rcases le_or_gt (mass rows) (8*max n p) with low|high
  · have free : HalfBridgeFree (SourceAudit.BeforeIn rows) k := by
      cases half
      · exact BridgeFree.halfFree legal
      exact legal
    obtain ⟨v,hv,t,ht,out,nd,ok,lo,up,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free two hn hp dense long low
    have valid : localOrderAdmissible half k out := by
      cases half
      · exact ok
      exact ok.halfFree
    exact ⟨v,hv,t,ht,out,nd,valid,lo,up,caps⟩
  by_contra fail
  have h : Failure half n p k (mass rows) rows :=
    ⟨ss,legal,le_rfl,hn,hp,by omega,by omega,fail⟩
  obtain ⟨out,C,B,part,s,pos,pc,pb,up,more,highV,highI⟩ := test
  obtain ⟨r,pr,paid,deg⟩ := scale _ hn pc h.dense up highV
  obtain ⟨q,pq,bill,len⟩ := scale _ hp pb h.long more highI
  refine contradiction (h.sub part) s pr pq pos (t:=4) ?_ deg len
  refine Or.inr (Or.inr ⟨rfl,?_⟩)
  unfold fee
  nlinarith only [Nat.mul_le_mul_left p paid, Nat.mul_le_mul_left n bill]

theorem denseDistinct (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : Dense rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      mass rows ≤ 8*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed rows distinct ne ss legal two hn hp dense
    (by decide) (fun long => denseIndexed ss legal two hn hp dense long test)

end OnlineReachabilityPreservers.Linden
