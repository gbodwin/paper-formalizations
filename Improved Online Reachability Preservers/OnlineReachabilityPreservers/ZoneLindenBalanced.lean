import OnlineReachabilityPreservers.ZoneLindenSkew

/-! It suffices that some optimum retains half of both averages, or that
its two fractions of ambient labels agree within a factor of four. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

def Balanced (rows : Fin p → List (Fin n)) : Prop :=
  ∃ (C : Finset (Fin n)) (B : Finset (Fin p)),
    0 < C.card ∧ 0 < B.card ∧ 0 < mass (box rows C B) ∧ Optimal rows C B ∧
    ((mass rows*C.card ≤ 2*(n*mass (box rows C B)) ∧
      mass rows*B.card ≤ 2*(p*mass (box rows C B))) ∨
     (p*C.card ≤ 4*(n*B.card) ∧ n*B.card ≤ 4*(p*C.card)))

theorem balancedIndexed (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (test : Balanced rows) : Clean half n p k (mass rows) := by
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
  obtain ⟨C,B,pc,pb,pm,opt,ok⟩ := test
  have bad := optimalSkew h pc pb pm opt
  dsimp only at bad
  omega

theorem balancedDistinct (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : Balanced rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      mass rows ≤ 8*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed rows distinct ne ss legal two hn hp dense
    (by decide) (fun long => balancedIndexed ss legal two hn hp dense long test)

end OnlineReachabilityPreservers.Linden
