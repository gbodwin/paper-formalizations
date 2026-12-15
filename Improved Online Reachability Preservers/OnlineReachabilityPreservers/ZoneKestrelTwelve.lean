import OnlineReachabilityPreservers.ZoneKestrelLayer

/-! For either exclusion predicate, degrees and lengths may both reach
twelve times their respective means at any cutoff from two onwards. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem twelve (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (degrees : ∀ v, n*(hits rows v).card ≤ 12*mass rows)
    (lengths : ∀ i, p*(rows i).length ≤ 12*mass rows) : Clean half n p k (mass rows) := by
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
  obtain ⟨out,part,keep,deg,len⟩ := removeLayer ss hn hp (by omega) (by omega) degrees lengths
  exact (h.sub part).contradiction keep deg len

theorem twelveDistinct (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (degrees : ∀ v, n*(hits rows v).card ≤ 12*mass rows)
    (lengths : ∀ i, p*(rows i).length ≤ 12*mass rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      mass rows ≤ 8*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed rows distinct ne ss legal two hn hp dense
    (by decide) (fun long => twelve ss legal two hn hp dense long degrees lengths)

end OnlineReachabilityPreservers.Kestrel
