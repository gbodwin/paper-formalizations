import OnlineReachabilityPreservers.ZoneKestrelCore

/-! Simultaneous degree and length tails suffice at the starting averages.
Either exclusion predicate is preserved through the same cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

def Tails (rows : Fin p → List (Fin n)) : Prop :=
  let M := mass rows
  32*(spill (hits rows) (3*(4*M/n)) + spill (SharedBins.marks rows) (3*(4*M/p))) ≤ M

theorem indexed (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (test : Tails rows) : Clean half n p k (mass rows) := by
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
  obtain ⟨out,part,deg,len,keep⟩ := clip ss (3*(4*mass rows/n)) (3*(4*mass rows/p))
  apply (h.sub part).contradiction _ deg len
  unfold Tails at test
  dsimp only at test
  omega

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : Tails rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      mass rows ≤ 8*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed rows distinct ne ss legal two hn hp dense
    (by decide) (fun long => indexed ss legal two hn hp dense long test)

end OnlineReachabilityPreservers.Kestrel
