import OnlineReachabilityPreservers.ZoneLindenCore

/-! A sufficient cut test. No constraining of the two support sizes separately. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem Small.mono {m l R : ℕ} (h : Small t m R) (le : m ≤ l) : Small t l R := by
  unfold Small at *
  omega

def Test (rows : Fin p → List (Fin n)) : Prop :=
  let M := mass rows
  ∃ (C : Finset (Fin n)) (B : Finset (Fin p)) (r q t H : ℕ),
    0 < r ∧ 0 < q ∧ 0 < H ∧ Small t (n*p*H) (fee M r q C B) ∧
      Sluice.Test rows C B (t*(r*(4*M/n))) (t*(q*(4*M/p))) H

theorem indexed (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (test : Test rows) : Clean half n p k (mass rows) := by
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
  obtain ⟨C,B,r,q,t,H,pr,pq,pos,small,cuts⟩ := test
  obtain ⟨out,part,lo,off,none,deg,len⟩ := Sluice.trim rows C B ss cuts
  exact contradiction (h.sub part) ⟨off,none⟩ pr pq (pos.trans_le lo)
    (small.mono (Nat.mul_le_mul_left (n*p) lo)) deg len

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : Test rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      mass rows ≤ 8*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed rows distinct ne ss legal two hn hp dense
    (by decide) (fun long => indexed ss legal two hn hp dense long test)

end OnlineReachabilityPreservers.Linden
