import OnlineReachabilityPreservers.SharedBinsBudget
import OnlineReachabilityPreservers.LocalFrozenLowMass

/-! A test using just the original lengths and degrees. The two supports
can be chosen independently. The exclusions and their cutoffs are unchanged. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {n p k : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

def Fits (rows : Fin p → List (Fin n)) : Prop :=
  let M := mass rows
  ∃ (V : Finset (Fin n)) (I : Finset (Fin p)) (r q : ℕ),
    0 < r ∧ 0 < q ∧ V.card*r ≤ n ∧ I.card*q ≤ p ∧
    16*M ≤ 9*(score (hits rows) V (r*(4*M/n)) + score (marks rows) I (q*(4*M/p)))

theorem clean (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (high : 8*max n p < mass rows) (test : Fits rows) :
    Result half n p k (mass rows) := by
  obtain ⟨V,I,r,q,pr,pq,vr,ir,pay⟩ := test
  have hd : 30 ≤ 4*mass rows/n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hl : 30 ≤ 4*mass rows/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  obtain ⟨cut,f,g,part,off,none,degree,len,lo⟩ := select rows ss V I pr pq hd hl pay
  exact budget cut (fun i => (part i).nodup (ss i))
    (localOrderAdmissible_of_sublist ss part legal) f g hn hp (by omega) (by omega)
    vr ir off none degree len lo (sum_le_sum fun i _ => (part i).length_le)

theorem indexed (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (test : 8*max n p < mass rows → Fits rows) : Result half n p k (mass rows) := by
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
    exact ⟨v,hv,t,ht,out,nd,valid,lo.trans (Nat.mul_le_mul_right _ (by decide)),up,caps⟩
  exact clean ss legal hn hp high (test high)

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : 8*max n p < mass rows → Fits rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      mass rows ≤ 10*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed rows distinct ne ss legal two hn hp dense
    (by decide) (fun long => indexed ss legal two hn hp dense long test)

end OnlineReachabilityPreservers.SharedBins
