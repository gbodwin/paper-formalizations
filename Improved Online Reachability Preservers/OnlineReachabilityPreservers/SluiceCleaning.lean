import OnlineReachabilityPreservers.SluiceColor
import OnlineReachabilityPreservers.SluicePeel
import OnlineReachabilityPreservers.LocalFrozenLowMass

/-! A simultaneous cut test for the original averages in either bridge
mode, with arbitrary cyclic input and no change in cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Sluice
open Finset SharedBins
variable {n p k : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

def Fits (rows : Fin p → List (Fin n)) : Prop :=
  let M := mass rows
  ∃ (V : Finset (Fin n)) (I : Finset (Fin p)) (r q H : ℕ),
    0 < r ∧ 0 < q ∧ V.card*r ≤ n ∧ I.card*q ≤ p ∧
    5*fee n p M (V.card*r) (I.card*q) < 4*H ∧
    Test rows V I (r*(4*M/n)) (q*(4*M/p)) H

theorem clean (ss : ∀ j, (rows j).Nodup) (legal : localOrderAdmissible half k rows)
    (hn : 0 < n) (hp : 0 < p) (high : 8*max n p < mass rows) (test : Fits rows) :
    Result half n p k (mass rows) := by
  obtain ⟨V,I,r,q,H,pr,pq,vr,ir,pay,cuts⟩ := test
  have hd : 30 ≤ 4*mass rows/n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hl : 30 ≤ 4*mass rows/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  obtain ⟨mid,sub,size,off,none,left,right⟩ := trim rows V I ss cuts
  obtain ⟨cut,f,g,part,degree,len,low⟩ :=
    color mid (fun j => (sub j).nodup (ss j)) pr pq hd hl left right
  have inside (j) := (part j).trans (sub j)
  refine peel cut (fun j => (inside j).nodup (ss j))
    (localOrderAdmissible_of_sublist ss inside legal) f g hn hp (by omega) (by omega)
    vr ir ?_ ?_ degree len (by omega) (sum_le_sum fun j _ => (inside j).length_le)
  · intro x m
    apply subset_empty.mp
    refine Subset.trans ?_ (off x m).le
    intro j w
    have old : x ∈ SharedBins.marks cut j := mem_occurrences.mp w
    exact mem_occurrences.mpr (List.mem_toFinset.mpr
      ((part j).subset (List.mem_toFinset.mp old)))
  intro j m
  apply subset_empty.mp
  exact Subset.trans (fun _ w => List.mem_toFinset.mpr
    ((part j).subset (List.mem_toFinset.mp w))) (none j m).le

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
    exact ⟨v,hv,t,ht,out,nd,valid,lo,up,caps⟩
  exact clean ss legal hn hp high (test high)

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (test : 8*max n p < mass rows → Fits rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      mass rows ≤ 8*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed rows distinct ne ss legal two hn hp dense
    (by decide) (fun long => indexed ss legal two hn hp dense long test)

end OnlineReachabilityPreservers.Sluice
