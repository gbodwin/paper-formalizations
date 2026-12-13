import OnlineReachabilityPreservers.TenMeanCharge

/-! Starting averages for full exclusion at arbitrary cutoff when at
most one fortieth of the mass exceeds ten times the mean length. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TenMean
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

def Result (n p k M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
    (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧ M ≤ 512*∑ i, (out i).length ∧
    (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out

theorem indexed (ss : ∀ i, (rows i).Nodup) (two : 2 ≤ k)
    (free : BridgeFree (Before rows) k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (tail : ThinTail (fun i => (rows i).length) (∑ i, (rows i).length)) :
    Result n p k (∑ i, (rows i).length) := by
  let M := ∑ i, (rows i).length
  by_cases small : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree two hn hp dense long small
    exact ⟨v,hv,q,hq,out,nd,ok,by omega,hi,caps⟩
  let d (i) := (rows i).length
  let B := active d M
  let kept (i : B) := (rows i.val).take (4*M/p)
  have lengths (i : B) : (kept i).length = min (4*M/p) (d i.val) := List.length_take
  have mass : (∑ i, (kept i).length) = ∑ i ∈ B, min (4*M/p) (d i) :=
    (sum_congr rfl (fun i _ => lengths i)).trans (B.sum_coe_sort (fun i => min (4*M/p) (d i)))
  have cap : (∑ i, (kept i).length) ≤ M := by
    rw [mass]
    exact (sum_le_sum fun i _ => min_le_right _ (d i)).trans (sum_le_sum_of_subset (subset_univ B))
  have fit : B.card ≤ p := (card_le_univ B).trans_eq (Fintype.card_fin p)
  have pay := credit hp (show 8*p ≤ M by omega) tail
  refine regularization_list_frozen_full_of_length_capped_subrows (retention:=512)
    rows ss free hn hp dense long (by decide) B kept (fun _ => List.take_sublist ..)
    (fun i => (lengths i).trans_le (min_le_left ..)) ?_
  apply margin (hn.trans_le dense) hp cap fit
  rw [mass]
  exact pay

theorem distinct (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (two : 2 ≤ k) (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (tail : ThinTail (fun i => (rows i).length) (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free two hn hp dense (by decide) (fun long => indexed ss two free hn hp dense long tail)

theorem bounded {d : Fin p → ℕ} (cap : ∀ i, p*d i ≤ 10*(∑ j, d j)) :
    ThinTail d (∑ j, d j) := by
  unfold ThinTail
  simp_rw [min_eq_right (cap _)]
  rw [← mul_sum]
  omega

end OnlineReachabilityPreservers.TenMean
