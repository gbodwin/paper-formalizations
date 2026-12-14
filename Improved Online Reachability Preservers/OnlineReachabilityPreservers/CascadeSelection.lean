import OnlineReachabilityPreservers.CascadeQuota
/-! The selected paths can be any subfamily.
The budget and the target averages are always those of the full input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset SharedBins
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

theorem select (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : 8*p < mass rows)
    (I : Finset (Fin p)) (q : ℕ) (pos : 0 < q) (room : 2*(I.card*q) ≤ p)
    (share : 4*mass rows ≤ 9*capped rows I (q*(4*mass rows/p))) :
    Result n p k (mass rows) := by
  let chosen (i : I) := rows i.val
  have legal : BridgeFree (SourceAudit.BeforeIn chosen) k := by
    intro j limit
    exact ⟨fun b => (free limit).false
      (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))⟩
  apply quota chosen (fun i => ss i.val) legal hn hp dense long pos
  · rwa [Fintype.card_coe]
  · unfold capped chosen
    rw [I.sum_coe_sort (fun i => min (q*(4*mass rows/p)) (rows i).length)]
    exact share
  unfold chosen
  rw [I.sum_coe_sort (fun i => (rows i).length)]
  exact sum_le_sum_of_subset (subset_univ I)

def exceed {I : Type*} (x : I → ℕ) (A : Finset I) (D : ℕ) :=
  A.filter fun i => D < x i

theorem account {I : Type*} (x : I → ℕ) (A : Finset I) (D : ℕ) :
    (∑ i ∈ A, min D (x i)) + ∑ i ∈ exceed x A D, x i =
      (∑ i ∈ A, x i) + (exceed x A D).card*D := by
  have cnt : (exceed x A D).card*D = ∑ _ ∈ exceed x A D, D := by simp
  rw [cnt,exceed,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> omega

theorem tail (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : 8*p < mass rows)
    (failure : ¬ Result n p k (mass rows))
    (I : Finset (Fin p)) (q : ℕ) (pos : 0 < q) (room : 2*(I.card*q) ≤ p) :
    let D := q*(4*mass rows/p)
    let J := exceed (fun i => (rows i).length) I D
    9*((∑ i ∈ I, (rows i).length) + J.card*D) <
      4*mass rows + 9*(∑ i ∈ J, (rows i).length) := by
  have h := lt_of_not_ge fun e => failure (select ss free hn hp dense long I q pos room e)
  unfold capped at h
  dsimp only
  rw [← account (fun i => (rows i).length) I (q*(4*mass rows/p))]
  omega

end OnlineReachabilityPreservers.Cascade
