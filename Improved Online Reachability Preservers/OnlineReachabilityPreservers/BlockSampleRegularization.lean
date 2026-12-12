import OnlineReachabilityPreservers.BlockSampleGuard
import OnlineReachabilityPreservers.BlockSampleOutput
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! A grouped-return test for regularization at output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BlockSample
open Finset
variable {n p k r : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

def budget (half : Bool) (k r : ℕ) (rows : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (rows i).length
  let J := ListBlockIndex rows (M/p)
  let pieces := splitListPaths rows (M/p)
  ∃ (key : J → J) (bad : J × Fin n → Finset J),
    (∀ s ∈ pieceIncidences pieces univ, key s.1 ∉ bad s) ∧
    2*(∑ s ∈ pieceIncidences pieces univ, (bad s).card) ≤ r*M ∧
    Charges rows pieces Sigma.fst (radius half k) key bad

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : localOrderAdmissible half k rows)
    (mode : if half then k=6 else 7≤k) (hr : 0<r) (few : budget half k r rows)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (rows i).length) (long : p≤∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ loss half r*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let W := M/p
  have pos : 0<W := Nat.div_pos long hp
  have count := blockIndex_card_precise (fun i => (rows i).toFinset) pos
  have sizes : (∑ i, (rows i).toFinset.card) = M :=
    sum_congr rfl fun i _ => List.toFinset_card_of_nodup (ss i)
  have count' : Fintype.card (ListBlockIndex rows W) ≤ p+M/W := by
    simpa only [sizes,Fintype.card_fin] using count
  have room : Fintype.card (ListBlockIndex rows W)*W ≤ 3*M := by
    apply (Nat.mul_le_mul_right W count').trans
    rw [add_mul]
    have h : p*W ≤ M := Nat.mul_div_le M p
    have := Nat.div_mul_le_self M W
    omega
  obtain ⟨key,bad,apart,cost,hits⟩ := few
  exact sample_output (splitListPaths rows W) (fun i => List.filter_sublist.nodup (ss i.fst))
    key bad apart hr cost room (fun j => localPathBlock_length _ (ss j.fst) pos _) le_rfl
    (splitListPaths_size rows ss W) hn hp dense long (by intro h; simpa [h] using mode)
    (sampled_guard ss free mode hits)

theorem literal (distinct : Function.Injective rows) (valid : ∀ i, rows i≠[] ∧ (rows i).Nodup)
    (free : localOrderAdmissible half k rows) (mode : if half then k=6 else 7≤k)
    (hr : 0<r) (few : budget half k r rows) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ (18*loss half r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  have two : 2≤k := by split at mode <;> omega
  exact regularization_list_output_average_distinct_of_indexed_with_retention rows distinct
    (fun i => (valid i).1) (fun i => (valid i).2) free two hn hp dense
    (indexed (fun i => (valid i).2) free mode hr few hn hp dense)

end OnlineReachabilityPreservers.BlockSample
