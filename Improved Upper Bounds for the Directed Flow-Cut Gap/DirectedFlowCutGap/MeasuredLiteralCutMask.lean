import DirectedFlowCutGap.StoredCorridorMaskBitDraw

/-! Charge the construction of the original-order mask for one selected cut. -/
namespace DirectedFlowCutGap.MeasuredLiteralCutMask

open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask toCut addEdge addEdgeBudget)
open EncodedRoundingInput (tabulate tabulate_get tabulate_bound arrayBound)

private def initial (n : ℕ) : Mask n × ℕ := tabulate (fun _ : Fin (n*n) => (false,0))

private theorem initial_value (n : ℕ) : (initial n).1 = StoredCorridorCutMask.empty n := by
  apply Vector.ext
  intro i fit
  simp only [initial, tabulate_get _ ⟨i,fit⟩, StoredCorridorCutMask.empty, Vector.getElem_replicate]

private def addAll {n : ℕ} : List (Edge n) → Mask n → Mask n × ℕ
  | [], mask => (mask,1)
  | e::rest, mask =>
    let inserted := addEdge mask e
    let result := addAll rest inserted.1
    (result.1, inserted.2 + result.2 + 3)

private theorem addAll_value {n : ℕ} (edges : List (Edge n)) (mask : Mask n) :
    toCut (addAll edges mask).1 = edges.toFinset ∪ toCut mask := by
  induction edges generalizing mask with
  | nil => simp [addAll]
  | cons e rest ih =>
    simp only [addAll, ih, StoredCorridorCutMask.addEdge_cut, List.toFinset_cons]
    ext edge
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

private theorem addAll_paid {n : ℕ} (edges : List (Edge n)) (mask : Mask n) :
    (addAll edges mask).2 ≤ edges.length * (addEdgeBudget n + 3) + 1 := by
  induction edges generalizing mask with
  | nil => simp [addAll]
  | cons e rest ih =>
    have one := StoredCorridorCutMask.addEdge_paid mask e
    have later := ih (addEdge mask e).1
    simp only [addAll, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Enumerate original pairs before inserting the selected arcs. The ledger
charges each membership query as a primitive. -/
def encode {n : ℕ} (cut : Finset (Edge n)) : Mask n × ℕ :=
  let start := initial n
  let pairs := RetainedTapeInput.allPairs n
  let edges := pairs.filter (fun e => decide (e ∈ cut))
  let result := addAll edges start.1
  (result.1, start.2 + result.2 + 3*pairs.length + 3)

theorem cut_injective {n : ℕ} {left right : Mask n} (equal : toCut left = toCut right) : left = right := by
  apply Vector.ext
  intro index fits
  let edge := (finProdFinEquiv : Edge n ≃ Fin (n*n)).symm ⟨index,fits⟩
  have member : edge ∈ toCut left ↔ edge ∈ toCut right := by rw [equal]
  have cell := Bool.eq_iff_iff.mpr ((StoredCorridorCutMask.mem_toCut left edge).symm.trans
    (member.trans (StoredCorridorCutMask.mem_toCut right edge)))
  simpa only [StoredCorridorCutMask.read, EncodedArrayStorage.readCallback, edge,
    Equiv.apply_symm_apply] using cell

theorem encode_value {n : ℕ} (cut : Finset (Edge n)) :
    (encode cut).1 = StoredCorridorMaskBitDraw.encodeCut cut := by
  apply cut_injective
  simp only [encode, addAll_value, initial_value, StoredCorridorCutMask.empty_cut,
    Finset.union_empty, StoredCorridorMaskBitDraw.encodeCut_value]
  ext edge
  simp only [List.mem_toFinset, List.mem_filter, RetainedTapeInput.mem_allPairs, true_and, decide_eq_true_eq]

def budget (n : ℕ) : ℕ := arrayBound (n*n) + n*n*(addEdgeBudget n + 3) + 1 + 3*(n*n) + 3

theorem encode_paid {n : ℕ} (cut : Finset (Edge n)) : (encode cut).2 ≤ budget n := by
  have blank : (initial n).2 ≤ arrayBound (n*n) := by
    simpa only [initial, Nat.mul_zero, Nat.zero_add] using
      (tabulate_bound (fun _ : Fin (n*n) => (false,0)) 0 (fun _ => le_rfl))
  let pairs := RetainedTapeInput.allPairs n
  let selected := pairs.filter (fun e => decide (e ∈ cut))
  have count : pairs.length = n*n := by simp [pairs, RetainedTapeInput.allPairs]
  have edges : selected.length ≤ n*n := (List.length_filter_le _ _).trans_eq count
  have filled := (addAll_paid selected (initial n).1).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (addEdgeBudget n + 3) edges) 1)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add blank filled)
    (Nat.mul_le_mul_left 3 count.le)) 3

end DirectedFlowCutGap.MeasuredLiteralCutMask
