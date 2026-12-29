import MaterializeCompactInput

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

/-- Reading the original labels at the machine's compact endpoints recovers
the exact decoded edge tape, in the same order. -/
theorem indexedKeys_roundTrip {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) :
    let labels := sortedLabels records
    (indexPairs labels (decodedKeys radix records)).map
      (fun e => (labels.getD e.1 0, labels.getD e.2 0)) = decodedKeys radix records := by
  dsimp only
  rw [indexPairs,List.map_map]
  conv_rhs => rw [← List.map_id (l := decodedKeys radix records)]
  apply List.map_congr_left
  intro row hrow
  have hStrict := (sortedKeys_decoded radix records hRange row).mp hrow
  have hLeft := (sortedLabels_mem records row.1).mpr ⟨row,hStrict,Or.inl rfl⟩
  have hRight := (sortedLabels_mem records row.2).mpr ⟨row,hStrict,Or.inr rfl⟩
  change ((sortedLabels records).getD ((sortedLabels records).idxOf row.1) 0,
    (sortedLabels records).getD ((sortedLabels records).idxOf row.2) 0) = row
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_idxOf hLeft,List.getElem?_idxOf hRight]
  cases row
  rfl

/-- A topological rank for the arbitrary original labels transports to the
compact tape. Numeric compact order can differ from this rank. -/
theorem indexedKeys_respect_rank {radix : ℕ} {records : List (ℕ × ℕ)}
    (hRange : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix) (rank : ℕ → ℕ)
    (hRank : ∀ e ∈ records, e.1 ≠ e.2 → rank e.1 < rank e.2) {e : ℕ × ℕ}
    (he : e ∈ indexPairs (sortedLabels records) (decodedKeys radix records)) :
    rank ((sortedLabels records).getD e.1 0) < rank ((sortedLabels records).getD e.2 0) := by
  let labels := sortedLabels records
  let row := (labels.getD e.1 0, labels.getD e.2 0)
  have hDecoded : row ∈ decodedKeys radix records := by
    rw [← indexedKeys_roundTrip hRange]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have hStrict := (sortedKeys_decoded radix records hRange row).mp hDecoded
  obtain ⟨hRaw,hNe⟩ := (strictRecords_mem records row).mp hStrict
  exact hRank row hRaw hNe

end GreedyShortcuts.ChainCoverFlow.SparseInput
