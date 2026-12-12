import DirectedFlowCutGap.AddressedClosureRows

namespace DirectedFlowCutGap.AddressedClosureRows

private def rowPack (n : ℕ) : ℕ :=
  n*AddressedFlagVector.packBudget n + (n^2+15*n+2)

private def rowRead (n : ℕ) : ℕ := AddressedFlagVector.readBudget n+8

private theorem rowPack_le_flat {n : ℕ} (size : 2 ≤ n) :
    rowPack n ≤ AddressedClosedBooleanMatrix.packBudget n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le size
  unfold rowPack AddressedClosedBooleanMatrix.packBudget AddressedFlagVector.packBudget
    AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem rowRead_le_flat {n : ℕ} (size : 2 ≤ n) :
    rowRead n ≤ AddressedClosedBooleanMatrix.readBudget n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le size
  unfold rowRead AddressedClosedBooleanMatrix.readBudget AddressedFlagVector.readBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget AddressedVectorSetup.heapBudget
  dsimp only
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem budget_le_flat {n : ℕ} (size : 2 ≤ n) :
    budget n ≤ AddressedShortcutMatrix.addressedFlagsBudget n := by
  change AddressedFlagVector.packBudget n +
    ClosedShortcutMatrix.budgetWithFlags n (rowPack n) (rowRead n) (AddressedFlagVector.readBudget n) + 4 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (ClosedShortcutMatrix.budgetWithFlags_mono le_rfl (rowPack_le_flat size) (rowRead_le_flat size) le_rfl) _) 4

end DirectedFlowCutGap.AddressedClosureRows
