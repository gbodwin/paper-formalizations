import DirectedFlowCutGap.MeasuredCheckedCompaction

/-! Monotonicity needed to replace retained dimensions by literal-source
bounds in the measured compact sampler. -/
namespace DirectedFlowCutGap.MeasuredCompactBudgets

private theorem signature_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredThresholdSignatures.budget a l w ≤ MeasuredThresholdSignatures.budget b m z := by
  change l*(l*(w*(MeasuredPathMembership.vertexComparisonWork a.size+4)+6)+6)+2 ≤
    m*(m*(z*(MeasuredPathMembership.vertexComparisonWork b.size+4)+6)+6)+2
  have sizes := Nat.size_le_size dim
  unfold MeasuredPathMembership.vertexComparisonWork
  gcongr

private theorem count_width {n l w z : Nat} (width : w ≤ z) :
    MeasuredSupportMultiplicity.budget n l w ≤ MeasuredSupportMultiplicity.budget n l z := by
  change l*(MeasuredThresholdSignatures.budget n 2 w+8)+PaidMaskCount.tallyBudget l+
      16*(l+1)^2+8*l+4 ≤
    l*(MeasuredThresholdSignatures.budget n 2 z+8)+PaidMaskCount.tallyBudget l+
      16*(l+1)^2+8*l+4
  have compared := signature_mono (a := n) le_rfl (l := 2) le_rfl width
  gcongr

private theorem signature_compaction_mono {a b l m w z : Nat}
    (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredSignatureQuotaFamily.budget a l w ≤ MeasuredSignatureQuotaFamily.budget b m z := by
  have unique := signature_mono dim slots width
  have tally := count_width (n := a) (l := l) width
  have count : MeasuredSupportMultiplicity.budget a l w ≤ MeasuredSupportMultiplicity.budget b m z := by
    apply tally.trans
    change l*(MeasuredThresholdSignatures.budget a 2 z+8)+PaidMaskCount.tallyBudget l+
        16*(l+1)^2+8*l+4 ≤
      m*(MeasuredThresholdSignatures.budget b 2 z+8)+PaidMaskCount.tallyBudget m+
        16*(m+1)^2+8*m+4
    have compared := signature_mono dim (l := 2) le_rfl (w := z) le_rfl
    unfold PaidMaskCount.tallyBudget
    gcongr
  change MeasuredThresholdSignatures.budget a l w+
      l*(MeasuredSupportMultiplicity.budget a l w+MeasuredFrequencyQuota.budget l+12*l+4)+6*l+4 ≤
    MeasuredThresholdSignatures.budget b m z+
      m*(MeasuredSupportMultiplicity.budget b m z+MeasuredFrequencyQuota.budget m+12*m+4)+6*m+4
  unfold MeasuredFrequencyQuota.budget
  gcongr

private theorem collect_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredDistinctCutSupport.collectBudget a l w ≤ MeasuredDistinctCutSupport.collectBudget b m z := by
  change l*(MeasuredGroupedCutMask.maskBudget a+4)+4+
    l*(a*a*(2*BinaryVectorAccess.budget w)+8*a*a+4)+4*l+4 ≤
    m*(MeasuredGroupedCutMask.maskBudget b+4)+4+
    m*(b*b*(2*BinaryVectorAccess.budget z)+8*b*b+4)+4*m+4
  have mask := MeasuredGroupedCutMask.maskBudget_mono dim
  unfold BinaryVectorAccess.budget
  gcongr

private theorem keyed_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredKeyedCutCompaction.budget a l w ≤ MeasuredKeyedCutCompaction.budget b m z := by
  have collect := collect_mono dim slots width
  have sq : a*a ≤ b*b := Nat.mul_le_mul dim dim
  have compact := signature_compaction_mono sq slots sq
  change MeasuredDistinctCutSupport.collectBudget a l w+
      MeasuredSignatureQuotaFamily.budget (a*a) l (a*a)+2*l*(8*a*a+4)+4 ≤
    MeasuredDistinctCutSupport.collectBudget b m z+
      MeasuredSignatureQuotaFamily.budget (b*b) m (b*b)+2*m*(8*b*b+4)+4
  gcongr

private theorem check_width {n l w z : Nat} (width : w ≤ z) :
    MeasuredGroupedAllowance.budget n l w ≤ MeasuredGroupedAllowance.budget n l z := by
  change l*(MeasuredGroupedCutMask.maskBudget n+4)+4+16*(w+1)^2+
      n*n*(4*BinaryVectorAccess.budget w+MeasuredCutFrequency.countBudget l w+
        (2048*(2*w+1+1)^2+2048*(w+1)^2+4)+4)+8*n*n+4 ≤
    l*(MeasuredGroupedCutMask.maskBudget n+4)+4+16*(z+1)^2+
      n*n*(4*BinaryVectorAccess.budget z+MeasuredCutFrequency.countBudget l z+
        (2048*(2*z+1+1)^2+2048*(z+1)^2+4)+4)+8*n*n+4
  unfold MeasuredCutFrequency.countBudget BinaryVectorAccess.budget
  gcongr

theorem compaction_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredCheckedCompaction.budget a l w ≤ MeasuredCheckedCompaction.budget b m z := by
  have compact := keyed_mono dim slots width
  have height := Nat.add_le_add_right (Nat.mul_le_mul_left 2 width) 1
  have check := (MeasuredGroupedAllowance.budget_mono (width := 2*w+1) dim (Nat.mul_le_mul_left 2 slots)).trans
    (check_width height)
  unfold MeasuredCheckedCompaction.budget
  gcongr

theorem distinct_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredDistinctCutSupport.budget a l w ≤ MeasuredDistinctCutSupport.budget b m z := by
  have square : a*a ≤ b*b := Nat.mul_le_mul dim dim
  have compare := signature_mono square slots square
  have mask := MeasuredGroupedCutMask.maskBudget_mono dim
  change l*(MeasuredGroupedCutMask.maskBudget a+4)+4+
      l*(a*a*(2*BinaryVectorAccess.budget w)+8*a*a+4)+
      MeasuredThresholdSignatures.budget (a*a) l (a*a)+8*l+4 ≤
    m*(MeasuredGroupedCutMask.maskBudget b+4)+4+
      m*(b*b*(2*BinaryVectorAccess.budget z)+8*b*b+4)+
      MeasuredThresholdSignatures.budget (b*b) m (b*b)+8*m+4
  unfold BinaryVectorAccess.budget
  gcongr

private theorem chargedCollect_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredCanonicalCompactionIO.collectBudget a l w ≤ MeasuredCanonicalCompactionIO.collectBudget b m z := by
  have mask := MeasuredGroupedCutMask.maskBudget_mono dim
  unfold MeasuredCanonicalCompactionIO.collectBudget MeasuredCanonicalCompactionIO.readBudget
    MeasuredGridIndexSplit.budget BinaryVectorAccess.budget
  gcongr

theorem chargedKeyed_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredKeyedCutCompaction.chargedBudget a l w ≤
      MeasuredKeyedCutCompaction.chargedBudget b m z := by
  have square : a*a ≤ b*b := Nat.mul_le_mul dim dim
  have compact := signature_compaction_mono square slots square
  have collect := chargedCollect_mono dim slots width
  change MeasuredCanonicalCompactionIO.collectBudget a l w+
      MeasuredSignatureQuotaFamily.budget (a*a) l (a*a)+
      (2*l*(a*a*(MeasuredGridIndexSplit.budget w+4)+8)+4)+4 ≤
    MeasuredCanonicalCompactionIO.collectBudget b m z+
      MeasuredSignatureQuotaFamily.budget (b*b) m (b*b)+
      (2*m*(b*b*(MeasuredGridIndexSplit.budget z+4)+8)+4)+4
  unfold MeasuredGridIndexSplit.budget
  gcongr

theorem chargedDistinct_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredCanonicalCompactionIO.distinctBudget a l w ≤ MeasuredCanonicalCompactionIO.distinctBudget b m z := by
  have square : a*a ≤ b*b := Nat.mul_le_mul dim dim
  have compare := signature_mono square slots square
  have collect := chargedCollect_mono dim slots width
  unfold MeasuredCanonicalCompactionIO.distinctBudget
  gcongr

theorem physicalKeyed_mono {a b l m w z : Nat} (dim : a ≤ b) (slots : l ≤ m) (width : w ≤ z) :
    MeasuredKeyedCutCompaction.physicalBudget a l w ≤
      MeasuredKeyedCutCompaction.physicalBudget b m z := by
  have square : a*a ≤ b*b := Nat.mul_le_mul dim dim
  have compact := signature_compaction_mono square slots square
  have collect := PhysicalCanonicalMask.collectBudget_mono dim slots
  change PhysicalCanonicalMask.collectBudget a l+
      MeasuredSignatureQuotaFamily.budget (a*a) l (a*a)+
      (2*l*(a*a*(MeasuredGridIndexSplit.budget w+4)+8)+4)+4 ≤
    PhysicalCanonicalMask.collectBudget b m+
      MeasuredSignatureQuotaFamily.budget (b*b) m (b*b)+
      (2*m*(b*b*(MeasuredGridIndexSplit.budget z+4)+8)+4)+4
  unfold MeasuredGridIndexSplit.budget
  gcongr

theorem physicalDistinct_mono {a b l m : Nat} (dim : a ≤ b) (slots : l ≤ m) :
    PhysicalCanonicalMask.distinctBudget a l ≤ PhysicalCanonicalMask.distinctBudget b m := by
  have square : a*a ≤ b*b := Nat.mul_le_mul dim dim
  have compare := signature_mono square slots square
  have collect := PhysicalCanonicalMask.collectBudget_mono dim slots
  unfold PhysicalCanonicalMask.distinctBudget
  gcongr

end DirectedFlowCutGap.MeasuredCompactBudgets
