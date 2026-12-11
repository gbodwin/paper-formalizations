import DirectedFlowCutGap.MeasuredResidualDegreeCount

/-! Compute the endpoint cap from a stored flag matrix using binary
degree totals, zero tests and a binary comparison of the two counts. -/
namespace DirectedFlowCutGap.MeasuredFallbackEndpointMask

open BinaryArithmetic (Bits value isZero lessEqual)
open BinaryFractionalWalkOracle (Adjacency)
open MeasuredCommonArcs (maskSupport)

private def existsWith {n : Nat} (degree : Fin n → Bits × Nat) (vertex : Fin n) : Bool × Nat :=
  let amount := degree vertex
  let zero := isZero amount.1
  (!zero.1,amount.2+zero.2+1)

private theorem existsWith_value {n : Nat} (degree : Fin n → Bits × Nat) (vertex : Fin n) :
    (existsWith degree vertex).1 = true ↔ 0 < value (degree vertex).1 := by
  simp only [existsWith,Bool.not_eq_true',Bool.eq_false_iff,(BinaryArithmetic.isZero_spec _).1,
    ne_eq,Nat.pos_iff_ne_zero]

private theorem existsWith_paid {n access : Nat} (degree : Fin n → Bits × Nat) (vertex : Fin n)
    (width : (degree vertex).1.length ≤ n) (fee : (degree vertex).2 ≤ access) :
    (existsWith degree vertex).2 ≤ access+4*(n+1)+1 :=
  Nat.add_le_add_right (Nat.add_le_add fee ((BinaryArithmetic.isZero_spec _).2.trans
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right width 1)))) 1

private def tails {n : Nat} (mask : Adjacency n) : Bits × Nat :=
  MeasuredResidualDegreeCount.tallyOn (existsWith (MeasuredResidualDegreeCount.outDegree mask))

private def heads {n : Nat} (mask : Adjacency n) : Bits × Nat :=
  MeasuredResidualDegreeCount.tallyOn (existsWith (MeasuredResidualDegreeCount.inDegree mask))

private def tailsAccess (n : Nat) : Nat := 7+MeasuredResidualDegreeCount.budget n 7+4*(n+1)+1

private def headsAccess (n : Nat) : Nat := MeasuredResidualDegreeCount.budget n 14+4*(n+1)+1

private theorem tails_spec {n : Nat} (mask : Adjacency n) :
    value (tails mask).1 = ((maskSupport mask).image Prod.fst).card ∧
      (tails mask).1.length ≤ n ∧ (tails mask).2 ≤ MeasuredResidualDegreeCount.budget n (tailsAccess n) := by
  let degree := MeasuredResidualDegreeCount.outDegree mask
  have access (v : Fin n) : (existsWith degree v).2 ≤ tailsAccess n := by
    obtain ⟨_,width,fee⟩ := MeasuredResidualDegreeCount.outDegree_spec mask v
    exact existsWith_paid degree v width fee
  obtain ⟨count,width,fee⟩ := MeasuredResidualDegreeCount.tallyOn_spec _ (tailsAccess n) access
  refine ⟨count.trans (congrArg Finset.card ?_),width,fee⟩
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,existsWith_value,degree,
    (MeasuredResidualDegreeCount.outDegree_spec mask v).1,Finset.card_pos,Finset.Nonempty,
    Finset.mem_image,MeasuredCommonArcs.mem_maskSupport]
  constructor
  · rintro ⟨u,member⟩
    exact ⟨(v,u),member,rfl⟩
  · rintro ⟨⟨v,u⟩,flag,rfl⟩
    exact ⟨u,flag⟩

private theorem heads_spec {n : Nat} (mask : Adjacency n) :
    value (heads mask).1 = ((maskSupport mask).image Prod.snd).card ∧
      (heads mask).1.length ≤ n ∧ (heads mask).2 ≤ MeasuredResidualDegreeCount.budget n (headsAccess n) := by
  let degree := MeasuredResidualDegreeCount.inDegree mask
  have access (v : Fin n) : (existsWith degree v).2 ≤ headsAccess n := by
    obtain ⟨_,width,fee⟩ := MeasuredResidualDegreeCount.inDegree_spec mask v
    exact existsWith_paid degree v width fee
  obtain ⟨count,width,fee⟩ := MeasuredResidualDegreeCount.tallyOn_spec _ (headsAccess n) access
  refine ⟨count.trans (congrArg Finset.card ?_),width,fee⟩
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,existsWith_value,degree,
    (MeasuredResidualDegreeCount.inDegree_spec mask v).1,Finset.card_pos,Finset.Nonempty,
    Finset.mem_image,MeasuredCommonArcs.mem_maskSupport]
  constructor
  · rintro ⟨u,member⟩
    exact ⟨(u,v),member,rfl⟩
  · rintro ⟨⟨u,v⟩,flag,rfl⟩
    exact ⟨u,flag⟩

def run {n : Nat} (mask : Adjacency n) : Bits × Nat :=
  let outgoing := tails mask
  let incoming := heads mask
  let compared := lessEqual outgoing.1 incoming.1
  (if compared.1 then outgoing.1 else incoming.1,outgoing.2+incoming.2+compared.2+1)

def budget (n : Nat) : Nat :=
  MeasuredResidualDegreeCount.budget n (tailsAccess n)+
    MeasuredResidualDegreeCount.budget n (headsAccess n)+17*(n+1)+1

theorem run_spec {n : Nat} (mask : Adjacency n) :
    value (run mask).1 = min ((maskSupport mask).image Prod.fst).card ((maskSupport mask).image Prod.snd).card ∧
      (run mask).1.length ≤ n ∧ (run mask).2 ≤ budget n := by
  obtain ⟨tailValue,tailWidth,tailFee⟩ := tails_spec mask
  obtain ⟨headValue,headWidth,headFee⟩ := heads_spec mask
  obtain ⟨compared,fee⟩ := BinaryArithmetic.lessEqual_spec (tails mask).1 (heads mask).1
  have paid := fee.trans (Nat.mul_le_mul_left 17 (Nat.add_le_add_right (max_le tailWidth headWidth) 1))
  refine ⟨?_,?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add tailFee headFee) paid) _⟩
  · simp only [run]
    split
    · rw [tailValue,min_eq_left]
      simpa only [tailValue,headValue] using compared.mp (by assumption)
    · rw [headValue,min_eq_right]
      have notLe : ¬ value (tails mask).1 ≤ value (heads mask).1 :=
        fun le => (by assumption : ¬ (lessEqual (tails mask).1 (heads mask).1).1 = true) (compared.mpr le)
      simpa only [tailValue,headValue] using (Nat.le_of_not_ge notLe)
  · simp only [run]
    split
    · exact tailWidth
    · exact headWidth

end DirectedFlowCutGap.MeasuredFallbackEndpointMask
