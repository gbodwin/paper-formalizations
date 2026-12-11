import DirectedFlowCutGap.MeasuredCyclePrefixFamily
import DirectedFlowCutGap.MachineCycleCutEmission

/-! Join the addressed prefix arithmetic, measured phase schedule and
addressed bucket comparisons. The schedule and cut emitter use the same
retained prefix divisions. -/
namespace DirectedFlowCutGap.MeasuredWeightedCycleFamily

open BinaryArithmetic (Bits value)
open BinaryDivision (Division)
open WeightedCycleThresholdCut (mass cut shortFamily)

private structure Prepared (n : ℕ) where
  parts : Vector Division (n+1)
  phases : List ℕ
  work : ℕ

private theorem decoded_inside {n : ℕ} (words : Vector Bits n) (period : Bits) (i : Fin n) :
    i.val < (MachinePrefixDivision.table period words.toList).decoded.length := by
  change i.val < (MachinePrefixDivision.residues period words.toList).1.length
  rw [MachinePrefixDivision.residues_length,Vector.length_toList]
  exact i.isLt.trans (Nat.lt_succ_self _)

private theorem parts_inside {n : ℕ} (words : Vector Bits n) (period : Bits) :
    (MachinePrefixDivision.table period words.toList).parts.length = n+1 := by
  change (MachinePrefixDivision.scan [] period words.toList).1.length = n+1
  rw [MachinePrefixDivision.scan_length,Vector.length_toList]

private theorem period_value (period : Bits) : (DirectNaturalView.decode period).1 = value period := by
  rw [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value]

private def prepare {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period) :
    Prepared n :=
  let periodView := DirectNaturalView.decode period
  let stored := MachinePrefixDivision.table period words.toList
  let shifts := fun i : Fin n => stored.decoded[i.val]'(decoded_inside words period i)
  have fits (i : Fin n) : shifts i ≤ value period := by
    calc
      shifts i = mass (fun j => value (words.get j)) i.val%value period :=
        MeasuredCyclePrefixFamily.residue_value period words i
      _ ≤ _ := (Nat.mod_lt _ positive).le
  let planned := MeasuredBandSchedule.schedule period periodView.1 (period_value period) shifts positive fits
  let parts : Vector Division (n+1) := ⟨stored.parts.toArray,by simpa only [List.size_toArray] using parts_inside words period⟩
  ⟨parts,planned.1,periodView.2+stored.work+planned.2+n+2⟩

private theorem prepared_parts {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits)
    (positive : 0 < value period) (i : Fin (n+1)) :
    ((prepare words period positive).parts.get i) =
      (MachinePrefixDivision.scan [] period words.toList).1[i.val]'(by rw [MachinePrefixDivision.scan_length,Vector.length_toList]; exact i.isLt) := by
  simp only [prepare,Vector.get,MachinePrefixDivision.table,List.getElem_toArray]
  rfl

private theorem part_values {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits)
    (positive : 0 < value period) (i : Fin (n+1)) :
    let part := (prepare words period positive).parts.get i
    let prefixMass := mass (fun j => value (words.get j)) i.val
    (value part.quotient,value part.remainder) = (prefixMass/value period,prefixMass%value period) := by
  let index : Fin (words.toList.length+1) := ⟨i.val,by simpa only [Vector.length_toList] using i.isLt⟩
  have reached := MachinePrefixDivision.scan_at [] period words.toList index
  dsimp only at reached ⊢
  rw [prepared_parts]
  have zero : value ([] : Bits) = 0 := rfl
  simpa only [index,zero,Nat.zero_add,MeasuredCyclePrefixFamily.prefix_sum words (Nat.le_of_lt_succ i.isLt)] using reached

private theorem phases_value {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period) :
    (prepare words period positive).phases =
      FloorFrequencyFamily.family
        (PotentialBandCut.breaks (fun i : Fin n => mass (fun j => value (words.get j)) i.val) (value period))
        (value period) (PotentialBandCut.gapFrequency (fun i : Fin n => mass (fun j => value (words.get j)) i.val) (value period)) :=
  MeasuredCyclePhaseSchedule.phases_value _ _ _ (period_value period) _ _ _ (MeasuredCyclePrefixFamily.residue_value period words)

private theorem phase_inside {n shift : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period)
    (included : shift ∈ (prepare words period positive).phases) : shift < value period :=
  MeasuredCyclePhaseSchedule.phase_inside _ (period_value period) _ _ _ included

private def emitOne {n : ℕ} [NeZero n] (period : Bits) (parts : Vector Division (n+1)) (shift : ℕ) :
    Finset (Fin n × Fin n) × ℕ :=
  let encoded := DirectNaturalView.encode shift
  let reached := MachineCycleCutEmission.emit period encoded.1 parts
  (reached.1,encoded.2+reached.2+2)

def family {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period) :
    List (Finset (Fin n × Fin n)) × ℕ :=
  let prepared := prepare words period positive
  let cuts := prepared.phases.map (emitOne period prepared.parts)
  (cuts.map Prod.fst,prepared.work+(cuts.map Prod.snd).sum+cuts.length)

private theorem emit_value {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period)
    (shift : ℕ) (included : shift ∈ (prepare words period positive).phases) :
    (emitOne period (prepare words period positive).parts shift).1 = cut (fun j => value (words.get j)) (value period) shift := by
  let encoded := DirectNaturalView.encode shift
  have exactShift : value encoded.1 = shift := by
    change value (DirectNaturalView.encode shift).1 = _
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have inside : value encoded.1 < value period := by rw [exactShift]; exact phase_inside words period positive included
  have reached := MachineCycleCutEmission.emit_value period encoded.1 (prepare words period positive).parts
    positive inside (fun j => value (words.get j)) (fun i => congrArg Prod.fst (part_values words period positive i))
    (fun i => congrArg Prod.snd (part_values words period positive i))
  rw [exactShift] at reached
  exact reached

theorem family_value {n : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period) :
    (family words period positive).1 = shortFamily (fun i => value (words.get i)) (value period) := by
  simp only [family,List.map_map,Function.comp_def]
  calc
    _ = (prepare words period positive).phases.map (cut (fun i => value (words.get i)) (value period)) :=
      List.map_congr_left (fun shift included => emit_value words period positive shift included)
    _ = _ := by rw [phases_value]; rfl

private def prepareBudget (n width : ℕ) : ℕ :=
  16*(width+1)^2+MachinePrefixDivision.residueBudget n width+MeasuredBandSchedule.budget n width+n+2

private theorem prepare_paid {n width : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period)
    (periodFits : period.length ≤ width) (inputFits : ∀ word ∈ words.toList, word.length ≤ width) :
    (prepare words period positive).work ≤ prepareBudget n width := by
  have decoded : (DirectNaturalView.decode period).2 ≤ 16*(width+1)^2 := by
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid period).trans (by gcongr)
  have partFee := MachinePrefixDivision.residues_paid period words.toList positive periodFits inputFits
  rw [Vector.length_toList] at partFee
  unfold prepare prepareBudget
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add decoded partFee)
    (MeasuredBandSchedule.schedule_paid _ _ (period_value period) _ _ _ periodFits)) n) 2

private theorem part_width {n width : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period)
    (inputFits : ∀ word ∈ words.toList, word.length ≤ width) (i : Fin (n+1)) :
    let part := (prepare words period positive).parts.get i
    part.quotient.length ≤ width+n.size ∧ part.remainder.length ≤ width+n.size := by
  dsimp only
  rw [prepared_parts]
  have found := List.getElem_mem (by rw [MachinePrefixDivision.scan_length,Vector.length_toList]; exact i.isLt :
    i.val < (MachinePrefixDivision.scan [] period words.toList).1.length)
  simpa only [Vector.length_toList] using MachinePrefixDivision.scan_word_width period words.toList inputFits found

private def emitBudget (n width : ℕ) : ℕ := 16*(width+1)^2+MachineCycleCutEmission.budget n width+2

private theorem emit_paid {n width : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period)
    (periodFits : period.length ≤ width) (inputFits : ∀ word ∈ words.toList, word.length ≤ width)
    (shift : ℕ) (included : shift ∈ (prepare words period positive).phases) :
    (emitOne period (prepare words period positive).parts shift).2 ≤ emitBudget n (width+n.size) := by
  let widthLimit := width+n.size
  let encoded := DirectNaturalView.encode shift
  have periodRoom : period.length ≤ widthLimit := periodFits.trans (Nat.le_add_right _ _)
  have encodedFits : encoded.1.length ≤ widthLimit := by
    have size : shift.size ≤ period.length := Nat.size_le.mpr
      ((phase_inside words period positive included).trans (BinaryArithmetic.value_lt period))
    change (DirectNaturalView.encode shift).1.length ≤ widthLimit
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
    exact size.trans periodRoom
  have widthPositive : 1 ≤ widthLimit := by
    by_contra! small
    have empty : period.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp empty] at positive
    exact (Nat.lt_irrefl 0) positive
  have encodedFee : encoded.2 ≤ 16*(widthLimit+1)^2 := by
    change (DirectNaturalView.encode shift).2 ≤ _
    rw [DirectNaturalView.encode_eq]
    have size : shift.size ≤ widthLimit := by
      simpa only [encoded,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using encodedFits
    exact (BinaryNaturalView.encode_paid shift).trans (by gcongr)
  have emitted := MachineCycleCutEmission.emit_paid period encoded.1 (prepare words period positive).parts
    widthPositive periodRoom encodedFits (fun i => (part_width words period positive inputFits i).1)
    (fun i => (part_width words period positive inputFits i).2)
  exact Nat.add_le_add_right (Nat.add_le_add encodedFee emitted) 2

def budget (n width : ℕ) : ℕ := prepareBudget n width+2*(n+1)*(emitBudget n (width+n.size)+1)

theorem family_paid {n width : ℕ} [NeZero n] (words : Vector Bits n) (period : Bits) (positive : 0 < value period)
    (periodFits : period.length ≤ width) (inputFits : ∀ word ∈ words.toList, word.length ≤ width) :
    (family words period positive).2 ≤ budget n width := by
  let prepared := prepare words period positive
  let outputs := prepared.phases.map (emitOne period prepared.parts)
  let fees := outputs.map Prod.snd
  have count : outputs.length ≤ 2*(n+1) := by
    have same : outputs.length = (family words period positive).1.length := by
      simp only [outputs,family,List.length_map,prepared]
    rw [same,family_value]
    exact (WeightedCycleThresholdCut.short_horizon _ positive).2
  have each (fee : ℕ) (listed : fee ∈ fees) : fee ≤ emitBudget n (width+n.size) := by
    obtain ⟨out,selected,rfl⟩ := List.mem_map.mp listed
    obtain ⟨shift,included,rfl⟩ := List.mem_map.mp selected
    exact emit_paid words period positive periodFits inputFits shift included
  have feesBound : fees.sum ≤ outputs.length*emitBudget n (width+n.size) := by
    simpa only [fees,List.length_map,nsmul_eq_mul,Nat.cast_id] using List.sum_le_length_nsmul fees _ each
  change prepared.work+fees.sum+outputs.length ≤ _
  calc
    _ ≤ prepareBudget n width+outputs.length*emitBudget n (width+n.size)+outputs.length :=
      Nat.add_le_add_right (Nat.add_le_add (prepare_paid words period positive periodFits inputFits) feesBound) _
    _ = prepareBudget n width+outputs.length*(emitBudget n (width+n.size)+1) := by simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    _ ≤ _ := Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ count)

end DirectedFlowCutGap.MeasuredWeightedCycleFamily
