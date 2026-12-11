import DirectedFlowCutGap.MachineWordProduct
import DirectedFlowCutGap.MachinePrefixDivision
import DirectedFlowCutGap.RationalCycleIntegerPacking

/-! Produce the compact denominator and its aligned numerators with
addressed binary arithmetic on the stored rational fields. -/
namespace DirectedFlowCutGap.MachineRationalCyclePacking

open scoped BigOperators
open BinaryArithmetic (Bits value canonical_values)
open BinaryRational (Fraction)
open MachineCanonicalWordArithmetic (product sum product_spec sum_spec productBudget sumBudget)

structure PackedWords (n : ℕ) where
  denominator : Bits
  numerators : Vector Bits n

def PackedWords.decode {n : ℕ} (packed : PackedWords n) : RationalCycleIntegerPacking.Packed n :=
  ⟨value packed.denominator,fun i => value (packed.numerators.get i)⟩

private theorem product_value (left right : Bits) : value (product left right).1 = value left*value right := by
  rw [(product_spec left right).1,(canonical_values left right).2.1]

private theorem sum_value (left right : Bits) : value (sum left right).1 = value left+value right := by
  rw [(sum_spec left right).1,(canonical_values left right).1]

private def common {n : ℕ} (input : Vector Fraction n) : Bits × ℕ :=
  MachineWordProduct.fold [true] (List.ofFn fun i => (input.get i).den)

private theorem common_value {n : ℕ} (input : Vector Fraction n) :
    value (common input).1 = RationalCycleIntegerPacking.commonDenominator input := by
  simp only [common,MachineWordProduct.fold_value,List.map_ofFn,List.prod_ofFn,BinaryArithmetic.value,
    Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Nat.one_mul,RationalCycleIntegerPacking.commonDenominator,Function.comp_def]

private def clear (denominator : Bits) (q : Fraction) : Bits × ℕ :=
  let divisor := MachineNaturalDivision.divide denominator q.den
  let cleared := product divisor.quotient q.num
  (cleared.1,divisor.steps+cleared.2+2)

private theorem clear_value (denominator : Bits) (q : Fraction) :
    value (clear denominator q).1 = (value denominator/value q.den)*value q.num := by
  simp only [clear,product_value,(MachineNaturalDivision.divide_value denominator q.den).1]

private def collected {n : ℕ} (denominator : Bits) (input : Vector Fraction n) : Vector (Bits × ℕ) n :=
  Vector.ofFn fun i => clear denominator (input.get i)

private theorem cleared_value {n : ℕ} (input : Vector Fraction n) (i : Fin n) :
    value ((collected (common input).1 input).get i).1 = RationalCycleIntegerPacking.cleared input i := by
  simp only [collected,Vector.get_ofFn,clear_value,common_value,RationalCycleIntegerPacking.cleared]

private def total (words : List Bits) : Bits × ℕ :=
  let reached := MachinePrefixSum.scan [] words
  (reached.1.getLastD [],reached.2+words.length+1)

private theorem total_value (words : List Bits) : value (total words).1 = (words.map value).sum := by
  have folded (xs : List ℕ) (start : ℕ) : xs.foldl (·+·) start = start+xs.sum := by
    induction xs generalizing start with
    | nil => simp
    | cons a tail ih => simp only [List.foldl_cons,List.sum_cons,ih,Nat.add_assoc]
  have zero : value ([] : Bits) = 0 := rfl
  unfold total
  dsimp only
  rw [← List.getLastD_map (f:=value),MachinePrefixSum.scan_value,List.getLastD_eq_getLast?,List.getLast?_scanl,
    Option.getD_some,folded,zero,Nat.zero_add]

private theorem total_cleared {n : ℕ} (input : Vector Fraction n) :
    value (total (List.ofFn fun i => ((collected (common input).1 input).get i).1)).1 =
      RationalCycleIntegerPacking.totalNumerator input := by
  simp only [total_value,List.map_ofFn,List.sum_ofFn,Function.comp_def,cleared_value,RationalCycleIntegerPacking.totalNumerator]

private def target (numerator denominator : Bits) : Bits × ℕ :=
  let lowered := MachineNaturalDifference.runWords numerator [true]
  let quotient := MachineNaturalDivision.divide lowered.1 denominator
  let rounded := sum quotient.quotient [true]
  (rounded.1,lowered.2+quotient.steps+rounded.2+4)

private theorem target_value (numerator denominator : Bits) (positive : 0 < value numerator) :
    value (target numerator denominator).1 = UniformRationalCycleFactor.threshold (value denominator) (value numerator) := by
  have one : value ([true] : Bits) = 1 := rfl
  have enough : value ([true] : Bits) ≤ value numerator := by rw [one]; omega
  simp only [target,sum_value, (MachineNaturalDivision.divide_value _ _).1,
    (MachineNaturalDifference.runWords_spec numerator [true]).1,MachineNaturalDifference.output_value enough,
    one,UniformRationalCycleFactor.threshold]

def pack {n : ℕ} (input : Vector Fraction n) : Option (PackedWords n) × ℕ :=
  let den := common input
  let stored := collected den.1 input
  let summed := total (List.ofFn fun i => (stored.get i).1)
  let enough := MachineNaturalCompare.runWords den.1 summed.1
  let spent := den.2+(∑ i : Fin n, (stored.get i).2)+summed.2+enough.2+2*n+4
  if enough.1 then
    let multiplier := target summed.1 den.1
    let scaled := Vector.ofFn fun i => product multiplier.1 (stored.get i).1
    (some ⟨summed.1,scaled.map Prod.fst⟩,spent+multiplier.2+(∑ i : Fin n, (scaled.get i).2)+n+2)
  else (none,spent)

set_option maxHeartbeats 1200000 in
theorem pack_value {n : ℕ} (input : Vector Fraction n) :
    (pack input).1.map PackedWords.decode = RationalCycleIntegerPacking.pack input := by
  let den := common input
  let stored := collected den.1 input
  let summed := total (List.ofFn fun i => (stored.get i).1)
  let enough := MachineNaturalCompare.runWords den.1 summed.1
  have compared : enough.1 = true ↔ RationalCycleIntegerPacking.commonDenominator input ≤ RationalCycleIntegerPacking.totalNumerator input := by
    change (MachineNaturalCompare.runWords den.1 summed.1).1 = true ↔ _
    rw [(MachineNaturalCompare.runWords_spec _ _).1,(BinaryArithmetic.lessEqual_spec _ _).1]
    exact Iff.of_eq (congrArg₂ (· ≤ ·) (common_value input) (total_cleared input))
  have denExact := common_value input
  have sumExact := total_cleared input
  by_cases allowed : enough.1 = true
  · have inside := compared.mp allowed
    have positive : 0 < value summed.1 := sumExact.symm ▸ (RationalCycleIntegerPacking.denominator_positive input).trans_le inside
    have multiplier : value (target summed.1 den.1).1 =
        UniformRationalCycleFactor.threshold (RationalCycleIntegerPacking.commonDenominator input)
          (RationalCycleIntegerPacking.totalNumerator input) := by
      exact (target_value summed.1 den.1 positive).trans (congrArg₂ UniformRationalCycleFactor.threshold denExact sumExact)
    have enoughNat : ¬ RationalCycleIntegerPacking.totalNumerator input < RationalCycleIntegerPacking.commonDenominator input :=
      Nat.not_lt.mpr inside
    change ((if enough.1 then _ else _ : Option (PackedWords n) × ℕ).1.map PackedWords.decode) = _
    simp only [ite_eq_left allowed,RationalCycleIntegerPacking.pack,ite_eq_right enoughNat,Option.map_some,PackedWords.decode]
    have entries (i : Fin n) : value ((Vector.ofFn fun i => product (target summed.1 den.1).1 (stored.get i).1).map Prod.fst |>.get i) =
        UniformRationalCycleFactor.threshold (RationalCycleIntegerPacking.commonDenominator input)
          (RationalCycleIntegerPacking.totalNumerator input)*RationalCycleIntegerPacking.cleared input i := by
      simp only [Vector.get_map,Vector.get_ofFn,product_value,multiplier,stored,den,cleared_value]
    exact congrArg some (congrArg₂ RationalCycleIntegerPacking.Packed.mk sumExact (funext entries))
  · have small := Nat.lt_of_not_ge (fun h => allowed (compared.mpr h))
    change ((if enough.1 then _ else _ : Option (PackedWords n) × ℕ).1.map PackedWords.decode) = _
    simp only [ite_eq_right allowed,RationalCycleIntegerPacking.pack,ite_eq_left small,Option.map_none]

private theorem product_fits (left right : Bits) :
    (product left right).1.length ≤ left.length+right.length := by
  rw [(product_spec left right).1,(canonical_values left right).2.2.2,Nat.size_le,Nat.pow_add]
  calc
    _ ≤ value left*2^right.length := Nat.mul_le_mul_left _ (BinaryArithmetic.value_lt right).le
    _ < _ := Nat.mul_lt_mul_of_pos_right (BinaryArithmetic.value_lt left) (Nat.two_pow_pos _)

private theorem quotient_fits (numerator divisor : Bits) :
    (MachineNaturalDivision.divide numerator divisor).quotient.length ≤ numerator.length := by
  rw [(MachineNaturalDivision.divide_words numerator divisor).1,(BinaryDivision.divide_spec numerator divisor).2.2.1]
  exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (Nat.size_le.mpr (BinaryArithmetic.value_lt _))

private theorem clear_fits (denominator : Bits) (q : Fraction) :
    (clear denominator q).1.length ≤ denominator.length+q.num.length := by
  simp only [clear]
  exact (product_fits (MachineNaturalDivision.divide denominator q.den).quotient q.num).trans
    (Nat.add_le_add_right (quotient_fits denominator q.den) _)

private theorem clear_paid {width : ℕ} (denominator : Bits) (q : Fraction)
    (numFit : denominator.length+q.num.length ≤ width) (denFit : denominator.length+q.den.length ≤ width) :
    (clear denominator q).2 ≤ MachineNaturalDivision.budget width+productBudget width+2 := by
  have division := MachineNaturalDivision.divide_paid denominator q.den denFit
  have quotient := quotient_fits denominator q.den
  have multiply := (product_spec (MachineNaturalDivision.divide denominator q.den).quotient q.num).2.trans
    (MachineCanonicalWordArithmetic.productBudget_mono (show _ ≤ width by omega))
  simp only [clear]
  exact Nat.add_le_add_right (Nat.add_le_add division multiply) 2

private theorem target_fits (numerator denominator : Bits) :
    (target numerator denominator).1.length ≤ numerator.length+1 := by
  let lowered := MachineNaturalDifference.runWords numerator [true]
  let quotient := MachineNaturalDivision.divide lowered.1 denominator
  have lowerLen : lowered.1.length = numerator.length := by
    rw [(MachineNaturalDifference.runWords_spec numerator [true]).1]
    exact (BinaryDivision.subtractCore_bounds false numerator [true]).1
  have quotLen : quotient.quotient.length ≤ numerator.length := (quotient_fits lowered.1 denominator).trans_eq lowerLen
  have rounded : (sum quotient.quotient [true]).1.length ≤ numerator.length+1 := by
    rw [(sum_spec _ _).1,(canonical_values _ _).2.2.1,Nat.size_le,Nat.pow_succ]
    have valueLt := (BinaryArithmetic.value_lt quotient.quotient).trans_le (Nat.pow_le_pow_right (by decide) quotLen)
    change value quotient.quotient+1 < 2^numerator.length*2
    omega
  simpa only [target,lowered,quotient] using rounded

private theorem target_paid {width : ℕ} (numerator denominator : Bits)
    (numFit : numerator.length+1 ≤ width) (denFit : numerator.length+denominator.length ≤ width) :
    (target numerator denominator).2 ≤ MachineNaturalDifference.wordBudget width+
      MachineNaturalDivision.budget width+sumBudget width+4 := by
  let lowered := MachineNaturalDifference.runWords numerator [true]
  let quotient := MachineNaturalDivision.divide lowered.1 denominator
  have lowerLen : lowered.1.length = numerator.length := by
    rw [(MachineNaturalDifference.runWords_spec numerator [true]).1]
    exact (BinaryDivision.subtractCore_bounds false numerator [true]).1
  have quotLen : quotient.quotient.length ≤ numerator.length := (quotient_fits lowered.1 denominator).trans_eq lowerLen
  have subtract : lowered.2 ≤ MachineNaturalDifference.wordBudget width :=
    (MachineNaturalDifference.runWords_spec numerator [true]).2.trans
      (MachineNaturalDifference.wordBudget_mono numFit)
  have division := MachineNaturalDivision.divide_paid (width := width) lowered.1 denominator
    (by rw [lowerLen]; exact denFit)
  have round := (sum_spec quotient.quotient [true]).2.trans (MachineCanonicalWordArithmetic.sumBudget_mono
    (show quotient.quotient.length+1 ≤ width by omega))
  simp only [target]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add subtract division) round) 4

private theorem common_bounds {n width : ℕ} (input : Vector Fraction n)
    (fits : ∀ i, (input.get i).den.length ≤ width) :
    (common input).1.length ≤ n*width+1 ∧
    (common input).2 ≤ MachineWordProduct.budget n (n*width+1) := by
  let words := List.ofFn fun i => (input.get i).den
  have wordCount : words.length = n := List.length_ofFn
  have inputs (word : Bits) (seen : word ∈ words) : 0 < value word ∧ word.length ≤ width := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp seen
    exact ⟨(input.get i).den_pos,fits i⟩
  have total := MachineWordProduct.product_envelope words (fun w h => (inputs w h).2)
  rw [wordCount] at total
  have unit : value ([true] : Bits) = 1 := rfl
  have unitSize : ([true] : Bits).length = (value ([true] : Bits)).size := by decide
  have paid : (common input).2 ≤ MachineWordProduct.budget words.length (n*width+1) := by
    apply MachineWordProduct.fold_paid [true] words (by simp)
    · intro w seen
      refine ⟨(inputs w seen).1,?_⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp seen
      exact (fits i).trans (by
        have nonempty : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt)
        exact (Nat.le_mul_of_pos_left _ nonempty).trans (Nat.le_succ _))
    · simpa only [unit,Nat.one_mul] using total
  rw [wordCount] at paid
  refine ⟨?_,paid⟩
  change (MachineWordProduct.fold [true] words).1.length ≤ _
  rw [MachineWordProduct.fold_canonical [true] words unitSize,MachineWordProduct.fold_value,unit,Nat.one_mul]
  exact Nat.size_le.mpr total

private theorem last_fits {width : ℕ} (words : List Bits)
    (fits : ∀ word ∈ words, word.length ≤ width) : (words.getLastD []).length ≤ width := by
  rcases List.eq_nil_or_concat words with empty | ⟨before,last,h⟩
  · simp [empty]
  · subst words
    have lastFits := fits last (by simp [List.concat_eq_append])
    simpa only [List.concat_eq_append,List.getLastD_concat] using lastFits

private theorem total_bounds {width : ℕ} (words : List Bits)
    (fits : ∀ word ∈ words, word.length ≤ width) :
    (total words).1.length ≤ width+words.length.size ∧
    (total words).2 ≤ MachinePrefixSum.budget words.length (width+words.length.size)+words.length+1 := by
  have sumFits : value ([] : Bits)+(words.map value).sum < 2^(width+words.length.size) := by
    simpa only [BinaryArithmetic.value,Nat.zero_add] using MachinePrefixDivision.total_fits words fits
  refine ⟨last_fits _ (MachinePrefixSum.scan_fits [] words (by simp) sumFits),?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (MachinePrefixSum.scan_paid [] words (by simp) (fun word seen => (fits word seen).trans (Nat.le_add_right _ _)) sumFits) _) 1

/-- Width of the packed fields on any accepted input of stored field width at most `width`. -/
def packedWidth (count width : ℕ) : ℕ :=
  2*(count*width+1+width)+count.size+1

private def clearWidth (count width : ℕ) : ℕ := count*width+1+width

private def totalWidth (count width : ℕ) : ℕ := clearWidth count width+count.size

def budget (count width : ℕ) : ℕ :=
  let clearBits := clearWidth count width
  let totalBits := totalWidth count width
  MachineWordProduct.budget count (count*width+1)+
    count*(MachineNaturalDivision.budget clearBits+productBudget clearBits+2)+
    (MachinePrefixSum.budget count totalBits+count+1)+
    MachineNaturalCompare.wordBudget (2*totalBits)+2*count+4+
    (MachineNaturalDifference.wordBudget (2*totalBits)+MachineNaturalDivision.budget (2*totalBits)+sumBudget (2*totalBits)+4)+
    count*productBudget (packedWidth count width)+count+2

set_option maxHeartbeats 1000000 in
theorem pack_bounds {n width : ℕ} (input : Vector Fraction n)
    (fits : ∀ i, (input.get i).num.length ≤ width ∧ (input.get i).den.length ≤ width) :
    (pack input).2 ≤ budget n width ∧
      ∀ ready, (pack input).1 = some ready →
        ready.denominator.length ≤ packedWidth n width ∧
        ∀ i, (ready.numerators.get i).length ≤ packedWidth n width := by
  let den := common input
  let stored := collected den.1 input
  let words := List.ofFn fun i => (stored.get i).1
  let summed := total words
  let enough := MachineNaturalCompare.runWords den.1 summed.1
  let multiplier := target summed.1 den.1
  let scaled : Vector (Bits × ℕ) n := Vector.ofFn fun i => product multiplier.1 (stored.get i).1
  let clearBits := clearWidth n width
  let totalBits := totalWidth n width
  have ⟨denFit,denPaid⟩ := common_bounds input (fun i => (fits i).2)
  change den.1.length ≤ n*width+1 at denFit
  change den.2 ≤ _ at denPaid
  have storedFit (i : Fin n) : (stored.get i).1.length ≤ clearBits := by
    simp only [stored,collected,Vector.get_ofFn]
    exact (clear_fits _ _).trans (Nat.add_le_add denFit (fits i).1)
  have storedPaid : (∑ i : Fin n, (stored.get i).2) ≤
      n*(MachineNaturalDivision.budget clearBits+productBudget clearBits+2) := by
    calc
      _ ≤ ∑ _i : Fin n, (MachineNaturalDivision.budget clearBits+productBudget clearBits+2) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [stored,collected,Vector.get_ofFn]
        exact clear_paid den.1 (input.get i) (Nat.add_le_add denFit (fits i).1) (Nat.add_le_add denFit (fits i).2)
      _ = _ := by simp
  have wordCount : words.length = n := List.length_ofFn
  have wordFit (word : Bits) (seen : word ∈ words) : word.length ≤ clearBits := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp seen
    exact storedFit i
  obtain ⟨sumFit,sumPaid⟩ := total_bounds words wordFit
  rw [wordCount] at sumFit sumPaid
  change summed.1.length ≤ totalBits at sumFit
  change summed.2 ≤ MachinePrefixSum.budget n totalBits+n+1 at sumPaid
  have denTotal : den.1.length ≤ totalBits := by
    unfold totalBits totalWidth clearWidth
    omega
  have nonzeroWidth : 1 ≤ totalBits := by
    unfold totalBits totalWidth clearWidth
    omega
  have comparePaid : enough.2 ≤ MachineNaturalCompare.wordBudget (2*totalBits) :=
    (MachineNaturalCompare.runWords_spec den.1 summed.1).2.trans
      (MachineNaturalCompare.wordBudget_mono (by omega))
  have targetPaid := target_paid summed.1 den.1 (show summed.1.length+1 ≤ 2*totalBits by omega)
    (show summed.1.length+den.1.length ≤ 2*totalBits by omega)
  change multiplier.2 ≤ _ at targetPaid
  have targetFit : multiplier.1.length ≤ totalBits+1 :=
    (target_fits summed.1 den.1).trans (Nat.add_le_add_right sumFit 1)
  have packedBits : packedWidth n width = totalBits+1+clearBits := by
    simp only [packedWidth,totalBits,totalWidth,clearBits,clearWidth]
    omega
  have joinFit (i : Fin n) : multiplier.1.length+(stored.get i).1.length ≤ packedWidth n width := by
    rw [packedBits]
    exact Nat.add_le_add targetFit (storedFit i)
  have scaledPaid : (∑ i : Fin n, (scaled.get i).2) ≤ n*productBudget (packedWidth n width) := by
    calc
      _ ≤ ∑ _i : Fin n, productBudget (packedWidth n width) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [scaled,Vector.get_ofFn]
        exact (product_spec _ _).2.trans (MachineCanonicalWordArithmetic.productBudget_mono (joinFit i))
      _ = _ := by simp
  let spent := den.2+(∑ i : Fin n, (stored.get i).2)+summed.2+enough.2+2*n+4
  have initial : spent ≤ MachineWordProduct.budget n (n*width+1)+
      n*(MachineNaturalDivision.budget clearBits+productBudget clearBits+2)+
      (MachinePrefixSum.budget n totalBits+n+1)+MachineNaturalCompare.wordBudget (2*totalBits)+2*n+4 := by
    unfold spent
    omega
  have exactPack : pack input =
      if enough.1 then (some ⟨summed.1,scaled.map Prod.fst⟩,spent+multiplier.2+(∑ i : Fin n, (scaled.get i).2)+n+2)
      else (none,spent) := rfl
  have exactBudget : budget n width =
      MachineWordProduct.budget n (n*width+1)+
      n*(MachineNaturalDivision.budget clearBits+productBudget clearBits+2)+
      (MachinePrefixSum.budget n totalBits+n+1)+MachineNaturalCompare.wordBudget (2*totalBits)+2*n+4+
      (MachineNaturalDifference.wordBudget (2*totalBits)+MachineNaturalDivision.budget (2*totalBits)+sumBudget (2*totalBits)+4)+
      n*productBudget (packedWidth n width)+n+2 := rfl
  rw [exactPack]
  rw [exactBudget]
  split
  · constructor
    · change spent+multiplier.2+(∑ i : Fin n, (scaled.get i).2)+n+2 ≤ _
      omega
    · intro ready found
      obtain rfl : (⟨summed.1,scaled.map Prod.fst⟩ : PackedWords n) = ready := Option.some.inj found
      refine ⟨sumFit.trans (by omega),fun i => ?_⟩
      simp only [Vector.get_map,scaled,Vector.get_ofFn]
      exact (product_fits _ _).trans (joinFit i)
  · constructor
    · change spent ≤ _
      omega
    · intro ready impossible
      cases impossible

end DirectedFlowCutGap.MachineRationalCyclePacking
