import DirectedFlowCutGap.MachinePrefixSum
import DirectedFlowCutGap.MachineNaturalDivision
import DirectedFlowCutGap.DirectNaturalView

/-! Compute a retained quotient and residue for each prefix word. The
prefix sums and the divisions share the same stored input words. -/
namespace DirectedFlowCutGap.MachinePrefixDivision

open BinaryArithmetic (Bits value)
open BinaryDivision (Division)
open MachineNaturalDivision (divide divide_value divide_paid)

def scan (initial denominator : Bits) (weights : List Bits) : List Division × ℕ :=
  let prefixes := MachinePrefixSum.scan initial weights
  let parts := prefixes.1.map (fun word => divide word denominator)
  (parts,prefixes.2+(parts.map Division.steps).sum+parts.length)

theorem scan_value (initial denominator : Bits) (weights : List Bits) :
    (scan initial denominator weights).1.map (fun part => (value part.quotient,value part.remainder)) =
      (List.scanl (·+·) (value initial) (weights.map value)).map
        (fun mass => (mass/value denominator,mass%value denominator)) := by
  rw [← MachinePrefixSum.scan_value]
  simp only [scan,List.map_map,Function.comp_def,(divide_value _ _).1,(divide_value _ _).2]

theorem scan_length (initial denominator : Bits) (weights : List Bits) :
    (scan initial denominator weights).1.length = weights.length+1 := by
  simp only [scan,List.length_map,MachinePrefixSum.scan_length]

theorem scan_at (initial denominator : Bits) (weights : List Bits) (i : Fin (weights.length+1)) :
    let part := (scan initial denominator weights).1[i.val]'(by simpa only [scan_length] using i.isLt)
    let prefixMass := value initial+((weights.map value).take i.val).sum
    (value part.quotient,value part.remainder) = (prefixMass/value denominator,prefixMass%value denominator) := by
  have folded (xs : List ℕ) (start : ℕ) : xs.foldl (·+·) start = start+xs.sum := by
    induction xs generalizing start with
    | nil => simp
    | cons a tail ih => simp only [List.foldl_cons,List.sum_cons,ih,Nat.add_assoc]
  let entries := (scan initial denominator weights).1.map (fun part => (value part.quotient,value part.remainder))
  have inside : i.val < entries.length := by simpa only [entries,List.length_map,scan_length] using i.isLt
  have same := List.getElem_of_eq (scan_value initial denominator weights) inside
  simpa only [entries,List.getElem_map,List.getElem_scanl,folded] using same

def budget (count width : ℕ) : ℕ :=
  MachinePrefixSum.budget count width+(count+1)*(MachineNaturalDivision.budget (2*width)+1)

theorem scan_paid {width : ℕ} (initial denominator : Bits) (weights : List Bits)
    (initialFits : initial.length ≤ width) (denFits : denominator.length ≤ width)
    (inputFits : ∀ word ∈ weights, word.length ≤ width) (totalFits : value initial+(weights.map value).sum < 2^width) :
    (scan initial denominator weights).2 ≤ budget weights.length width := by
  let prefixes := MachinePrefixSum.scan initial weights
  let parts := prefixes.1.map (fun word => divide word denominator)
  let fees := parts.map Division.steps
  have cost (fee : ℕ) (seen : fee ∈ fees) : fee ≤ MachineNaturalDivision.budget (2*width) := by
    obtain ⟨part,selected,rfl⟩ := List.mem_map.mp seen
    obtain ⟨word,chosen,rfl⟩ := List.mem_map.mp selected
    have room := MachinePrefixSum.scan_fits initial weights initialFits totalFits word chosen
    exact divide_paid word denominator (by omega)
  have count : parts.length = weights.length+1 := by
    simpa only [parts,List.length_map,prefixes] using MachinePrefixSum.scan_length initial weights
  have feeLength : fees.length = weights.length+1 := by simp only [fees,List.length_map,count]
  have feeBound : fees.sum ≤ (weights.length+1)*MachineNaturalDivision.budget (2*width) := by
    simpa only [feeLength,nsmul_eq_mul,Nat.cast_id] using List.sum_le_length_nsmul fees _ cost
  change prefixes.2+fees.sum+parts.length ≤ _
  rw [count]
  have prefixBound : prefixes.2 ≤ MachinePrefixSum.budget weights.length width :=
    MachinePrefixSum.scan_paid initial weights initialFits inputFits totalFits
  calc
    _ ≤ MachinePrefixSum.budget weights.length width+(weights.length+1)*MachineNaturalDivision.budget (2*width)+
        (weights.length+1) := Nat.add_le_add (Nat.add_le_add prefixBound feeBound) (Nat.le_refl _)
    _ = _ := by rw [budget,Nat.mul_add,Nat.mul_one,Nat.add_assoc]

theorem total_fits {width : ℕ} (weights : List Bits) (inputFits : ∀ word ∈ weights, word.length ≤ width) :
    (weights.map value).sum < 2^(width+weights.length.size) := by
  let count := weights.length
  let values := weights.map value
  have each (v : ℕ) (member : v ∈ values) : v ≤ 2^width := by
    obtain ⟨bits,seen,rfl⟩ := List.mem_map.mp member
    exact (BinaryArithmetic.value_lt bits).le.trans (Nat.pow_le_pow_right (by decide) (inputFits bits seen))
  have total : values.sum ≤ count*2^width := by
    simpa only [values,List.length_map,count,nsmul_eq_mul,Nat.cast_id] using List.sum_le_length_nsmul values _ each
  have strict : count*2^width < 2^(width+count.size) := by
    rw [Nat.pow_add,mul_comm (2^width)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.size_le.mp (Nat.le_refl count.size)) (Nat.two_pow_pos width)
  exact total.trans_lt strict

theorem scan_zero_paid {width : ℕ} (denominator : Bits) (weights : List Bits) (denFits : denominator.length ≤ width)
    (inputFits : ∀ word ∈ weights, word.length ≤ width) :
    (scan [] denominator weights).2 ≤ budget weights.length (width+weights.length.size) := by
  have mass : value []+(weights.map value).sum < 2^(width+weights.length.size) := by
    change 0+(weights.map value).sum < _
    rw [Nat.zero_add]
    exact total_fits weights inputFits
  have capacity : width ≤ width+weights.length.size := Nat.le_add_right _ _
  exact scan_paid [] denominator weights (Nat.zero_le _) (denFits.trans capacity)
    (fun word seen => (inputFits word seen).trans capacity) mass

theorem scan_word_width {width : ℕ} (denominator : Bits) (weights : List Bits)
    (inputFits : ∀ word ∈ weights, word.length ≤ width) {part : Division} (member : part ∈ (scan [] denominator weights).1) :
    part.quotient.length ≤ width+weights.length.size ∧ part.remainder.length ≤ width+weights.length.size := by
  obtain ⟨word,found,rfl⟩ := List.mem_map.mp member
  have room : word.length ≤ width+weights.length.size := by
    apply MachinePrefixSum.scan_fits [] weights (Nat.zero_le _) _ word found
    change 0+(weights.map value).sum < _
    rw [Nat.zero_add]
    exact total_fits weights inputFits
  have size := (Nat.size_le.mpr (BinaryArithmetic.value_lt word)).trans room
  obtain ⟨quotient,rest⟩ := MachineNaturalDivision.divide_words word denominator
  obtain ⟨_,_,oldQuotient,oldRest⟩ := BinaryDivision.divide_spec word denominator
  constructor
  · rw [quotient,oldQuotient]
    exact (Nat.size_le_size (Nat.div_le_self (value word) (value denominator))).trans size
  · rw [rest,oldRest]
    exact (Nat.size_le_size (Nat.mod_le (value word) (value denominator))).trans size

structure Table where
  parts : List Division
  decoded : List ℕ
  work : ℕ

def table (denominator : Bits) (weights : List Bits) : Table :=
  let reached := scan [] denominator weights
  let decoded := reached.1.map (fun part => DirectNaturalView.decode part.remainder)
  ⟨reached.1,decoded.map Prod.fst,reached.2+(decoded.map Prod.snd).sum+decoded.length⟩

def residues (denominator : Bits) (weights : List Bits) : List ℕ × ℕ :=
  let prepared := table denominator weights
  (prepared.decoded,prepared.work)

theorem residues_value (denominator : Bits) (weights : List Bits) :
    (residues denominator weights).1 =
      (List.scanl (·+·) 0 (weights.map value)).map (fun mass => mass%value denominator) := by
  have exactWords := congrArg (List.map Prod.snd) (scan_value [] denominator weights)
  have zero : value ([] : Bits) = 0 := rfl
  simpa only [residues,table,List.map_map,Function.comp_def,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,zero] using exactWords

theorem residues_length (denominator : Bits) (weights : List Bits) :
    (residues denominator weights).1.length = weights.length+1 := by
  simp only [residues,table,List.length_map,scan_length]

def residueBudget (count width : ℕ) : ℕ :=
  budget count (width+count.size)+(count+1)*(16*(width+1)^2+1)

theorem residues_paid {width : ℕ} (denominator : Bits) (weights : List Bits) (positive : 0 < value denominator)
    (denFits : denominator.length ≤ width) (inputFits : ∀ word ∈ weights, word.length ≤ width) :
    (residues denominator weights).2 ≤ residueBudget weights.length width := by
  let reached := scan [] denominator weights
  let decoded := reached.1.map (fun part => DirectNaturalView.decode part.remainder)
  let fees := decoded.map Prod.snd
  have each (fee : ℕ) (inside : fee ∈ fees) : fee ≤ 16*(width+1)^2 := by
    obtain ⟨item,selected,rfl⟩ := List.mem_map.mp inside
    obtain ⟨part,member,rfl⟩ := List.mem_map.mp selected
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp member
    let rest := (divide word denominator).remainder
    have fits : rest.length ≤ width := by
      change (divide word denominator).remainder.length ≤ width
      rw [(MachineNaturalDivision.divide_words word denominator).2,(BinaryDivision.divide_spec word denominator).2.2.2]
      exact Nat.size_le.mpr ((Nat.mod_lt _ positive).trans ((BinaryArithmetic.value_lt denominator).trans_le
        (Nat.pow_le_pow_right (by decide) denFits)))
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid rest).trans (by gcongr)
  have count : decoded.length = weights.length+1 := by simp only [decoded,List.length_map,reached,scan_length]
  have feesLength : fees.length = weights.length+1 := by simp only [fees,List.length_map,count]
  have feeBound : fees.sum ≤ (weights.length+1)*(16*(width+1)^2) := by
    simpa only [feesLength,nsmul_eq_mul,Nat.cast_id] using List.sum_le_length_nsmul fees _ each
  change reached.2+fees.sum+decoded.length ≤ _
  rw [count]
  calc
    _ ≤ budget weights.length (width+weights.length.size)+(weights.length+1)*(16*(width+1)^2)+(weights.length+1) :=
      Nat.add_le_add (Nat.add_le_add (scan_zero_paid denominator weights denFits inputFits) feeBound) (Nat.le_refl _)
    _ = _ := by rw [residueBudget,Nat.mul_add,Nat.mul_one,Nat.add_assoc]

end DirectedFlowCutGap.MachinePrefixDivision
