import DirectedFlowCutGap.MultiplePotentialBands
import DirectedFlowCutGap.BinaryNaturalView
import Batteries.Data.Vector.Lemmas
import DirectedFlowCutGap.MeasuredBandSchedule
import DirectedFlowCutGap.GroupedCutRows

/-! A clipped coordinate plus an in-period shift lies below twice the period.
Build all high-side bits with binary comparisons, then scan the original arcs. -/
namespace DirectedFlowCutGap.MeasuredClippedBandCut

open scoped BigOperators
open BinaryArithmetic (Bits value value_lt addCanonical canonical_values canonical_charges lessEqual lessEqual_spec)

private def high (period : Bits) (shift coordinate : Nat) : Bool × Nat :=
  let s := BinaryNaturalView.encode shift
  let x := BinaryNaturalView.encode coordinate
  let total := addCanonical s.1 x.1
  let passed := lessEqual period total.1
  (passed.1,s.2+x.2+total.2+passed.2+4)

private theorem high_value (period : Bits) (shift coordinate : Nat) :
    (high period shift coordinate).1 = true ↔ value period ≤ shift+coordinate := by
  simp only [high,lessEqual_spec,canonical_values,BinaryNaturalView.encode_value]

private theorem clipped_band {period shift coordinate : Nat}
    (validShift : shift < period) (clipped : coordinate ≤ period) :
    PotentialBandCut.band period shift coordinate = if period ≤ shift+coordinate then 1 else 0 := by
  unfold PotentialBandCut.band
  split
  · rename_i crossed
    apply Nat.div_eq_of_lt_le <;> omega
  · rename_i below
    exact Nat.div_eq_of_lt (by omega)

private def highBudget (width : Nat) : Nat :=
  32*(width+1)^2+32*(width+2)+17*(width+2)+4

private theorem high_paid {period : Bits} {shift coordinate width : Nat}
    (periodWidth : period.length ≤ width) (validShift : shift < value period)
    (clipped : coordinate ≤ value period) :
    (high period shift coordinate).2 ≤ highBudget width := by
  let s := BinaryNaturalView.encode shift
  let x := BinaryNaturalView.encode coordinate
  let total := addCanonical s.1 x.1
  have periodSize := (Nat.size_le.mpr (value_lt period)).trans periodWidth
  have shiftSize := (Nat.size_le_size validShift.le).trans periodSize
  have coordSize := (Nat.size_le_size clipped).trans periodSize
  have shiftWidth : s.1.length ≤ width := by
    simpa only [s,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using shiftSize
  have coordWidth : x.1.length ≤ width := by
    simpa only [x,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using coordSize
  have first := (BinaryNaturalView.encode_paid shift).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right shiftSize 1) 2))
  have second := (BinaryNaturalView.encode_paid coordinate).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right coordSize 1) 2))
  have plus := (canonical_charges shiftWidth coordWidth).1
  have totalFit : total.1.length ≤ width+1 := by
    rw [(canonical_values s.1 x.1).2.2.1]
    apply Nat.size_le.mpr
    rw [Nat.pow_succ]
    have leS := (value_lt s.1).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) shiftWidth)
    have leX := (value_lt x.1).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) coordWidth)
    omega
  have scan := (lessEqual_spec period total.1).2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le (periodWidth.trans (Nat.le_succ _)) totalFit) 1))
  change s.2 ≤ _ at first
  change x.2 ≤ _ at second
  change total.2 ≤ _ at plus
  change s.2+x.2+total.2+(lessEqual period total.1).2+4 ≤ _
  unfold highBudget
  omega

/-- Materialize the bit for every vertex once. The recorded fee contains
the binary arithmetic and a fixed charge per retained arc lookup. -/
def cut {n : Nat} (A : Vector (Vector Bool n) n) (positions : Fin n → Nat)
    (period : Bits) (shift : Nat) : Finset (Fin n × Fin n) × Nat :=
  let flags := Vector.ofFn fun v => high period shift (positions v)
  let chosen := Finset.univ.filter fun e : Fin n × Fin n =>
    A[e.1.val][e.2.val] && !(flags.get e.1).1 && (flags.get e.2).1
  (chosen,(∑ v : Fin n,(flags.get v).2)+10*n*n+n+4)

theorem cut_value {n : Nat} (A : Vector (Vector Bool n) n) (positions : Fin n → Nat)
    (period : Bits) (shift : Nat) (validShift : shift < value period)
    (clipped : ∀ v, positions v ≤ value period) :
    (cut A positions period shift).1 = PotentialBandCut.cut A positions (value period) shift := by
  ext e
  simp only [cut,PotentialBandCut.cut,Finset.mem_filter,Finset.mem_univ,true_and,
    Vector.get_ofFn,Bool.and_eq_true,Bool.not_eq_true']
  rw [clipped_band validShift (clipped e.1),clipped_band validShift (clipped e.2)]
  have test (v : Fin n) : (high period shift (positions v)).1 = decide (value period ≤ shift+positions v) :=
    Bool.eq_iff_iff.mpr (by simp only [high_value,decide_eq_true_eq])
  rw [test,test]
  by_cases l : value period ≤ shift+positions e.1 <;>
    by_cases r : value period ≤ shift+positions e.2 <;> simp [l,r]

theorem cut_paid {n width : Nat} (A : Vector (Vector Bool n) n) (positions : Fin n → Nat)
    (period : Bits) (shift : Nat) (widthFit : period.length ≤ width) (validShift : shift < value period)
    (clipped : ∀ v, positions v ≤ value period) :
    (cut A positions period shift).2 ≤ n*highBudget width+10*n*n+n+4 := by
  have paid : (∑ v : Fin n,(high period shift (positions v)).2) ≤ n*highBudget width :=
    (Finset.sum_le_sum (fun v _ => high_paid widthFit validShift (clipped v))).trans_eq (by simp)
  simp only [cut,Vector.get_ofFn]
  omega

/-- Each group uses one retained vector of high-side bits. Scan the original
arc bank once and test those vectors for an increasing band. -/
def shiftedRows {n k : Nat} (A : Vector (Vector Bool n) n) (positions : Fin k → Fin n → Nat)
    (period : Bits) (shift : Fin k → Nat) : GroupedCutRows n × Nat :=
  let flags := Vector.ofFn fun j : Fin k => Vector.ofFn fun v : Fin n => high period (shift j) (positions j v)
  let chosen := GroupedCutRows.select fun e : Fin n × Fin n =>
    A[e.1.val][e.2.val] && (List.finRange k).any (fun j =>
      !((flags.get j).get e.1).1 && ((flags.get j).get e.2).1)
  (chosen,(∑ j : Fin k, ∑ v : Fin n, ((flags.get j).get v).2)+n*n*(12*k+8)+k*n+4)

def shiftedCut {n k : Nat} (A : Vector (Vector Bool n) n) (positions : Fin k → Fin n → Nat)
    (period : Bits) (shift : Fin k → Nat) : Finset (Fin n × Fin n) × Nat :=
  let row := shiftedRows A positions period shift
  (row.1.edges,row.2)

theorem shiftedCut_value {n k : Nat} (A : Vector (Vector Bool n) n) (positions : Fin k → Fin n → Nat)
    (period : Bits) (shift : Fin k → Nat) (validShift : ∀ j, shift j < value period)
    (clipped : ∀ j v, positions j v ≤ value period) :
    (shiftedCut A positions period shift).1 =
      Finset.univ.biUnion (fun j => PotentialBandCut.cut A (positions j) (value period) (shift j)) := by
  ext e
  simp only [shiftedCut,shiftedRows,GroupedCutRows.select_mem,PotentialBandCut.cut,
    Finset.mem_filter,Finset.mem_univ,true_and,
    Vector.get_ofFn,Finset.mem_biUnion,Bool.and_eq_true,List.any_eq_true,List.mem_finRange,Bool.not_eq_true']
  constructor
  · rintro ⟨actual,⟨j,lowFlag,highFlag⟩⟩
    refine ⟨j,⟨?_,?_⟩⟩
    · exact actual
    · rw [clipped_band (validShift j) (clipped j e.1),clipped_band (validShift j) (clipped j e.2)]
      have low : ¬value period ≤ shift j+positions j e.1 :=
        fun h => by
          have impossible : true = false := ((high_value _ _ _).mpr h).symm.trans lowFlag
          cases impossible
      have high := (high_value _ _ _).mp highFlag
      simp [low,high]
  · rintro ⟨j,actual,edge⟩
    rw [clipped_band (validShift j) (clipped j e.1),clipped_band (validShift j) (clipped j e.2)] at edge
    have low : (high period (shift j) (positions j e.1)).1 = false := by
      have fail : ¬value period ≤ shift j+positions j e.1 := by
        intro h
        by_cases later : value period ≤ shift j+positions j e.2 <;> simp [h,later] at edge
      exact Bool.eq_false_iff.mpr (fun yes => fail ((high_value _ _ _).mp yes))
    have high : (high period (shift j) (positions j e.2)).1 = true := by
      apply (high_value _ _ _).mpr
      by_contra h
      by_cases earlier : value period ≤ shift j+positions j e.1 <;> simp [h,earlier] at edge
    exact ⟨actual,j,low,high⟩

def shiftedCutBudget (n k width : Nat) : Nat :=
  k*n*highBudget width+n*n*(12*k+8)+k*n+4

theorem shiftedCutBudget_mono {n m k l width limit : Nat} (vertices : n ≤ m)
    (groups : k ≤ l) (fits : width ≤ limit) :
    shiftedCutBudget n k width ≤ shiftedCutBudget m l limit := by
  unfold shiftedCutBudget highBudget
  gcongr

theorem shiftedCut_paid {n k width : Nat} (A : Vector (Vector Bool n) n) (positions : Fin k → Fin n → Nat)
    (period : Bits) (shift : Fin k → Nat) (widthFit : period.length ≤ width)
    (validShift : ∀ j, shift j < value period)
    (clipped : ∀ j v, positions j v ≤ value period) :
    (shiftedCut A positions period shift).2 ≤ shiftedCutBudget n k width := by
  have paid : (∑ j : Fin k, ∑ v : Fin n,(high period (shift j) (positions j v)).2) ≤ k*n*highBudget width := by
    calc
      _ ≤ ∑ _j : Fin k, ∑ _v : Fin n, highBudget width :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun v _ => high_paid widthFit (validShift j) (clipped j v)))
      _ = _ := by simp [Nat.mul_assoc]
  simp only [shiftedCut,shiftedRows,Vector.get_ofFn,shiftedCutBudget]
  omega

def unionRows {n k : Nat} (A : Vector (Vector Bool n) n) (positions : Fin k → Fin n → Nat)
    (period : Bits) (shift : Nat) : GroupedCutRows n × Nat :=
  shiftedRows A positions period (fun _ => shift)

def unionCut {n k : Nat} (A : Vector (Vector Bool n) n) (positions : Fin k → Fin n → Nat)
    (period : Bits) (shift : Nat) : Finset (Fin n × Fin n) × Nat :=
  let row := unionRows A positions period shift
  (row.1.edges,row.2)

theorem unionCut_value {n k : Nat} (A : Vector (Vector Bool n) n) (positions : Fin k → Fin n → Nat)
    (period : Bits) (shift : Nat) (validShift : shift < value period)
    (clipped : ∀ j v, positions j v ≤ value period) :
    (unionCut A positions period shift).1 = MultiplePotentialBands.unionCut A positions (value period) shift :=
  shiftedCut_value A positions period (fun _ => shift) (fun _ => validShift) clipped

theorem unionCut_paid {n k width : Nat} (A : Vector (Vector Bool n) n) (positions : Fin k → Fin n → Nat)
    (period : Bits) (shift : Nat) (widthFit : period.length ≤ width) (validShift : shift < value period)
    (clipped : ∀ j v, positions j v ≤ value period) :
    (unionCut A positions period shift).2 ≤ k*n*highBudget width+n*n*(12*k+8)+k*n+4 :=
  shiftedCut_paid A positions period (fun _ => shift) widthFit (fun _ => validShift) clipped

private def schedule {n k : Nat} (P : Fin k → Fin n → Nat) (period : Nat) : List Nat :=
  FloorFrequencyFamily.family (PotentialBandCut.breaks (MultiplePotentialBands.flattened P) period) period
    (PotentialBandCut.gapFrequency (MultiplePotentialBands.flattened P) period)

private theorem valid_shift {n k period shift : Nat} (P : Fin k → Fin n → Nat) (positive : 0 < period)
    (listed : shift ∈ schedule P period) : shift < period :=
  PotentialBandCut.break_lt positive (FloorFrequencyFamily.member_support listed)

private theorem schedule_length {n k period : Nat} (A : Vector (Vector Bool n) n)
    (P : Fin k → Fin n → Nat) (positive : 0 < period) :
    (schedule P period).length ≤ 2*(k*n+1) := by
  simpa only [MultiplePotentialBands.family,List.length_map,schedule] using
    (MultiplePotentialBands.horizon A P positive).2

private def emitRows {n k : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (shifts : List Nat) : List (GroupedCutRows n) × Nat :=
  let emitted := shifts.map (unionRows A P period)
  (emitted.map Prod.fst, (emitted.map fun x => x.2+4).sum+1)

private def emit {n k : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (shifts : List Nat) : List (Finset (Fin n × Fin n)) × Nat :=
  let emitted := emitRows A P period shifts
  (emitted.1.map GroupedCutRows.edges,emitted.2)

private theorem emit_value {n k : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (shifts : List Nat) (valid : ∀ r ∈ shifts, r < value period)
    (clipped : ∀ j v, P j v ≤ value period) :
    (emit A P period shifts).1 = shifts.map (MultiplePotentialBands.unionCut A P (value period)) := by
  simp only [emit,emitRows,List.map_map]
  apply List.map_congr_left
  intro shift listed
  exact unionCut_value A P period shift (valid shift listed) clipped

private theorem sum_cap {A : Type} (cost : A → Nat) (xs : List A) {cap : Nat}
    (bounded : ∀ x ∈ xs, cost x ≤ cap) : (xs.map cost).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := bounded x List.mem_cons_self
    have rest := ih (fun a h => bounded a (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem emit_paid {n k width : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (fits : period.length ≤ width) (shifts : List Nat)
    (valid : ∀ r ∈ shifts, r < value period) (clipped : ∀ j v, P j v ≤ value period) :
    (emit A P period shifts).2 ≤ shifts.length*(k*n*highBudget width+n*n*(12*k+8)+k*n+8)+1 := by
  let cap := k*n*highBudget width+n*n*(12*k+8)+k*n+8
  have total := sum_cap (fun shift => (unionCut A P period shift).2+4) shifts (cap:=cap) (by
    intro shift active
    have paid := unionCut_paid A P period shift fits (valid shift active) clipped
    unfold cap
    omega)
  simpa only [emit,emitRows,List.map_map,Function.comp_def,cap,unionCut] using Nat.add_le_add_right total 1

private def retainedCoordinates {n k : Nat} (P : Fin k → Fin n → Nat) : Vector Nat (k*n) :=
  (Vector.ofFn fun j => Vector.ofFn (P j)).flatten

private theorem retainedCoordinates_value {n k : Nat} (P : Fin k → Fin n → Nat) :
    (retainedCoordinates P).get = MultiplePotentialBands.flattened P := by
  funext i
  simp only [retainedCoordinates,Vector.get_eq_getElem,Vector.getElem_flatten,Vector.getElem_ofFn]
  rfl

private theorem retainedCoordinates_clipped {n k period : Nat} (P : Fin k → Fin n → Nat)
    (clipped : ∀ j v, P j v ≤ period) (i : Fin (k*n)) :
    (retainedCoordinates P).get i ≤ period := by
  rw [retainedCoordinates_value]
  exact clipped _ _

private def layoutWork (n k : Nat) : Nat := 6*k*n+2*k+4

/-- Compute the ordered shift schedule and record the binary work in both
schedule construction and the union-cut scans. -/
def familyRows {n k : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period) :
    List (GroupedCutRows n) × Nat :=
  let coordinates := retainedCoordinates P
  let shifts := MeasuredBandSchedule.schedule period periodValue periodEq coordinates.get
    positive (retainedCoordinates_clipped P clipped)
  let cuts := emitRows A P period shifts.1
  (cuts.1,layoutWork n k+shifts.2+cuts.2+2)

def family {n k : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period) :
    List (Finset (Fin n × Fin n)) × Nat :=
  let rows := familyRows A P period periodValue periodEq positive clipped
  (rows.1.map GroupedCutRows.edges,rows.2)

theorem familyRows_project {n k : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period) :
    (familyRows A P period periodValue periodEq positive clipped).1.map GroupedCutRows.edges =
      (family A P period periodValue periodEq positive clipped).1 := rfl

theorem family_value {n k : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (clipped : ∀ j v, P j v ≤ value period) :
    (family A P period periodValue periodEq positive clipped).1 = MultiplePotentialBands.family A P (value period) := by
  change (emit A P period
    (MeasuredBandSchedule.schedule period periodValue periodEq _ positive
      (retainedCoordinates_clipped P clipped)).1).1 = _
  rw [MeasuredBandSchedule.schedule_value,retainedCoordinates_value]
  exact emit_value A P period (schedule P (value period)) (fun _ => valid_shift P positive) clipped

def budget (n k width : Nat) : Nat :=
  layoutWork n k+MeasuredBandSchedule.budget (k*n) width+
    (2*(k*n+1)*(k*n*highBudget width+n*n*(12*k+8)+k*n+8)+1)+2

theorem budget_mono {n m k l width limit : Nat} (vertices : n ≤ m) (groups : k ≤ l)
    (fits : width ≤ limit) : budget n k width ≤ budget m l limit := by
  have shifts := MeasuredBandSchedule.budget_mono (Nat.mul_le_mul groups vertices) fits
  unfold budget highBudget layoutWork
  gcongr

theorem family_paid {n k width : Nat} (A : Vector (Vector Bool n) n) (P : Fin k → Fin n → Nat)
    (period : Bits) (periodValue : Nat) (periodEq : periodValue = value period)
    (positive : 0 < value period) (fits : period.length ≤ width)
    (clipped : ∀ j v, P j v ≤ value period) :
    (family A P period periodValue periodEq positive clipped).2 ≤ budget n k width := by
  let shifts := MeasuredBandSchedule.schedule period periodValue periodEq (retainedCoordinates P).get
    positive (retainedCoordinates_clipped P clipped)
  have shiftEq : shifts.1 = schedule P (value period) := by
    change (MeasuredBandSchedule.schedule period periodValue periodEq _ positive
      (retainedCoordinates_clipped P clipped)).1 = _
    rw [MeasuredBandSchedule.schedule_value,retainedCoordinates_value]
    rfl
  have valid : ∀ r ∈ shifts.1, r < value period := by
    rw [shiftEq]
    exact fun _ => valid_shift P positive
  have cap := schedule_length A P positive
  rw [← shiftEq] at cap
  have build := MeasuredBandSchedule.schedule_paid period periodValue periodEq _ positive
    (retainedCoordinates_clipped P clipped) fits
  have scans := (emit_paid A P period fits shifts.1 valid clipped).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) 1)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left build _) scans) 2

end DirectedFlowCutGap.MeasuredClippedBandCut
