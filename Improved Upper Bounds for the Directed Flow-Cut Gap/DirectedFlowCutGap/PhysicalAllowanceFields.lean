import DirectedFlowCutGap.AddressedReadOnlyWords
import DirectedFlowCutGap.BinaryVectorAccess
import DirectedFlowCutGap.MeasuredGridIndexSplit
import DirectedFlowCutGap.RationalEdgeThresholds

/-! Keep adjacency flags and the original rational fields in reusable
addressed storage during allowance checks. -/
namespace DirectedFlowCutGap.PhysicalAllowanceFields

open scoped BigOperators
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open BinaryRational (Fraction StoredBounded)
open CachedReferenceExecution (FastState)

variable {n : Nat}

private structure RawFields where
  flag : Bits
  numerator : Bits
  denominator : Bits

private def cell (A : Adjacency n) (w : Weights n) (i : Fin (n*n)) : RawFields × Nat :=
  let coordinates := MeasuredGridIndexSplit.split i
  let flag := BinaryVectorAccess.readMatrix A coordinates.1.1 coordinates.1.2
  let fraction := BinaryVectorAccess.readMatrix w coordinates.1.1 coordinates.1.2
  (⟨[flag.1],fraction.1.num,fraction.1.den⟩,coordinates.2+flag.2+fraction.2+8)

private def flatten (A : Adjacency n) (w : Weights n) : Vector RawFields (n*n) × Nat :=
  let cells := Vector.ofFn (cell A w)
  (cells.map Prod.fst, (∑ i : Fin (n*n), (cells.get i).2)+4*n*n+4)

private theorem flatten_value (A : Adjacency n) (w : Weights n) (i : Fin (n*n)) :
    let e := finProdFinEquiv.symm i
    (flatten A w).1[i.val] = ⟨[A[e.1.val][e.2.val]],w[e.1.val][e.2.val].num,w[e.1.val][e.2.val].den⟩ := by
  simp only [flatten,Vector.getElem_map,Vector.getElem_ofFn,cell,MeasuredGridIndexSplit.split_value,
    BinaryVectorAccess.readMatrix_value]

private def layoutBudget (n width : Nat) : Nat :=
  n*n*(MeasuredGridIndexSplit.budget width+4*BinaryVectorAccess.budget width+8)+4*n*n+4

private theorem flatten_paid (A : Adjacency n) (w : Weights n) {width : Nat} (dim : n.size ≤ width) :
    (flatten A w).2 ≤ layoutBudget n width := by
  let tariff := MeasuredGridIndexSplit.budget width+4*BinaryVectorAccess.budget width+8
  have each (i : Fin (n*n)) : (cell A w i).2 ≤ tariff := by
    let coordinate := MeasuredGridIndexSplit.split i
    have splitPaid : coordinate.2 ≤ MeasuredGridIndexSplit.budget width := MeasuredGridIndexSplit.split_paid i dim
    have flagPaid := BinaryVectorAccess.readMatrix_paid A coordinate.1.1 coordinate.1.2 dim dim
    have weightPaid := BinaryVectorAccess.readMatrix_paid w coordinate.1.1 coordinate.1.2 dim dim
    change coordinate.2+(BinaryVectorAccess.readMatrix A coordinate.1.1 coordinate.1.2).2+
      (BinaryVectorAccess.readMatrix w coordinate.1.1 coordinate.1.2).2+8 ≤ _
    unfold tariff
    omega
  have total :
      (∑ i : Fin (n*n), (cell A w i).2) ≤ n*n*tariff := by
    calc
      _ ≤ ∑ _i : Fin (n*n), tariff := Finset.sum_le_sum (fun i _ => each i)
      _ = _ := by simp
  simp only [flatten,Vector.get_eq_getElem,Vector.getElem_ofFn]
  exact Nat.add_le_add_right (Nat.add_le_add_right total _) _

structure Store where
  flags : FastState 1
  numerators : FastState 1
  denominators : FastState 1

def prepare (A : Adjacency n) (w : Weights n) : Store × Nat :=
  let words := flatten A w
  let flags := AddressedReadOnlyWords.prepare (words.1.map RawFields.flag)
  let numerators := AddressedReadOnlyWords.prepare (words.1.map RawFields.numerator)
  let denominators := AddressedReadOnlyWords.prepare (words.1.map RawFields.denominator)
  (⟨flags.1,numerators.1,denominators.1⟩,words.2+flags.2+numerators.2+denominators.2+12*n*n+8)

def prepareBudget (n width : Nat) : Nat :=
  layoutBudget n width+AddressedReadOnlyWords.prepareBudget (n*n) 1+
    2*AddressedReadOnlyWords.prepareBudget (n*n) width+12*n*n+8

theorem prepare_paid (A : Adjacency n) (w : Weights n) {width : Nat} (dim : n.size ≤ width)
    (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (prepare A w).2 ≤ prepareBudget n width := by
  let words := (flatten A w).1
  have flagWidth (i : Fin (n*n)) : ((words.map RawFields.flag)[i.val]).length ≤ 1 := by
    simp only [words,Vector.getElem_map,flatten_value,List.length_singleton,le_rfl]
  have numWidth (i : Fin (n*n)) : ((words.map RawFields.numerator)[i.val]).length ≤ width := by
    simpa only [words,Vector.getElem_map,flatten_value] using
      (sizes (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).1
  have denWidth (i : Fin (n*n)) : ((words.map RawFields.denominator)[i.val]).length ≤ width := by
    simpa only [words,Vector.getElem_map,flatten_value] using
      (sizes (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).2
  have packed := flatten_paid A w dim
  have flags := AddressedReadOnlyWords.prepare_paid _ flagWidth
  have num := AddressedReadOnlyWords.prepare_paid _ numWidth
  have den := AddressedReadOnlyWords.prepare_paid _ denWidth
  change (flatten A w).2+(AddressedReadOnlyWords.prepare (words.map RawFields.flag)).2+
    (AddressedReadOnlyWords.prepare (words.map RawFields.numerator)).2+
    (AddressedReadOnlyWords.prepare (words.map RawFields.denominator)).2+12*n*n+8 ≤ _
  unfold prepareBudget
  omega

/-- Pack the original row-major rational vector without a length-matrix
round trip. The graph flags are consumed in their existing row order. -/
def prepareFlat (A : Adjacency n) (w : Vector Fraction (n*n)) : Store × Nat :=
  let flags := AddressedReadOnlyWords.prepare (A.flatten.map (fun flag => [flag]))
  let numerators := AddressedReadOnlyWords.prepare (w.map Fraction.num)
  let denominators := AddressedReadOnlyWords.prepare (w.map Fraction.den)
  (⟨flags.1,numerators.1,denominators.1⟩,flags.2+numerators.2+denominators.2+12*n*n+8)

private theorem flat_position {V : Type} (rows : Vector (Vector V n) n) (i : Fin (n*n)) :
    let coordinate := finProdFinEquiv.symm i
    rows.flatten[i.val] = rows[coordinate.1.val][coordinate.2.val] := by
  rw [Vector.getElem_flatten]
  rfl

private theorem prepareFlat_refines (A : Adjacency n) (w : Weights n) :
    ((prepareFlat A w.flatten).1,(flatten A w).2+(prepareFlat A w.flatten).2) = prepare A w := by
  have flags : A.flatten.map (fun flag => [flag]) = (flatten A w).1.map RawFields.flag := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map,flatten_value A w ⟨i,hi⟩,flat_position A ⟨i,hi⟩]
  have numerators : w.flatten.map Fraction.num = (flatten A w).1.map RawFields.numerator := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map,flatten_value A w ⟨i,hi⟩,flat_position w ⟨i,hi⟩]
  have denominators : w.flatten.map Fraction.den = (flatten A w).1.map RawFields.denominator := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map,flatten_value A w ⟨i,hi⟩,flat_position w ⟨i,hi⟩]
  simp only [prepareFlat,prepare,flags,numerators,denominators,Nat.add_assoc]

theorem prepareFlat_state (A : Adjacency n) (w : Weights n) :
    (prepareFlat A w.flatten).1 = (prepare A w).1 := by
  simpa only using congrArg (fun prepared : Store × Nat => prepared.1) (prepareFlat_refines A w)

theorem prepareFlat_le (A : Adjacency n) (w : Weights n) :
    (prepareFlat A w.flatten).2 ≤ (prepare A w).2 := by
  rw [← congrArg Prod.snd (prepareFlat_refines A w)]
  exact Nat.le_add_left _ _

def prepareFlatBudget (n width : Nat) : Nat :=
  AddressedReadOnlyWords.prepareBudget (n*n) 1+
    2*AddressedReadOnlyWords.prepareBudget (n*n) width+12*n*n+8

theorem prepareFlat_paid (A : Adjacency n) (w : Vector Fraction (n*n)) {width : Nat}
    (sizes : ∀ i : Fin (n*n), StoredBounded w[i.val] width) :
    (prepareFlat A w).2 ≤ prepareFlatBudget n width := by
  have flagWidth (i : Fin (n*n)) : ((A.flatten.map (fun flag => [flag]))[i.val]).length ≤ 1 := by simp
  have numWidth (i : Fin (n*n)) : ((w.map Fraction.num)[i.val]).length ≤ width := by
    simpa only [Vector.getElem_map] using (sizes i).1
  have denWidth (i : Fin (n*n)) : ((w.map Fraction.den)[i.val]).length ≤ width := by
    simpa only [Vector.getElem_map] using (sizes i).2
  have flagPaid := AddressedReadOnlyWords.prepare_paid _ flagWidth
  have numPaid := AddressedReadOnlyWords.prepare_paid _ numWidth
  have denPaid := AddressedReadOnlyWords.prepare_paid _ denWidth
  unfold prepareFlatBudget prepareFlat
  dsimp only
  omega

def flag (store : Store) (i : Fin (n*n)) : Bool × Nat :=
  let queried := AddressedReadOnlyWords.read store.flags i
  ((queried.1.getD []).headD false,queried.2+4)

private def restore (num den : Option Bits × Nat) : Option Fraction × Nat :=
  match num.1, den.1 with
  | some a,some b =>
    let decoded := BinaryNaturalView.decode b
    let charge := num.2+den.2+decoded.2+8
    if positive : 0 < decoded.1 then
      (some ⟨a,b,by simpa only [decoded,BinaryNaturalView.decode_value] using positive⟩,charge)
    else (none,charge)
  | _,_ => (none,num.2+den.2+4)

def fraction (store : Store) (i : Fin (n*n)) : Option Fraction × Nat :=
  restore (AddressedReadOnlyWords.read store.numerators i) (AddressedReadOnlyWords.read store.denominators i)

def flagBudget (n : Nat) : Nat := AddressedReadOnlyWords.readBudget (n*n) 1+4

def fractionBudget (n width : Nat) : Nat :=
  2*AddressedReadOnlyWords.readBudget (n*n) width+16*(width+1)^2+8

theorem flag_spec (A : Adjacency n) (w : Weights n) (i : Fin (n*n)) :
    let e := finProdFinEquiv.symm i
    (flag (prepare A w).1 i).1 = A[e.1.val][e.2.val] ∧
      (flag (prepare A w).1 i).2 ≤ flagBudget n := by
  let words := (flatten A w).1.map RawFields.flag
  have fits (j : Fin (n*n)) : words[j.val].length ≤ 1 := by
    simp only [words,Vector.getElem_map,flatten_value,List.length_singleton,le_rfl]
  obtain ⟨found,paid⟩ := AddressedReadOnlyWords.read_spec words i fits
  have readback : (AddressedReadOnlyWords.read (prepare A w).1.flags i).1 =
      some [A[(finProdFinEquiv.symm i).1.val][(finProdFinEquiv.symm i).2.val]] := by
    simpa only [prepare,words,Vector.getElem_map,flatten_value] using found
  refine ⟨?_,Nat.add_le_add_right paid 4⟩
  simp only [flag,readback,Option.getD_some,List.headD_cons]

theorem fraction_spec (A : Adjacency n) (w : Weights n) (i : Fin (n*n)) {width : Nat}
    (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    let e := finProdFinEquiv.symm i
    (fraction (prepare A w).1 i).1 = some w[e.1.val][e.2.val] ∧
      (fraction (prepare A w).1 i).2 ≤ fractionBudget n width := by
  let fields := (flatten A w).1
  let e : Fin n × Fin n := finProdFinEquiv.symm i
  let price := w[e.1.val][e.2.val]
  have numWidth (j : Fin (n*n)) : ((fields.map RawFields.numerator)[j.val]).length ≤ width := by
    simpa only [fields,Vector.getElem_map,flatten_value] using
      (sizes (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).1
  have denWidth (j : Fin (n*n)) : ((fields.map RawFields.denominator)[j.val]).length ≤ width := by
    simpa only [fields,Vector.getElem_map,flatten_value] using
      (sizes (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).2
  obtain ⟨num,paidNum⟩ := AddressedReadOnlyWords.read_spec (fields.map RawFields.numerator) i numWidth
  obtain ⟨den,paidDen⟩ := AddressedReadOnlyWords.read_spec (fields.map RawFields.denominator) i denWidth
  let numerator := AddressedReadOnlyWords.read (prepare A w).1.numerators i
  let denominator := AddressedReadOnlyWords.read (prepare A w).1.denominators i
  have readNum : numerator.1 = some price.num := by
    simpa only [numerator,prepare,price,e,fields,Vector.getElem_map,flatten_value] using num
  have readDen : denominator.1 = some price.den := by
    simpa only [denominator,prepare,price,e,fields,Vector.getElem_map,flatten_value] using den
  have positive : 0 < (BinaryNaturalView.decode price.den).1 := by
    simpa only [BinaryNaturalView.decode_value] using price.den_pos
  have decoded := (BinaryNaturalView.decode_paid price.den).trans
    (show 16*(price.den.length+1)^2 ≤ 16*(width+1)^2 from by gcongr; exact (sizes e.1 e.2).2)
  change (restore numerator denominator).1 = some price ∧ (restore numerator denominator).2 ≤ _
  simp only [restore,readNum,readDen,dite_eq_left positive]
  constructor
  · cases price
    trivial
  · change numerator.2 ≤ _ at paidNum
    change denominator.2 ≤ _ at paidDen
    unfold fractionBudget
    omega

theorem prepareBudget_mono {n m w W : Nat} (dim : n ≤ m) (width : w ≤ W) :
    prepareBudget n w ≤ prepareBudget m W := by
  have square := Nat.mul_le_mul dim dim
  have flags := AddressedReadOnlyWords.prepareBudget_mono square (le_refl 1)
  have fields := AddressedReadOnlyWords.prepareBudget_mono square width
  unfold prepareBudget layoutBudget MeasuredGridIndexSplit.budget BinaryVectorAccess.budget
  gcongr

theorem flagBudget_mono {n m : Nat} (dim : n ≤ m) : flagBudget n ≤ flagBudget m :=
  Nat.add_le_add_right (AddressedReadOnlyWords.readBudget_mono (Nat.mul_le_mul dim dim) (le_refl 1)) 4

theorem fractionBudget_mono {n m w W : Nat} (dim : n ≤ m) (width : w ≤ W) :
    fractionBudget n w ≤ fractionBudget m W := by
  have fields := AddressedReadOnlyWords.readBudget_mono (Nat.mul_le_mul dim dim) width
  unfold fractionBudget
  gcongr

end DirectedFlowCutGap.PhysicalAllowanceFields
