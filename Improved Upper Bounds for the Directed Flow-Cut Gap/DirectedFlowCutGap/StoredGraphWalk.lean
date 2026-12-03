import DirectedFlowCutGap.StoredWalkRead
import DirectedFlowCutGap.PhysicalAllowanceFields

/-! Run the retained binary walk recurrence using the original graph fields
from physical addressed storage. Each inspected ordered pair pays for its
binary flat address and reached field reads. -/
namespace DirectedFlowCutGap.StoredGraphWalk

open BinaryArithmetic (Bits value mulCanonical addCanonical canonical_values canonical_charges)
open BinaryNaturalView (encode encode_bits encode_value encode_paid decode decode_value decode_paid)
open BinaryFractionalWalkOracle (Adjacency Table adjacent)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights cost)
open PhysicalAllowanceFields (Store flag fraction)

variable {n : Nat}

/-- Compute a square row-major address with charged binary arithmetic. -/
def flatIndex (u v : Fin n) : Fin (n*n) × Nat :=
  let row := encode u.val
  let dimension := encode n
  let col := encode v.val
  let product := mulCanonical dimension.1 row.1
  let offset := addCanonical col.1 product.1
  let decoded := decode offset.1
  let index : Fin (n*n) := ⟨decoded.1,by
    change (decode (addCanonical (encode v.val).1 (mulCanonical (encode n).1 (encode u.val).1).1).1).1 < n*n
    rw [decode_value,(canonical_values ..).1,(canonical_values ..).2.1,encode_value,encode_value,encode_value]
    exact (finProdFinEquiv (u,v)).isLt⟩
  (index,row.2+dimension.2+col.2+product.2+offset.2+decoded.2+12)

theorem flatIndex_value (u v : Fin n) : (flatIndex u v).1 = finProdFinEquiv (u,v) := by
  apply Fin.ext
  change (decode (addCanonical (encode v.val).1 (mulCanonical (encode n).1 (encode u.val).1).1).1).1 = _
  rw [decode_value,(canonical_values ..).1,(canonical_values ..).2.1,encode_value,encode_value,encode_value]
  rfl

def indexBudget (width : Nat) : Nat :=
  560*(width+1)^2+32*(3*width+3)+16*(4*width+3)^2+12

theorem flatIndex_paid (u v : Fin n) {width : Nat} (dimensionFits : n.size ≤ width) :
    (flatIndex u v).2 ≤ indexBudget width := by
  let row := encode u.val
  let dimension := encode n
  let col := encode v.val
  let product := mulCanonical dimension.1 row.1
  let offset := addCanonical col.1 product.1
  have rowFits : u.val.size ≤ width := (Nat.size_le_size u.isLt.le).trans dimensionFits
  have colFits : v.val.size ≤ width := (Nat.size_le_size v.isLt.le).trans dimensionFits
  have rowWidth : row.1.length ≤ width := by simpa only [row,encode_bits,Nat.size_eq_bits_len] using rowFits
  have dimWidth : dimension.1.length ≤ width := by simpa only [dimension,encode_bits,Nat.size_eq_bits_len] using dimensionFits
  have colWidth : col.1.length ≤ width := by simpa only [col,encode_bits,Nat.size_eq_bits_len] using colFits
  have costRow : row.2 ≤ 16*(width+1)^2 := (encode_paid u.val).trans (by gcongr)
  have costDim : dimension.2 ≤ 16*(width+1)^2 := (encode_paid n).trans (by gcongr)
  have costCol : col.2 ≤ 16*(width+1)^2 := (encode_paid v.val).trans (by gcongr)
  have productWidth : product.1.length ≤ 3*width+1 := by
    have trimmed := (BinaryArithmetic.trim_spec (BinaryArithmetic.mul dimension.1 row.1).1).2.2.1
    have raw := (BinaryArithmetic.mul_spec dimension.1 row.1).2.1
    exact trimmed.trans (raw.trans (by omega))
  have productPaid : product.2 ≤ 512*(width+1)^2 := (canonical_charges dimWidth rowWidth).2
  have addPaid : offset.2 ≤ 32*(3*width+3) := (canonical_charges (colWidth.trans (by omega)) productWidth).1
  have widthOffset : offset.1.length ≤ 4*width+2 :=
    (AddressedCachedHeapOperands.sum_width col.1 product.1).trans (by omega)
  have decodePaid : (decode offset.1).2 ≤ 16*(4*width+3)^2 :=
    (decode_paid offset.1).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
  change row.2+dimension.2+col.2+product.2+offset.2+(decode offset.1).2+12 ≤ _
  unfold indexBudget
  omega

def readArc (fields : Store) : StoredWalkRead.ReadArc n := fun u v =>
  let index := flatIndex u v
  let actual := flag fields index.1
  if actual.1 then
    let weight := fraction fields index.1
    (weight.1,index.2+actual.2+weight.2+8)
  else (none,index.2+actual.2+4)

def readBudget (n width : Nat) : Nat :=
  indexBudget width+PhysicalAllowanceFields.flagBudget n+PhysicalAllowanceFields.fractionBudget n width+8

theorem readBudget_mono {n m width bound : Nat} (vertices : n ≤ m) (widths : width ≤ bound) :
    readBudget n width ≤ readBudget m bound := by
  have flags := PhysicalAllowanceFields.flagBudget_mono vertices
  have fractions := PhysicalAllowanceFields.fractionBudget_mono vertices widths
  unfold readBudget indexBudget
  gcongr

theorem readArc_spec (A : Adjacency n) (w : Weights n) (u v : Fin n) {width : Nat}
    (dimension : n.size ≤ width) (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (readArc (PhysicalAllowanceFields.prepare A w).1 u v).1 =
      (if (adjacent A u v).1 then some (cost w (u,v)).1 else none) ∧
    (readArc (PhysicalAllowanceFields.prepare A w).1 u v).2 ≤ readBudget n width := by
  let i := (flatIndex u v).1
  have coordinates : finProdFinEquiv.symm i = (u,v) := by
    rw [show i = finProdFinEquiv (u,v) from flatIndex_value u v,Equiv.symm_apply_apply]
  have address := flatIndex_paid u v dimension
  obtain ⟨actual,actualPaid⟩ := PhysicalAllowanceFields.flag_spec A w i
  obtain ⟨weight,weightPaid⟩ := PhysicalAllowanceFields.fraction_spec A w i sizes
  change (flag (PhysicalAllowanceFields.prepare A w).1 i).1 =
    (A.get (finProdFinEquiv.symm i).1).get (finProdFinEquiv.symm i).2 at actual
  change (fraction (PhysicalAllowanceFields.prepare A w).1 i).1 =
    some ((w.get (finProdFinEquiv.symm i).1).get (finProdFinEquiv.symm i).2) at weight
  rw [coordinates] at actual weight
  change (flag (PhysicalAllowanceFields.prepare A w).1 (flatIndex u v).1).2 ≤ _ at actualPaid
  change (fraction (PhysicalAllowanceFields.prepare A w).1 (flatIndex u v).1).2 ≤ _ at weightPaid
  have flagValue : (flag (PhysicalAllowanceFields.prepare A w).1 (flatIndex u v).1).1 = (adjacent A u v).1 := actual
  have weightValue : (fraction (PhysicalAllowanceFields.prepare A w).1 (flatIndex u v).1).1 =
    some (cost w (u,v)).1 := weight
  by_cases present : (adjacent A u v).1 = true
  · have active := flagValue.trans present
    simp only [readArc,active,ite_true,present,weightValue,true_and,readBudget]
    omega
  · have missing : (flag (PhysicalAllowanceFields.prepare A w).1 (flatIndex u v).1).1 ≠ true :=
      fun h => present (flagValue.symm.trans h)
    simp only [readArc,ite_eq_right missing,ite_eq_right present,true_and,readBudget]
    omega

theorem rounds_spec (vertices : List (Fin n)) (A : Adjacency n) (w : Weights n) (t : Fin n)
    (fuel : List (Fin n)) {width : Nat} (dimension : n.size ≤ width)
    (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    let store := (PhysicalAllowanceFields.prepare A w).1
    let out := StoredWalkRead.rounds vertices (readArc store) t fuel
    let prior := BinaryFractionalWalkOracle.rounds vertices A (cost w) t fuel
    out.1 = prior.1 ∧ out.2 ≤ prior.2+fuel.length*(vertices.length*((vertices.length+1)*readBudget n width)) := by
  exact StoredWalkRead.rounds_refines vertices _ A (cost w)
    (fun u v => (readArc_spec A w u v dimension sizes).1)
    (fun u v => (readArc_spec A w u v dimension sizes).2) t fuel

end DirectedFlowCutGap.StoredGraphWalk
