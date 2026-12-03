import DirectedFlowCutGap.MeasuredDistanceCoordinates
import DirectedFlowCutGap.StoredGraphWalk

/-! The orientation and band stages share a packed table of threshold flags
and clipped coordinates. Queries use a binary flat address. The flag-only
path does not decode the coordinate. -/
namespace DirectedFlowCutGap.StoredThresholdCoordinates

open scoped BigOperators
open BinaryArithmetic (Bits)
open BinaryNaturalView (encode encode_bits encode_paid decode decode_paid decode_value encode_value)
open MeasuredDistanceCoordinates (Entry)
open CachedReferenceExecution (FastState)

variable {n : Nat}

private def packEntry (entry : Entry) : Bits × Nat :=
  let coord := encode entry.2
  (entry.1::coord.1,coord.2+4)

private theorem flatCell (entries : Vector (Vector Entry n) n) (i : Fin (n*n)) :
    entries.flatten.get i = ((entries.get (finProdFinEquiv.symm i).1).get (finProdFinEquiv.symm i).2) := by
  rw [Vector.get_eq_getElem,Vector.getElem_flatten]
  rfl

private def packedWords (entries : Vector (Vector Entry n) n) : Vector Bits (n*n) :=
  (entries.flatten.map packEntry).map Prod.fst

private theorem packedWords_at (entries : Vector (Vector Entry n) n) (i : Fin (n*n)) :
    (packedWords entries).get i =
      (packEntry ((entries.get (finProdFinEquiv.symm i).1).get (finProdFinEquiv.symm i).2)).1 := by
  simp only [packedWords,Vector.get_map,flatCell]

private theorem packedWords_width (entries : Vector (Vector Entry n) n) (i : Fin (n*n)) {width : Nat}
    (fits : ∀ s t : Fin n, ((entries.get s).get t).2.size ≤ width) : (packedWords entries)[i.val].length ≤ width+1 := by
  rw [← Vector.get_eq_getElem,packedWords_at]
  simp only [packEntry,List.length_cons,encode_bits,Nat.size_eq_bits_len]
  exact Nat.add_le_add_right (fits (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) 1

def prepare (entries : Vector (Vector Entry n) n) : FastState 1 × Nat :=
  let packed := AddressedReadOnlyWords.prepare (packedWords entries)
  (packed.1,packed.2+(∑ i : Fin (n*n), (packEntry (entries.flatten.get i)).2)+8*n*n+4)

def prepareBudget (n width : Nat) : Nat :=
  AddressedReadOnlyWords.prepareBudget (n*n) (width+1)+n*n*(16*(width+1)^2+4)+8*n*n+4

theorem prepare_paid (entries : Vector (Vector Entry n) n) {width : Nat}
    (fits : ∀ s t : Fin n, ((entries.get s).get t).2.size ≤ width) :
    (prepare entries).2 ≤ prepareBudget n width := by
  have stored := AddressedReadOnlyWords.prepare_paid (packedWords entries) (fun i => packedWords_width entries i fits)
  have each (i : Fin (n*n)) : (packEntry (entries.flatten.get i)).2 ≤ 16*(width+1)^2+4 := by
    rw [flatCell]
    have dim := fits (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    exact Nat.add_le_add_right ((encode_paid _).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right dim 1) 2))) 4
  have total : (∑ i : Fin (n*n), (packEntry (entries.flatten.get i)).2) ≤ n*n*(16*(width+1)^2+4) :=
    (Finset.sum_le_sum fun i _ => each i).trans_eq (by simp)
  unfold prepare prepareBudget
  dsimp only
  omega

private def readRaw (store : FastState 1) (s t : Fin n) : Option Bits × Nat :=
  let i := StoredGraphWalk.flatIndex s t
  let raw := AddressedReadOnlyWords.read store i.1
  (raw.1,i.2+raw.2+4)

private def rawBudget (n width : Nat) : Nat :=
  StoredGraphWalk.indexBudget width+AddressedReadOnlyWords.readBudget (n*n) (width+1)+4

private theorem readRaw_spec (entries : Vector (Vector Entry n) n) (s t : Fin n) {width : Nat}
    (dimension : n.size ≤ width) (fits : ∀ u v : Fin n, ((entries.get u).get v).2.size ≤ width) :
    (readRaw (prepare entries).1 s t).1 = some (packEntry ((entries.get s).get t)).1 ∧
      (readRaw (prepare entries).1 s t).2 ≤ rawBudget n width := by
  let i := (StoredGraphWalk.flatIndex s t).1
  obtain ⟨seen,paid⟩ := AddressedReadOnlyWords.read_spec (packedWords entries) i
    (fun j => packedWords_width entries j fits)
  have located : finProdFinEquiv.symm i = (s,t) := by
    rw [show i = finProdFinEquiv (s,t) from StoredGraphWalk.flatIndex_value s t,Equiv.symm_apply_apply]
  have word : (packedWords entries).get i = (packEntry ((entries.get s).get t)).1 :=
    (packedWords_at entries i).trans (congrArg (fun pair : Fin n × Fin n => (packEntry ((entries.get pair.1).get pair.2)).1) located)
  constructor
  · have observed := seen.trans (congrArg some word)
    simpa only [readRaw,prepare,i] using observed
  · have total := Nat.add_le_add_right (Nat.add_le_add (StoredGraphWalk.flatIndex_paid s t dimension) paid) 4
    simpa only [readRaw,prepare,rawBudget,i] using total

def flag (store : FastState 1) (s t : Fin n) : Bool × Nat :=
  let raw := readRaw store s t
  ((raw.1.getD []).headD false,raw.2+4)

def flagBudget (n width : Nat) : Nat := rawBudget n width+4

theorem flag_spec (entries : Vector (Vector Entry n) n) (s t : Fin n) {width : Nat}
    (dimension : n.size ≤ width) (fits : ∀ u v : Fin n, ((entries.get u).get v).2.size ≤ width) :
    (flag (prepare entries).1 s t).1 = ((entries.get s).get t).1 ∧
      (flag (prepare entries).1 s t).2 ≤ flagBudget n width := by
  obtain ⟨raw,paid⟩ := readRaw_spec entries s t dimension fits
  simp only [flag,raw,Option.getD_some,packEntry,List.headD_cons,true_and,flagBudget]
  exact Nat.add_le_add_right paid 4

def coordinate (store : FastState 1) (s t : Fin n) : Nat × Nat :=
  let raw := readRaw store s t
  let measured := decode (raw.1.getD []).tail
  (measured.1,raw.2+measured.2+4)

def coordinateBudget (n width : Nat) : Nat := rawBudget n width+16*(width+1)^2+4

theorem coordinate_spec (entries : Vector (Vector Entry n) n) (s t : Fin n) {width : Nat}
    (dimension : n.size ≤ width) (fits : ∀ u v : Fin n, ((entries.get u).get v).2.size ≤ width) :
    (coordinate (prepare entries).1 s t).1 = ((entries.get s).get t).2 ∧
      (coordinate (prepare entries).1 s t).2 ≤ coordinateBudget n width := by
  obtain ⟨raw,paid⟩ := readRaw_spec entries s t dimension fits
  let stored := encode ((entries.get s).get t).2
  have fitsWord : stored.1.length ≤ width := by
    simpa only [stored,encode_bits,Nat.size_eq_bits_len] using fits s t
  have decoded : (decode stored.1).2 ≤ 16*(width+1)^2 :=
    (decode_paid _).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right fitsWord 1) 2))
  simp only [coordinate,raw,Option.getD_some,packEntry,List.tail_cons,decode_value,encode_value,true_and,coordinateBudget]
  exact Nat.add_le_add_right (Nat.add_le_add paid decoded) 4

theorem prepareBudget_mono {n m width bound : Nat} (vertices : n ≤ m) (widths : width ≤ bound) :
    prepareBudget n width ≤ prepareBudget m bound := by
  have store := AddressedReadOnlyWords.prepareBudget_mono (Nat.mul_le_mul vertices vertices)
    (Nat.add_le_add_right widths 1)
  unfold prepareBudget
  gcongr

private theorem rawBudget_mono {n m width bound : Nat} (vertices : n ≤ m) (widths : width ≤ bound) :
    rawBudget n width ≤ rawBudget m bound := by
  have store := AddressedReadOnlyWords.readBudget_mono (Nat.mul_le_mul vertices vertices)
    (Nat.add_le_add_right widths 1)
  unfold rawBudget StoredGraphWalk.indexBudget
  gcongr

theorem flagBudget_mono {n m width bound : Nat} (vertices : n ≤ m) (widths : width ≤ bound) :
    flagBudget n width ≤ flagBudget m bound :=
  Nat.add_le_add_right (rawBudget_mono vertices widths) 4

theorem coordinateBudget_mono {n m width bound : Nat} (vertices : n ≤ m) (widths : width ≤ bound) :
    coordinateBudget n width ≤ coordinateBudget m bound := by
  have store := rawBudget_mono vertices widths
  unfold coordinateBudget
  gcongr

end DirectedFlowCutGap.StoredThresholdCoordinates
