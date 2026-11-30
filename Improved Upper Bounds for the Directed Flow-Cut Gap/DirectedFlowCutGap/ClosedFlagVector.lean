import DirectedFlowCutGap.EncodedSequenceAccess
import DirectedFlowCutGap.DirectNaturalView
import DirectedFlowCutGap.RetainedGridState

/-! Retain the literal flags as a closed sequence and read one flag with a
recorded binary index. -/
namespace DirectedFlowCutGap.ClosedFlagVector

open BinaryArithmetic Polynomial
open RetainedGridState (Flags)
open EncodedSequenceAccess (Value)

private def pack : List Bool → Value × ℕ
  | [] => (.empty,4)
  | bit::tail =>
    let rest := pack tail
    (.pair (.flag bit) rest.1,rest.2+8)

private theorem pack_spec (xs : List Bool) :
    (pack xs).1=EncodedSequenceAccess.sequence (xs.map Value.flag) ∧ (pack xs).2=8*xs.length+4 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b tail ih =>
    refine ⟨?_,?_⟩
    · simp only [pack,List.map_cons,EncodedSequenceAccess.sequence,ih.1]
    · simp only [pack,ih.2,List.length_cons]
      omega

def encode {n : ℕ} (flags : Flags n) : Value × ℕ := pack flags.toList

def encodeBudget {R : Type*} [Semiring R] (n : R) : R := 8*n+4

theorem encode_paid {n : ℕ} (flags : Flags n) : (encode flags).2 ≤ encodeBudget n := by
  rw [encode,(pack_spec _).2,Vector.length_toList]
  exact le_rfl

private def found : Option Value → Bool
  | some (.flag bit) => bit
  | _ => false

def read {n : ℕ} (stored : Value) (i : Fin n) : Bool × ℕ :=
  let index := DirectNaturalView.encode i.val
  let value := EncodedSequenceAccess.read index.1 stored
  (found value.1,index.2+value.2+4)

private theorem read_stored {n : ℕ} (flags : Flags n) (i : Fin n) :
    (EncodedSequenceAccess.read (DirectNaturalView.encode i.val).1 (encode flags).1).1 =
      some (.flag flags[i.val]) := by
  have index : value (DirectNaturalView.encode i.val).1=i.val := by
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have inside : i.val<flags.toList.length := by simpa only [Vector.length_toList] using i.isLt
  rw [encode,(pack_spec _).1,EncodedSequenceAccess.read_get,index,List.getElem?_map,
    List.getElem?_eq_getElem inside,Option.map_some,Vector.getElem_toList]

theorem read_value {n : ℕ} (flags : Flags n) (i : Fin n) :
    (read (encode flags).1 i).1=flags[i.val] := by
  simp only [read,read_stored,found]

def readBudget {R : Type*} [Semiring R] (n : R) : R := 36*(n+1)^2+12

theorem read_paid {n : ℕ} (flags : Flags n) (i : Fin n) :
    (read (encode flags).1 i).2 ≤ readBudget n := by
  let index := DirectNaturalView.encode i.val
  let bits := flags.toList.map Value.flag
  have size : i.val.size ≤ n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans i.isLt.le
  have word : index.1.length ≤ n := by
    unfold index
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
    exact size
  have setup : index.2 ≤ 16*(n+1)^2 := by
    unfold index
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid i.val).trans (by gcongr)
  have item (v : Value) (mem : v ∈ bits) : v.size ≤ 2 := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    exact le_rfl
  have fee := EncodedSequenceAccess.read_bound index.1 bits n 2 word item
  simp only [bits,List.length_map,Vector.length_toList] at fee
  unfold read
  change index.2+(EncodedSequenceAccess.read index.1 (encode flags).1).2+4 ≤ _
  rw [encode,(pack_spec _).1]
  change index.2+(EncodedSequenceAccess.read index.1 (EncodedSequenceAccess.sequence bits)).2+4 ≤ _
  change (EncodedSequenceAccess.read index.1 (EncodedSequenceAccess.sequence bits)).2 ≤
    20*(n+1)*(n+1)+8 at fee
  calc
    _ ≤ 16*(n+1)^2+(20*(n+1)*(n+1)+8)+4 := Nat.add_le_add_right (Nat.add_le_add setup fee) _
    _ = _ := by unfold readBudget; ring

end DirectedFlowCutGap.ClosedFlagVector
