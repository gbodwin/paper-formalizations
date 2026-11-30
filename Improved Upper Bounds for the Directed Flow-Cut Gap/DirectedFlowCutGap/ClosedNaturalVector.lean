import DirectedFlowCutGap.EncodedSequenceAccess
import DirectedFlowCutGap.DirectNaturalView

/-! A finite vector of binary words, retained as a closed pair spine. -/
namespace DirectedFlowCutGap.ClosedNaturalVector

open BinaryArithmetic Polynomial
open EncodedSequenceAccess (Value)

private def pack : List ℕ → Value × ℕ
  | [] => (.empty,4)
  | x::xs =>
    let word := DirectNaturalView.encode x
    let tail := pack xs
    (.pair (.word word.1) tail.1,word.2+tail.2+8)

private theorem pack_value (data : List ℕ) :
    (pack data).1=EncodedSequenceAccess.sequence (data.map (fun x => .word x.bits)) := by
  induction data with
  | nil => rfl
  | cons x xs ih =>
    simp only [pack,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,ih,
      List.map_cons,EncodedSequenceAccess.sequence]

def encode {n : ℕ} (data : Vector ℕ n) : Value × ℕ := pack data.toList

def encodeBudget {R : Type*} [Semiring R] (n B : R) : R := n*(16*(B+1)^2+8)+4

private theorem pack_paid (data : List ℕ) {B : ℕ} (width : ∀ x ∈ data, x.size≤B) :
    (pack data).2≤encodeBudget data.length B := by
  induction data with
  | nil => simp only [pack,encodeBudget,List.length_nil,zero_mul,zero_add,le_refl]
  | cons x xs ih =>
    have word : (DirectNaturalView.encode x).2≤16*(B+1)^2 := by
      rw [DirectNaturalView.encode_eq]
      exact (BinaryNaturalView.encode_paid x).trans (by gcongr; exact width x List.mem_cons_self)
    have tail := ih fun y seen => width y (List.mem_cons_of_mem _ seen)
    simp only [pack,encodeBudget,List.length_cons,Nat.add_mul,Nat.one_mul] at tail ⊢
    omega

theorem encode_paid {n B : ℕ} (data : Vector ℕ n) (width : ∀ v : Fin n, data[v.val].size≤B) :
    (encode data).2≤encodeBudget n B := by
  have fits : ∀ x ∈ data.toList, x.size≤B := by
    intro x member
    obtain ⟨i,inside,value⟩ := List.getElem_of_mem member
    have length : i<n := by simpa only [Vector.length_toList] using inside
    rw [← value,Vector.getElem_toList]
    exact width ⟨i,length⟩
  simpa only [encode,Vector.length_toList] using pack_paid data.toList fits

private def decoded : Option Value → ℕ × ℕ
  | some (.word bits) => DirectNaturalView.decode bits
  | _ => (0,4)

def read {n : ℕ} (stored : Value) (i : Fin n) : ℕ × ℕ :=
  let index := DirectNaturalView.encode i.val
  let selected := EncodedSequenceAccess.read index.1 stored
  let word := decoded selected.1
  (word.1,index.2+selected.2+word.2+8)

private theorem read_code {n : ℕ} (data : Vector ℕ n) (i : Fin n) :
    (EncodedSequenceAccess.read (DirectNaturalView.encode i.val).1 (encode data).1).1=
      some (.word data[i.val].bits) := by
  have address : value (DirectNaturalView.encode i.val).1=i.val := by
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have inside : i.val<data.toList.length := by simpa only [Vector.length_toList] using i.isLt
  rw [encode,pack_value,EncodedSequenceAccess.read_get,address,List.getElem?_map,
    List.getElem?_eq_getElem inside,Option.map_some,Vector.getElem_toList]

theorem read_value {n : ℕ} (data : Vector ℕ n) (i : Fin n) :
    (read (encode data).1 i).1=data[i.val] := by
  simp only [read,read_code,decoded,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,value_bits]

def readBudget {R : Type*} [Semiring R] (B : R) : R := 52*(B+1)^2+4*(B+1)+8

theorem read_paid {n B : ℕ} (data : Vector ℕ n) (i : Fin n) (base : n≤B)
    (width : ∀ v : Fin n, data[v.val].size≤B) : (read (encode data).1 i).2≤readBudget B := by
  let index := DirectNaturalView.encode i.val
  let values := data.toList.map fun x => Value.word x.bits
  have indexWidth : i.val.size≤B := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (i.isLt.le.trans base)
  have bits : index.1.length≤B := by
    change (DirectNaturalView.encode i.val).1.length≤B
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
    exact indexWidth
  have encoded : index.2≤16*(B+1)^2 := by
    unfold index
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid _).trans (by gcongr)
  have fields : ∀ x∈values, x.size≤B+1 := by
    intro x member
    obtain ⟨v,seen,rfl⟩ := List.mem_map.mp member
    obtain ⟨j,ranged,eq⟩ := List.getElem_of_mem seen
    have length : j<n := by simpa only [Vector.length_toList] using ranged
    rw [← eq,Vector.getElem_toList,Value.size,Nat.size_eq_bits_len]
    exact Nat.add_le_add_right (width ⟨j,length⟩) 1
  have measured := EncodedSequenceAccess.read_bound index.1 values B (B+1) bits fields
  have length : values.length=n := by simp only [values,List.length_map,Vector.length_toList]
  rw [length] at measured
  have readCap : (EncodedSequenceAccess.read index.1 (encode data).1).2≤20*(B+1)*(B+1)+4*(B+1) := by
    rw [encode,pack_value]
    exact measured.trans (by gcongr)
  have decodedWord : (DirectNaturalView.decode data[i.val].bits).2≤16*(B+1)^2 := by
    rw [DirectNaturalView.decode_eq]
    refine (BinaryNaturalView.decode_paid _).trans ?_
    rw [Nat.size_eq_bits_len]
    gcongr
    exact width i
  simp only [read,read_code,decoded]
  change index.2+(EncodedSequenceAccess.read index.1 (encode data).1).2+
    (DirectNaturalView.decode data[i.val].bits).2+8≤readBudget B
  unfold readBudget
  simp only [pow_two,Nat.mul_assoc] at *
  omega

theorem encodeBudget_eval (n B : Polynomial ℕ) (x : ℕ) :
    (encodeBudget n B).eval x=encodeBudget (n.eval x) (B.eval x) := by
  simp only [encodeBudget,eval_mul,eval_add,eval_pow,eval_ofNat,eval_one]

theorem readBudget_eval (B : Polynomial ℕ) (x : ℕ) : (readBudget B).eval x=readBudget (B.eval x) := by
  simp only [readBudget,eval_mul,eval_add,eval_pow,eval_ofNat,eval_one]

end DirectedFlowCutGap.ClosedNaturalVector
