import DirectedFlowCutGap.AddressedFlagVector
import DirectedFlowCutGap.BinaryArrayBatch
import DirectedFlowCutGap.BinaryVectorAccess

/-! The final projection's mask bits and numeric labels can be read by
bounded indices from two immutable addressed stores. -/
namespace DirectedFlowCutGap.AddressedProjectionFields

open BinaryArithmetic (Bits value_bits)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)
open CachedReferenceExecution (FastState)
open AddressedVectorRead (readObservationRetained readObservationRetained_eq)
open ImmutableReferenceSimulation (BitState)

structure Fields where
  labels : FastState 1
  mask : FastState 1

private def encodeLabel {A : Type} {n : ℕ} (labels : Vector A n) (key : A → ℕ) (i : Fin n) :
    (Bits × ℕ) × ℕ :=
  let stored := BinaryVectorAccess.read labels i
  let encoded := DirectNaturalView.encode (key stored.1)
  ((encoded.1,0),stored.2+encoded.2+8)

private theorem encodeLabel_value {A : Type} {n : ℕ} (labels : Vector A n) (key : A → ℕ) (i : Fin n) :
    (encodeLabel labels key i).1.1=(key labels[i.val]).bits := by
  simp only [encodeLabel,BinaryVectorAccess.read_value,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits]

private def encodeBudget {R : Type*} [Semiring R] (n B : R) : R :=
  BinaryVectorAccess.budget n+16*(B+1)^2+8

private theorem encodeLabel_paid {A : Type} {n B : ℕ} (labels : Vector A n) (key : A → ℕ)
    (width : ∀ i : Fin n, (key labels[i.val]).size ≤ B) (i : Fin n) :
    (encodeLabel labels key i).2≤encodeBudget n B := by
  have lookup := BinaryVectorAccess.read_paid labels i (BinaryNaturalOperations.size_le_self n)
  have packed : (DirectNaturalView.encode (key (BinaryVectorAccess.read labels i).1)).2 ≤ 16*(B+1)^2 := by
    rw [BinaryVectorAccess.read_value,DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid _).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right (width i) 1) 2))
  exact Nat.add_le_add_right (Nat.add_le_add lookup packed) 8

private def labelTable {A : Type} {n : ℕ} (labels : Vector A n) (key : A → ℕ) : Vector Bits n × ℕ :=
  let encoded := runWithChildWork (encodeLabel labels key)
  (encoded.1.1,encoded.2)

private theorem labelTable_value {A : Type} {n : ℕ} (labels : Vector A n) (key : A → ℕ) (i : Fin n) :
    (labelTable labels key).1[i.val]=(key labels[i.val]).bits := by
  simp only [labelTable,runWithChildWork_value,Vector.getElem_ofFn,encodeLabel_value]

def pack {A : Type} {n : ℕ} (labels : Vector A n) (key : A → ℕ) (mask : Vector Bool n) : Fields × ℕ :=
  let words := labelTable labels key
  let data := AddressedVectorSetup.pack (0 : Fin 1) [] words.1 []
  let flags := AddressedFlagVector.packRetained mask []
  (⟨FastState.ofReference data.1,flags.1⟩,words.2+data.2+flags.2+8)

def readLabel {n : ℕ} (fields : Fields) (i : Fin n) : ℕ × ℕ :=
  match readObservationRetained fields.labels .r1 [] i with
  | none => (0,0)
  | some (none,fee) => (0,fee+8)
  | some (some bits,fee) =>
    let observed := DirectNaturalView.decode bits
    (observed.1,fee+observed.2+8)

def readMask {n : ℕ} (fields : Fields) (i : Fin n) : Bool × ℕ :=
  AddressedFlagVector.readRetained fields.mask i

def packBudget {R : Type*} [Semiring R] (n B : R) : R :=
  childCeiling n 0 (encodeBudget n B)+AddressedVectorSetup.packBudget n (n+1) B+
    AddressedFlagVector.packBudget n+8

def labelBudget {R : Type*} [Semiring R] (n B : R) : R :=
  AddressedVectorRead.budget (AddressedVectorSetup.heapBudget n (n+1) B) (n+1)+16*(B+1)^2+8

def maskBudget {R : Type*} [Semiring R] (n : R) : R := AddressedFlagVector.readBudget n

theorem pack_paid {A : Type} {n B : ℕ} (labels : Vector A n) (key : A → ℕ) (mask : Vector Bool n)
    (width : ∀ i : Fin n, (key labels[i.val]).size ≤ B) : (pack labels key mask).2≤packBudget n B := by
  let words := labelTable labels key
  have fits (i : Fin n) : words.1[i.val].length≤B := by
    rw [labelTable_value,Nat.size_eq_bits_len]
    exact width i
  have wordFee : words.2≤childCeiling n 0 (encodeBudget n B) :=
    (runWithChildWork_paid (encodeLabel labels key) (fun _ => le_rfl) (encodeLabel_paid labels key width)).trans
      (childBudget_le ..)
  obtain ⟨_,_,_,_,_,_,_,_,_,dataFee⟩ := AddressedVectorSetup.pack_spec (0 : Fin 1) [] words.1 []
    (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) fits
  have flagFee : (AddressedFlagVector.packRetained mask []).2≤AddressedFlagVector.packBudget n :=
    AddressedFlagVector.pack_paid mask []
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add wordFee dataFee) flagFee) 8

theorem readMask_spec {A : Type} {n : ℕ} (labels : Vector A n) (key : A → ℕ) (mask : Vector Bool n) (i : Fin n) :
    (readMask (pack labels key mask).1 i).1=mask[i.val] ∧
      (readMask (pack labels key mask).1 i).2 ≤ maskBudget n := by
  change (AddressedFlagVector.readRetained (AddressedFlagVector.packRetained mask []).1 i).1=mask[i.val] ∧
    (AddressedFlagVector.readRetained (AddressedFlagVector.packRetained mask []).1 i).2 ≤ maskBudget n
  rw [AddressedFlagVector.readRetained_pack]
  exact ⟨AddressedFlagVector.read_value mask [] i,AddressedFlagVector.read_paid mask [] i⟩

theorem readLabel_spec {A : Type} {n B : ℕ} (labels : Vector A n) (key : A → ℕ) (mask : Vector Bool n)
    (width : ∀ j : Fin n, (key labels[j.val]).size ≤ B) (i : Fin n) :
    (readLabel (pack labels key mask).1 i).1=key labels[i.val] ∧
      (readLabel (pack labels key mask).1 i).2≤labelBudget n B := by
  let words := labelTable labels key
  let prior := AddressedVectorSetup.pack (0 : Fin 1) [] words.1 []
  have fits (j : Fin n) : words.1[j.val].length≤B := by
    rw [labelTable_value,Nat.size_eq_bits_len]
    exact width j
  obtain ⟨trie,reference,same,stored,_,valid,tree,_,cap,_⟩ :=
    AddressedVectorSetup.pack_spec (0 : Fin 1) [] words.1 []
      (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) fits
  have wordWidth : n.size≤n+1 := (BinaryNaturalOperations.size_le_self _).trans (Nat.le_succ _)
  obtain ⟨out,_,ran,payload,_,_,_,_,_,_,_,paid⟩ := AddressedVectorRead.read_spec prior.1 .r1 []
    words.1 i trie reference valid tree same stored (Nat.zero_le _) wordWidth
  have bits : out.payload=some (key labels[i.val]).bits := payload.trans (congrArg some (labelTable_value labels key i))
  have observed : readObservationRetained (FastState.ofReference prior.1) .r1 [] i =
      some (some (key labels[i.val]).bits,out.operations) := by
    rw [readObservationRetained_eq,CachedReferenceExecution.freeze_ofReference,ran]
    simp only [Option.map_some,bits]
  let decoded := DirectNaturalView.decode (key labels[i.val]).bits
  have decodedValue : decoded.1=key labels[i.val] := by
    simp only [decoded,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,value_bits]
  have decodedFee : decoded.2≤16*(B+1)^2 := by
    dsimp only [decoded]
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid _).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right (by
        rw [Nat.size_eq_bits_len]
        exact width i) 1) 2))
  change (readLabel ⟨FastState.ofReference prior.1,_⟩ i).1=key labels[i.val] ∧
    (readLabel ⟨FastState.ofReference prior.1,_⟩ i).2≤labelBudget n B
  simp only [readLabel,observed]
  exact ⟨decodedValue,Nat.add_le_add_right
    (Nat.add_le_add (paid.trans (AddressedVectorRead.budget_heap_mono cap)) decodedFee) 8⟩

open Polynomial

theorem packBudget_eval (n B : Polynomial ℕ) (x : ℕ) :
    (packBudget n B).eval x=packBudget (n.eval x) (B.eval x) := by
  simp only [packBudget,encodeBudget,AddressedVectorSetup.packBudget,AddressedVectorSetup.heapBudget,
    AddressedVectorRead.keyBudget,AddressedFlagVector.packBudget,childCeiling,BinaryVectorAccess.budget,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_zero,eval_one]

theorem labelBudget_eval (n B : Polynomial ℕ) (x : ℕ) :
    (labelBudget n B).eval x=labelBudget (n.eval x) (B.eval x) := by
  simp only [labelBudget,AddressedVectorRead.budget_eval,AddressedVectorSetup.heapBudget,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem maskBudget_eval (n : Polynomial ℕ) (x : ℕ) :
    (maskBudget n).eval x=maskBudget (n.eval x) :=
  AddressedFlagVector.readBudget_eval n x

theorem packBudget_mono {m n B C : ℕ} (count : m ≤ n) (bits : B ≤ C) :
    packBudget m B ≤ packBudget n C := by
  unfold packBudget encodeBudget AddressedFlagVector.packBudget AddressedVectorSetup.packBudget
    AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget childCeiling BinaryVectorAccess.budget
  gcongr

theorem labelBudget_mono {m n B C : ℕ} (count : m ≤ n) (bits : B ≤ C) :
    labelBudget m B ≤ labelBudget n C := by
  unfold labelBudget AddressedVectorRead.budget AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

theorem maskBudget_mono {m n : ℕ} (count : m ≤ n) : maskBudget m ≤ maskBudget n :=
  AddressedFlagVector.readBudget_mono count

end DirectedFlowCutGap.AddressedProjectionFields
