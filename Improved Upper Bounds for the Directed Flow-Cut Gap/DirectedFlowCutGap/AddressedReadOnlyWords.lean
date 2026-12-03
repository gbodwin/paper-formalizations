import DirectedFlowCutGap.AddressedVectorSetup

/-! Retain a packed vector of raw bit words and reuse it for addressed
reads. Each lookup returns its payload and charge. -/
namespace DirectedFlowCutGap.AddressedReadOnlyWords

open BinaryArithmetic (Bits)
open CachedReferenceExecution (FastState)

def prepare {n : Nat} (words : Vector Bits n) : FastState 1 × Nat :=
  let packed := AddressedVectorSetup.pack (0 : Fin 1) [] words []
  (FastState.ofReference packed.1,packed.2)

def read {n : Nat} (store : FastState 1) (i : Fin n) : Option Bits × Nat :=
  match AddressedVectorRead.readObservationRetained store .r1 [] i with
  | none => (none,4)
  | some (word,fee) => (word,fee+4)

def prepareBudget (n width : Nat) : Nat := AddressedVectorSetup.packBudget n (n+1) width

def readBudget (n width : Nat) : Nat :=
  AddressedVectorRead.budget (AddressedVectorSetup.heapBudget n (n+1) width) (n+1)+4

theorem prepare_paid {n width : Nat} (words : Vector Bits n) (fits : ∀ j : Fin n, words[j.val].length ≤ width) :
    (prepare words).2 ≤ prepareBudget n width := by
  obtain ⟨_,_,_,_,_,_,_,_,_,paid⟩ := AddressedVectorSetup.pack_spec (0 : Fin 1) [] words []
    (Nat.zero_le _) (BinaryNaturalOperations.size_le_self (n+1)) fits
  exact paid

theorem read_spec {n width : Nat} (words : Vector Bits n) (i : Fin n)
    (wordWidth : ∀ j : Fin n, words[j.val].length ≤ width) :
    (read (prepare words).1 i).1 = some words[i.val] ∧
      (read (prepare words).1 i).2 ≤ readBudget n width := by
  let packed := AddressedVectorSetup.pack (0 : Fin 1) [] words []
  let stored := (prepare words).1
  obtain ⟨trie,reference,related,layout,_,fits,held,_,space,_⟩ := AddressedVectorSetup.pack_spec
    (0 : Fin 1) [] words [] (Nat.zero_le _) (BinaryNaturalOperations.size_le_self (n+1)) wordWidth
  have size : n.size ≤ n+1 := (BinaryNaturalOperations.size_le_self n).trans (Nat.le_succ n)
  obtain ⟨observed,_,seen,bits,_,_,_,_,_,_,_,fee⟩ :=
    AddressedVectorRead.read_spec packed.1 .r1 [] words i trie reference fits held related layout (Nat.zero_le _) size
  have reached := AddressedVectorRead.readObservationRetained_eq stored .r1 [] i
  rw [show stored.freeze = packed.1 from CachedReferenceExecution.freeze_ofReference _,seen,Option.map_some] at reached
  change AddressedVectorRead.readObservationRetained (prepare words).1 .r1 [] i =
    some (observed.payload,observed.operations) at reached
  simp only [read,reached,bits,true_and]
  exact Nat.add_le_add_right (fee.trans (AddressedVectorRead.budget_heap_mono space)) 4

theorem prepareBudget_mono {n m b B : Nat} (size : n ≤ m) (width : b ≤ B) :
    prepareBudget n b ≤ prepareBudget m B := by
  unfold prepareBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget
  gcongr

theorem readBudget_mono {n m b B : Nat} (size : n ≤ m) (width : b ≤ B) :
    readBudget n b ≤ readBudget m B := by
  unfold readBudget AddressedVectorRead.budget AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

end DirectedFlowCutGap.AddressedReadOnlyWords
