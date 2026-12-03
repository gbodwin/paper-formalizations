import DirectedFlowCutGap.MeasuredFamilySampler
import DirectedFlowCutGap.AddressedVectorSetup

/-! Read the selected serialized family entry from the addressed trie.
The rejection trace retains its original fee and unread tape. -/
namespace DirectedFlowCutGap.PhysicalFamilyDraw

open BinaryArithmetic (Bits)
open MeasuredFamilySampler (drawIndex)
open CachedReferenceExecution (FastState)

private def lookup {n : ℕ} (words : Vector Bits n) (i : Fin n) : Option Bits × ℕ :=
  let packed := AddressedVectorSetup.pack (0 : Fin 1) [] words []
  let stored := FastState.ofReference packed.1
  match AddressedVectorRead.readObservationRetained stored .r1 [] i with
  | none => (none,packed.2+4)
  | some (payload,fee) => (payload,packed.2+fee+4)

def lookupBudget (n width : ℕ) : ℕ :=
  AddressedVectorSetup.packBudget n (n+1) width+
    AddressedVectorRead.budget (AddressedVectorSetup.heapBudget n (n+1) width) (n+1)+4

private theorem lookup_spec {n width : ℕ} (words : Vector Bits n) (i : Fin n)
    (wordWidth : ∀ j : Fin n, words[j.val].length ≤ width) :
    (lookup words i).1 = some words[i.val] ∧ (lookup words i).2 ≤ lookupBudget n width := by
  let packed := AddressedVectorSetup.pack (0 : Fin 1) [] words []
  let stored := FastState.ofReference packed.1
  obtain ⟨trie,reference,related,layout,_,fits,held,_,space,charged⟩ := AddressedVectorSetup.pack_spec
    (0 : Fin 1) [] words [] (Nat.zero_le _) (BinaryNaturalOperations.size_le_self (n+1)) wordWidth
  have size : n.size ≤ n+1 := (BinaryNaturalOperations.size_le_self n).trans (Nat.le_succ n)
  obtain ⟨read,_,seen,value,_,_,_,_,_,_,_,fee⟩ :=
    AddressedVectorRead.read_spec packed.1 .r1 [] words i trie reference fits held related layout (Nat.zero_le _) size
  have reached := AddressedVectorRead.readObservationRetained_eq stored .r1 [] i
  rw [show stored.freeze = packed.1 from CachedReferenceExecution.freeze_ofReference _,seen,Option.map_some] at reached
  change AddressedVectorRead.readObservationRetained
    (FastState.ofReference (AddressedVectorSetup.pack (0 : Fin 1) [] words []).1) .r1 [] i =
      some (read.payload,read.operations) at reached
  simp only [lookup,reached,value,true_and]
  exact Nat.add_le_add_right
    (Nat.add_le_add charged (fee.trans (AddressedVectorRead.budget_heap_mono space))) 4

/-- Resolve an already sampled index against the addressed words. -/
def readSelected {n : ℕ} (words : Vector Bits n)
    (reached : Option ((Option (Fin n) × ℕ) × EncodedSolverBits.Tape) × ℕ) :
    Option ((Option Bits × ℕ) × EncodedSolverBits.Tape) × ℕ :=
  match reached.1 with
  | none => (none,reached.2+4)
  | some ((none,fee),trace) => (some ((none,fee),trace),reached.2+4)
  | some ((some i,fee),trace) =>
    let received := lookup words i
    (some ((received.1,fee),trace),reached.2+received.2+4)

def run {n : ℕ} (words : Vector Bits n) (trials : ℕ) (tape : Bits) :
    Option ((Option Bits × ℕ) × EncodedSolverBits.Tape) × ℕ :=
  readSelected words (drawIndex n trials tape)

def budget (count width trialWidth tapeLength : ℕ) : ℕ :=
  MeasuredFamilySampler.tapeBudget count trialWidth tapeLength+lookupBudget count width+4

theorem run_spec {n width : ℕ} (words : Vector Bits n) (trials : ℕ) (tape : Bits)
    (wordWidth : ∀ j : Fin n, words[j.val].length ≤ width) :
    (run words trials tape).1 = (drawIndex n trials tape).1.map (fun received =>
      ((received.1.1.map (fun i => words[i.val]),received.1.2),received.2)) ∧
    (run words trials tape).2 ≤ budget n width trials.size tape.length := by
  have index := MeasuredFamilySampler.drawIndex_paid n trials tape
  unfold run readSelected
  dsimp only
  cases reached : (drawIndex n trials tape).1 with
  | none =>
    refine ⟨rfl,?_⟩
    change (drawIndex n trials tape).2+4 ≤ _
    unfold budget
    omega
  | some outcome =>
    obtain ⟨⟨selected,fee⟩,trace⟩ := outcome
    cases selected with
    | none =>
      refine ⟨rfl,?_⟩
      change (drawIndex n trials tape).2+4 ≤ _
      unfold budget
      omega
    | some i =>
      obtain ⟨seen,charge⟩ := lookup_spec words i wordWidth
      refine ⟨by simp only [seen,Option.map_some],?_⟩
      exact Nat.add_le_add_right (Nat.add_le_add index charge) 4

theorem budget_mono {n m w W : ℕ} (count : n ≤ m) (width : w ≤ W) (trialWidth tapeLength : ℕ) :
    budget n w trialWidth tapeLength ≤ budget m W trialWidth tapeLength := by
  have sampler := MeasuredFamilySampler.tapeBudget_mono count trialWidth tapeLength
  unfold budget lookupBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

end DirectedFlowCutGap.PhysicalFamilyDraw
