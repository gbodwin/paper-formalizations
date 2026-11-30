import DirectedFlowCutGap.AddressedSampleFrameCodec
import DirectedFlowCutGap.BinaryPayloadTrie

/-! Save one reached sample in a reusable addressed store. A later read can
restore the sample without retaining the typed sample in a list. -/
namespace DirectedFlowCutGap.AddressedSamplePayloadStore

open BinaryArithmetic
open BinaryPayloadTrie (Store)
open PhysicalCoverAccess (Read)
open AddressedSampleFrameCodec (Frame readPayload writePayload payloadBudget payloadWidth payload_spec)

def save {n : ℕ} (store : Store) (address : Bits) (frame : Frame n) : Read Store :=
  let encoded := writePayload frame
  let saved := BinaryPayloadTrie.write store address encoded.1
  (saved.1,saved.2+encoded.2+4)

def load (n : ℕ) (store : Store) (address : Bits) : Read (Frame n) :=
  (BinaryPayloadTrie.read store address) >>= readPayload n

def saveBudget {R : Type*} [Semiring R] (n width fees : R) : R :=
  BinaryPayloadTrie.writeBudget width (payloadWidth n fees)+payloadBudget n fees+4

def loadBudget {R : Type*} [Semiring R] (n width fees : R) : R :=
  BinaryPayloadTrie.readBudget width (payloadWidth n fees)+payloadBudget n fees

private theorem sameKey (a b : Bits) : (trim a).1 = (trim b).1 ↔ value a = value b := by
  obtain ⟨normalA,valueA,_,_⟩ := trim_spec a
  obtain ⟨normalB,valueB,_,_⟩ := trim_spec b
  constructor
  · intro same
    simpa only [valueA,valueB] using congrArg value same
  · intro same
    rw [← normal_bits normalA,← normal_bits normalB,valueA,valueB,same]

theorem save_spec {n B D : ℕ} (store : Store) (address : Bits) (frame : Frame n)
    (inRange : value address < value store.next) (extent : store.next.length ≤ D) (index : address.length ≤ D)
    (fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    ∃ next : Store, (save store address frame).1 = some next ∧ next.next = store.next ∧
      (save store address frame).2 ≤ saveBudget n D B ∧
      ∀ query, (BinaryPayloadTrie.read next query).1 =
        if value query = value address then some (writePayload frame).1 else (BinaryPayloadTrie.read store query).1 := by
  let payload := (writePayload frame).1
  let next : Store := ⟨store.next,store.tree.insert (trim address).1 payload⟩
  obtain ⟨width,paid,_,_⟩ := payload_spec frame fits
  refine ⟨next,?_,rfl,?_,?_⟩
  · unfold save
    rw [BinaryPayloadTrie.write_value,ite_eq_left inRange]
  · exact Nat.add_le_add_right (Nat.add_le_add
      (BinaryPayloadTrie.write_paid store address payload extent index width) paid) _
  · intro query
    rw [BinaryPayloadTrie.read_key,BinaryPayloadTrie.read_key]
    change (store.tree.insert (trim address).1 payload).lookup (trim query).1 = _
    rw [BinaryPayloadTrie.Tree.lookup_insert]
    exact if_congr (sameKey query address) rfl rfl

theorem load_spec {n B D : ℕ} (store : Store) (address : Bits) (frame : Frame n)
    (index : address.length ≤ D) (stored : (BinaryPayloadTrie.read store address).1 = some (writePayload frame).1)
    (fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    (load n store address).1 = some frame ∧ (load n store address).2 ≤ loadBudget n D B := by
  obtain ⟨width,_,decoded,paid⟩ := payload_spec frame fits
  have loaded := BinaryPayloadTrie.read_paid store address (W := payloadWidth n B) index (fun word found => by
    have same := Option.some.inj (found.symm.trans stored)
    rwa [same])
  simp only [load,Bind.bind,Read.bind,stored,decoded,true_and]
  exact Nat.add_le_add loaded paid

end DirectedFlowCutGap.AddressedSamplePayloadStore
