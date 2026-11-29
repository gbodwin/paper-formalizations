import DirectedFlowCutGap.AddressedCachedController

/-! Construct the empty logical cache from eight fixed payload slots. The
only runtime input data are the initial program label and the original tape. -/
namespace DirectedFlowCutGap.AddressedCachedBootstrap

open BinaryArithmetic ImmutableReferenceSimulation BooleanTableRead
open PayloadTrieReadProgram (Trie)
open PackedWordPairTable (word word_spec)
open AddressedCachedController (Machine Represents RepresentsStore ExtentWithin)

private def seed : BinaryPayloadStore.Store :=
  ⟨(8 : ℕ).bits,
    [⟨[],[]⟩,⟨(1 : ℕ).bits,[]⟩,
      ⟨(2 : ℕ).bits,[true]⟩,⟨(3 : ℕ).bits,[true]⟩,⟨(4 : ℕ).bits,[]⟩,
      ⟨(5 : ℕ).bits,[true]⟩,⟨(6 : ℕ).bits,[true]⟩,⟨(7 : ℕ).bits,[]⟩]⟩

private theorem seed_layout : AddressedCachedHeapAppend.Represents CachedReferenceHeap.empty seed 0 := by
  have empty : PayloadTrieArrayPush.Represents seed 0 #[] := by
    refine ⟨by decide,by decide,?_⟩
    intro i within
    simp at within
  have entry (base : ℕ) (found : BinaryPayloadStore.observe (base+2) seed.slots = some []) :
      BinaryPayloadBlockMove.Segment (base+2) seed.slots (#[[]] : Array Bits).toList := by
    intro i within
    have atZero : i = 0 := by simpa using within
    subst i
    exact found
  have payload : PayloadTrieArrayPush.Represents seed 2 #[[]] := ⟨by decide,by decide,entry 2 (by decide)⟩
  have counters : PayloadTrieArrayPush.Represents seed 5 #[[]] := ⟨by decide,by decide,entry 5 (by decide)⟩
  have zero : (0 : ℕ).bits = [] := rfl
  simpa [AddressedCachedHeapAppend.Represents,CachedReferenceHeap.empty,Array.map_empty,Array.map_singleton,zero] using
    And.intro empty (And.intro payload counters)

private def pack : BitState 244 × ℕ :=
  let migration := BinaryPayloadTrie.ofStorePaid seed
  let root := PreparedPayloadTrie.trieInto migration.1.tree PackedWordPairTable.empty
  let extent := word migration.1.next root
  (⟨extent.heap,extent.next,⟨[],root.root,[],extent.root⟩,[],0,[]⟩,migration.2+extent.operations+24)

def emptyState {C : ℕ} (pc : Fin C) (tape : Bits) : BitState C :=
  ⟨[],[],⟨[],[],[],[]⟩,[],pc,tape⟩

def start {C : ℕ} (pc : Fin C) (tape : Bits) : Machine C × ℕ :=
  (⟨{pack.1 with source := tape},[],[],⟨[],[],[],[]⟩,[],pc⟩,pack.2+4)

theorem empty_bounded {C : ℕ} (pc : Fin C) (tape : Bits) : (emptyState pc tape).Bounded 1 0 := by
  simp [emptyState,State.Bounded,State.records,ImmutableReferenceSimulation.Heap.Bounded,Registers.All]

theorem start_cost {C : ℕ} (pc : Fin C) (tape : Bits) :
    (start pc tape).2 = (start (0 : Fin 1) []).2 := rfl

theorem start_space {C : ℕ} (pc : Fin C) (tape : Bits) :
    (start pc tape).1.physical.heap.length = (start (0 : Fin 1) []).1.physical.heap.length := rfl

theorem start_records {C : ℕ} (pc : Fin C) (tape : Bits) :
    (start pc tape).1.physical.records = (start (0 : Fin 1) []).1.physical.records := rfl

theorem start_with_extent {C : ℕ} (pc : Fin C) (tape : Bits) :
    Represents (start pc tape).1 (emptyState pc tape) ∧ ExtentWithin (start pc tape).1 8 := by
  let typed := (BinaryPayloadTrie.ofStorePaid seed).1
  let root := PreparedPayloadTrie.trieInto typed.tree PackedWordPairTable.empty
  let extent := word typed.next root
  have stored := PreparedPayloadTrie.trie_spec typed.tree PackedWordPairTable.empty_bound
  have grown := word_spec typed.next stored.bound
  have typedOk : typed.Represents seed := by
    dsimp only [typed]
    rw [(BinaryPayloadTrie.ofStorePaid_spec seed).1]
    exact BinaryPayloadTrie.ofStore_represents seed
  have trie : Trie (eraseHeap extent.heap) (value root.root) typed.tree := by
    obtain ⟨extra,union⟩ := grown.extension
    rw [union,PackedBooleanConstructor.eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend stored.representation _
  have ready : ReusableAddressedHeap.Fits (start pc tape).1.physical := by
    refine ⟨grown.bound.next_value,le_rfl,grown.bound.next_width,grown.bound.heap_bound,?_,?_⟩
    · exact ⟨Nat.zero_le _,stored.bound.root_width.trans grown.extension.length_le,Nat.zero_le _,grown.bound.root_width⟩
    · intro f found
      cases found
  have room : value ([] : Bits)+CachedReferenceHeap.empty.cells.size+CachedReferenceHeap.empty.cellPrefix.size+
      CachedReferenceHeap.empty.countPrefix.size+6 ≤ value seed.next := by decide
  have store : RepresentsStore (start pc tape).1.physical [] [] :=
    ⟨typed,seed,CachedReferenceHeap.empty,ready,trie,grown.representation,typedOk,seed_layout,room,rfl⟩
  have digits : typed.next = (8 : ℕ).bits := typedOk.1
  have canonical : typed.next.length = (value typed.next).size := by
    rw [digits,value_bits,Nat.size_eq_bits_len]
  have fixed : value typed.next ≤ 8 := by rw [digits,value_bits]
  exact ⟨⟨store,rfl,rfl,rfl,rfl,rfl⟩,⟨Nat.zero_le _,typed.next,grown.representation,canonical,fixed⟩⟩

theorem start_spec {C : ℕ} (pc : Fin C) (tape : Bits) :
    Represents (start pc tape).1 (emptyState pc tape) := (start_with_extent pc tape).1

end DirectedFlowCutGap.AddressedCachedBootstrap
