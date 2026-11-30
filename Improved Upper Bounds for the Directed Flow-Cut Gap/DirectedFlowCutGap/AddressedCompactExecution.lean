import DirectedFlowCutGap.AddressedCompactController
import DirectedFlowCutGap.AddressedCachedBootstrap

/-! Execute a fixed program with a compact cache on one extended heap.
The event accumulator records requests and emissions in literal order. -/
namespace DirectedFlowCutGap.AddressedCompactExecution

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Execution)
open AddressedCompactController (RepresentsStore Represents tick tick_spec)
open AddressedCachedBootstrap (emptyState)
open AddressedCompactReadback (Ready)

private def emptyStore : BinaryPayloadStore.Store := ⟨[],[]⟩

private def emptyTrie := BinaryPayloadTrie.ofStore emptyStore

private def emptyRoot := PreparedPayloadTrie.trieInto emptyTrie.tree PackedWordPairTable.empty

private def emptyExtent := PackedWordPairTable.word emptyTrie.next emptyRoot

def start {C : ℕ} (pc : Fin C) (tape : Bits) : Machine C × ℕ :=
  let physical : BitState 244 :=
    ⟨emptyExtent.heap,emptyExtent.next,⟨[],emptyRoot.root,[],emptyExtent.root⟩,[],0,tape⟩
  (⟨physical,[],[],⟨[],[],[],[]⟩,[],pc⟩,emptyExtent.operations+28)

theorem start_spec {C : ℕ} (pc : Fin C) (tape : Bits) :
    Represents (start pc tape).1 (emptyState pc tape) := by
  have root := PreparedPayloadTrie.trie_spec emptyTrie.tree PackedWordPairTable.empty_bound
  have extent := PackedWordPairTable.word_spec emptyTrie.next root.bound
  have kept : PayloadTrieReadProgram.Trie (eraseHeap emptyExtent.heap) (value emptyRoot.root) emptyTrie.tree := by
    obtain ⟨extra,union⟩ := extent.extension
    change emptyExtent.heap=emptyRoot.heap++extra at union
    rw [union,PackedBooleanConstructor.eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend root.representation _
  have fits : ReusableAddressedHeap.Fits (start pc tape).1.physical := by
    refine ⟨extent.bound.next_value,le_rfl,extent.bound.next_width,extent.bound.heap_bound,?_,?_⟩
    · exact ⟨Nat.zero_le _,root.bound.root_width.trans extent.extension.length_le,Nat.zero_le _,extent.bound.root_width⟩
    · intro f found
      cases found
  have ready : Ready (start pc tape).1.physical emptyTrie := ⟨fits,extent.representation,kept⟩
  have empty := AddressedCompactAppend.empty emptyStore 0 rfl
  have store : RepresentsStore (start pc tape).1.physical [] [] := ⟨emptyTrie,emptyStore,
    CachedReferenceHeap.empty,ready,BinaryPayloadTrie.ofStore_represents emptyStore,empty,rfl⟩
  exact ⟨store,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def loop {C : ℕ} (p : Program C) :
    ℕ → Machine C → List Event → ℕ → Option (Execution C)
  | 0,m,events,paid => (tick p m).bind fun first =>
      if first.advanced then none else some ⟨first.state,events.reverse,paid+first.operations+8⟩
  | fuel+1,m,events,paid => (tick p m).bind fun first =>
      if first.advanced then
        loop p fuel first.state (first.events.reverse++events) (paid+first.operations+4*first.events.length+8)
      else some ⟨first.state,events.reverse,paid+first.operations+8⟩

def execute {C : ℕ} (p : Program C) (fuel : ℕ) (m : Machine C) : Option (Execution C) :=
  loop p fuel m [] 0

set_option maxHeartbeats 850000 in
private theorem loop_spec {C t paid : ℕ} {p : Program C} {s out : BitState C} {events : List Event}
    (trace : Run p t paid s events out) (stopped : ImmutableReferenceSimulation.tick p out=none)
    (m : Machine C) (related : Represents m s) (fuel : ℕ) (enough : t≤fuel)
    (previous : List Event) (spent : ℕ) :
    ∃ result fresh, loop p fuel m previous spent=some result ∧ Represents result.state out ∧
      result.events=previous.reverse++events ∧ result.state.physical.heap=m.physical.heap++fresh ∧
      spent≤result.operations := by
  induction trace generalizing m fuel previous spent with
  | done s =>
    obtain ⟨first,fresh,ran,agrees,heap⟩ := tick_spec p m s related
    rw [stopped] at agrees
    obtain ⟨closed,_,keep⟩ := agrees
    refine ⟨⟨first.state,previous.reverse,spent+first.operations+8⟩,fresh,?_,keep,
      (List.append_nil _).symm,heap,?_⟩
    · cases fuel <;> simp only [loop,ran,Option.bind_some,closed,Bool.false_eq_true,ite_false]
    · change spent ≤ spent+first.operations+8
      omega
  | @step s out first t paid events ran tail ih =>
    obtain ⟨step,localHeap,took,agrees,physical⟩ := tick_spec p m s related
    rw [ran] at agrees
    obtain ⟨active,effects,keep⟩ := agrees
    cases fuel with
    | zero => omega
    | succ fuel =>
      let cost := spent+step.operations+4*step.events.length+8
      obtain ⟨last,fresh,after,represented,rest,heap,charged⟩ :=
        ih stopped step.state keep fuel (by omega) (step.events.reverse++previous) cost
      refine ⟨last,localHeap++fresh,?_,represented,?_,?_,?_⟩
      · simp only [loop,took,Option.bind_some,active,ite_true,← show cost=spent+step.operations+4*step.events.length+8 from rfl,
          after]
      · rw [rest,List.reverse_append,List.reverse_reverse,effects,List.append_assoc]
      · rw [heap,physical,List.append_assoc]
      · exact (by unfold cost; omega : spent≤cost).trans charged

theorem execute_spec {C t paid : ℕ} {p : Program C} {s out : BitState C} {events : List Event}
    (trace : Run p t paid s events out) (stopped : ImmutableReferenceSimulation.tick p out=none)
    (m : Machine C) (related : Represents m s) (fuel : ℕ) (enough : t≤fuel) :
    ∃ result fresh, execute p fuel m=some result ∧ Represents result.state out ∧
      result.events=events ∧ result.state.physical.heap=m.physical.heap++fresh := by
  obtain ⟨result,fresh,ran,rep,seen,heap,_⟩ := loop_spec trace stopped m related fuel enough [] 0
  exact ⟨result,fresh,ran,rep,seen,heap⟩

end DirectedFlowCutGap.AddressedCompactExecution
