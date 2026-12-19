import DirectedFlowCutGap.MachineSnapshots

/-! Inspect every instruction boundary in the three machine executions
that transfer the binary counter and prefix. Host preparation, the output
event list, and the implementation's native cache are separate. -/
namespace DirectedFlowCutGap.RetrySnapshots
open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation (Program BitState)
open PhysicalPrefixWrite (blank script write exact_write heap limits)
open AddressedCompactReadback (query query_spec Ready)
open PreparedPayloadTrieArrayBatch (pack pack_spec)
open MachineSnapshots (capture size budget all_states)
open PrefixStateStore (snapshot)

def usage {C : ℕ} (p : Program C) (t : ℕ) (s : BitState C) :=
  ((capture p t s).map size).sum

def reading (prior : BitState 244) (key : Bits) :=
  usage PayloadTrieEmitProgram.program (7*key.length+4*prior.heap.length+6)
    (AddressedPayloadObservation.prepare prior .r1 key).1

def writing (fuel seen : Bits) :=
  usage PayloadTrieReserveCommandProgram.program 3434 (pack blank (script fuel seen) []).1

def measure (fuel seen : Bits) : Option ℕ := do
  let s ← write fuel seen
  let a ← query s.state []
  let _ ← query a.state [true]
  return writing fuel seen + reading s.state [] + reading a.state [true]

def readBudget {R : Type*} [Semiring R] (h a : R) :=
  let m := h+2*a+2
  budget 19 m m (7*a+4*h+6)

def bound {R : Type*} [Semiring R] (n : R) :=
  budget 244 (heap n) (heap n) 3434 +
    readBudget (heap n+3434) 0 + readBudget (heap n+3434+1) 1

private theorem read_le {s : BitState 244} {store : BinaryPayloadTrie.Store}
    (ok : Ready s store) (key : Bits) {h : ℕ} (small : s.heap.length ≤ h) :
    reading s key ≤ readBudget h key.length := by
  have start := (AddressedPayloadObservation.prepare_spec s .r1 key store ok.fits ok.trie).1
  apply (all_states (p:=PayloadTrieEmitProgram.program) _ start).2.trans
  dsimp only [readBudget,AddressedPayloadObservation.heapLimit,budget,MachineSnapshots.allowance]
  gcongr

set_option maxHeartbeats 800000 in
theorem measured (fuel seen : Bits) {n : ℕ} (width : fuel.length+seen.length ≤ n) :
    ∃ v, measure fuel seen = some v ∧ v ≤ bound n := by
  obtain ⟨s,typed,written,ready,same,space,_⟩ := exact_write fuel seen width
  obtain ⟨a,_,first,_,again,more,added,_,_,_,_⟩ :=
    query_spec s.state typed (snapshot fuel seen) [] ready same
  obtain ⟨b,_,second,_⟩ :=
    query_spec a.state typed (snapshot fuel seen) [true] again same
  have cap := (limits fuel seen width).1
  have start := (pack_spec blank (script fuel seen) []).1.mono cap cap
  have w : writing fuel seen ≤ budget 244 (heap n) (heap n) 3434 :=
    (all_states (p:=PayloadTrieReserveCommandProgram.program) 3434 start).2
  have next : a.state.heap.length ≤ heap n+3434+1 := by
    rw [more,List.length_append]
    exact Nat.add_le_add space added
  refine ⟨writing fuel seen + reading s.state [] + reading a.state [true],?_,?_⟩
  · simp [measure,written,first,second]
  · exact Nat.add_le_add (Nat.add_le_add w (read_le ready [] space)) (read_le again [true] next)

end DirectedFlowCutGap.RetrySnapshots
