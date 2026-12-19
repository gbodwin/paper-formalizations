import DirectedFlowCutGap.PrefixStateStore
import DirectedFlowCutGap.AddressedCompactReadback

/-! Two fixed addresses on the reserve-and-write machine. Only the payload
widths vary. The script uses a constant instruction allowance since each
write takes a reference to the payload prepared by the charged packer. -/
namespace DirectedFlowCutGap.PhysicalPrefixWrite
open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation ImmutableReferenceTerminal
open PrefixStateStore (empty snapshot)
open PreparedPayloadTrieArrayBatch (Script pack heapBudget pack_spec)
open PayloadTrieReserveCommandProgram (program reserve_run_bit matches_reference)
open AddressedCompactReadback (Ready)

def blank := BinaryPayloadTrie.ofStore empty

def script (fuel seen : Bits) : Script :=
  ⟨[.write [] fuel, .write [true] seen], [false,true], 0⟩

theorem specification (fuel seen : Bits) :
    PayloadTrieCommands.referenceRun (script fuel seen).commands
      (BinaryPayloadStore.allocate empty (script fuel seen).count).1.1 =
      some (snapshot fuel seen) := by
  simp only [script,PayloadTrieCommands.referenceRun,PayloadTrieCommands.referenceStep,
    BinaryPayloadStore.write_value]
  rfl

theorem instruction_limit (fuel seen : Bits) :
    PayloadTrieReserveCommandProgram.stepBudget blank (script fuel seen).commands
      (script fuel seen).count ≤ 3434 :=
  AddressedCachedAllocation.fuelPlan_enough blank (script fuel seen)

theorem size (fuel seen : Bits) :
    PreparedPayloadTrieCommands.scriptSize (script fuel seen).commands =
      fuel.length+1+(seen.length+1+1) := by
  change (fuel.length+0+1)+((seen.length+1+1)+0) = _
  simp

def write (fuel seen : Bits) : Option AddressedCompactAppend.Result :=
  let start := pack blank (script fuel seen) []
  AddressedCompactAppend.finishRun 0 start.2 0
    (AddressedExecutionReadback.execute program 3434 start.1)

def heap {R : Type*} [Semiring R] (n : R) := 7*(n+3)+9

def charge {R : Type*} [Semiring R] (c h t : R) :=
  (c+16+128)*t*(h+h+2*t+1)^2+(c+16+128)*(h+t+1)*(h+t+1)

def budget {R : Type*} [Semiring R] (n : R) :=
  64*(heap n)^3+18*(n+3)+25+charge 244 (heap n) 3434+8*(3434+1)+12

theorem limits (fuel seen : Bits) {n : ℕ} (width : fuel.length+seen.length ≤ n) :
    heapBudget blank (script fuel seen) ≤ heap n ∧
    PreparedPayloadTrieCommands.scriptSize (script fuel seen).commands ≤ n+3 := by
  unfold heapBudget
  rw [size]
  change 7*_+1+2*0+2*2+4 ≤ 7*(n+3)+9 ∧ _
  omega

set_option maxHeartbeats 1200000 in
theorem exact_write (fuel seen : Bits) {n : ℕ} (width : fuel.length+seen.length ≤ n) :
    ∃ result typed,
      write fuel seen = some result ∧ Ready result.state typed ∧
      typed.Represents (snapshot fuel seen) ∧ result.state.heap.length ≤ heap n+3434 ∧
      result.operations ≤ budget n := by
  let s := script fuel seen
  let start := pack blank s []
  let h := heapBudget blank s
  obtain ⟨bounded,dense,_,base,count,rows,tree,paid⟩ := pack_spec blank s []
  obtain ⟨t,fee,out,_,steps,_,trace,_,_,_,_,answer,_,extent,_,halt,cost⟩ :=
    reserve_run_bit blank s.commands s.count start.1 bounded rfl dense base count rows tree
  have same : blank.Represents empty := BinaryPayloadTrie.ofStore_represents empty
  have actual := matches_reference same answer
  have reference : PayloadTrieCommands.referenceRun s.commands
      (BinaryPayloadStore.allocate empty s.count).1.1 = some (snapshot fuel seen) :=
    specification fuel seen
  rw [reference] at actual
  obtain ⟨updated,related,pc,root⟩ := actual
  have stopped : out.pc=137 := pc
  have depth : t ≤ 3434 := steps.trans (instruction_limit fuel seen)
  have reached := AddressedExecutionReadback.execute_exact trace halt 3434 depth
  have len : (BinaryPayloadTrie.allocate blank s.count).1.1.next=updated.next :=
    related.1.symm
  have ready : Ready out updated :=
    ⟨ReusableAddressedHeap.run trace (AddressedArrayContinuation.packed_fits blank s []),
      len ▸ extent,root⟩
  let bill := start.2+(fee+(attempt program out).operations+8*(t+1))+12
  let result : AddressedCompactAppend.Result := ⟨out,bill⟩
  obtain ⟨heapCap,sizeCap⟩ := limits fuel seen width
  change h ≤ heap n at heapCap
  refine ⟨result,updated,?_,ready,related,?_,?_⟩
  · change AddressedCompactAppend.finishRun 0 start.2 0
      (AddressedExecutionReadback.execute program 3434 start.1) = some result
    simp only [AddressedCompactAppend.finishRun,reached,stopped,ite_true,Nat.zero_add,Nat.add_zero,
      List.length_nil,Nat.mul_zero,result,bill]
  · have bound : out.heap.length+out.stack.length+1 ≤ h+3434 :=
      (reached_bounded trace bounded depth).1
    change out.heap.length ≤ heap n+3434
    omega
  · have p : start.2 ≤ 64*(heap n)^3+18*(n+3)+25 := by
      apply paid.trans
      change 64*h^3+18*PreparedPayloadTrieCommands.scriptSize (script fuel seen).commands+25 ≤ _
      gcongr
    have q : fee+(attempt program out).operations ≤ charge 244 (heap n) 3434 := by
      apply cost.trans
      change charge 244 h t ≤ _
      unfold charge
      gcongr
    change bill ≤ budget n
    unfold budget bill
    omega

end DirectedFlowCutGap.PhysicalPrefixWrite
