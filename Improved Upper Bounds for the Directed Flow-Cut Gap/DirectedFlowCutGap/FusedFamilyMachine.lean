import DirectedFlowCutGap.FusedFamilySemantics

/-! One stored family, one machine entry and a trace ending at the
selected payload. All tape events are the physical sampler's requests. -/
namespace DirectedFlowCutGap.FusedFamilyMachine
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open StoredWordFamily (pack pack_spec references)
open StoredCountExecution (cells)
open FusedFamilyProgram (state program)
open FusedFamilyRejection (result)
open FusedFamilyTrace (gas in_range trace fits)
open BooleanTableRead (BoolList)

def input (xs : List Bits) (tape : Bits) : BitState 169 × ℕ :=
  let data := pack xs
  let root := EncodedSequenceAccess.copyBits data.root
  (⟨data.heap,data.next,⟨data.root,[],root.1,[]⟩,[],102,tape⟩,data.operations+root.2+16)

def preparation (N : ℕ) := 64*N^3+4*N+17

theorem ready (xs : List Bits) (tape : Bits) :
    let s := (input xs tape).1
    let N := cells xs
    s.Bounded (N+1) N ∧ s.heap.length = N ∧ (input xs tape).2 ≤ preparation N ∧
    eraseState s = state (eraseHeap (pack xs).heap) (value (pack xs).root) 0 (value (pack xs).root) 0 tape 102 ∧
    s.stack = [] ∧ xs.length ≤ N := by
  obtain ⟨bounded,_,len⟩ := pack_spec xs
  have size : (pack xs).heap.length = cells xs := by
    unfold cells StoredFamilyPolynomial.size
    omega
  have width := bounded.root_width
  have charge := bounded.charge
  have digits := bounded.next_value
  refine ⟨?_,size,?_,?_,rfl,?_⟩
  · rw [← size]
    simp only [input,copiedWord]
    exact ⟨le_rfl,bounded.next_width,bounded.heap_bound,
      ⟨width,Nat.zero_le _,width,Nat.zero_le _⟩,fun _ bad => by cases bad⟩
  · simp only [input,copiedWordCost,preparation,← size]
    omega
  · simp [input,eraseState,State.map,state,Registers.map,copiedWord,digits,eraseHeap,eraseCell,value]
  · omega

attribute [local irreducible] pack input in
set_option maxHeartbeats 550000 in
theorem terminal {xs : List Bits} {tape x : Bits}
    (within : xs[value (result xs.length tape).index]? = some x) :
    let s := (input xs tape).1
    let got := result xs.length tape
    ∃ t q out, t ≤ gas (cells xs) ∧ Run program t q s (got.requests.map Event.request) out ∧
      (attempt program out).result = none ∧
      q+(attempt program out).operations ≤ completeBound 169 (cells xs+1) (cells xs) t ∧
      out.source = got.suffix ∧ BoolList (eraseState out).heap (eraseState out).registers.d x := by
  obtain ⟨bounded,_,_,start,_,len⟩ := ready xs tape
  obtain ⟨_,table,_⟩ := pack_spec xs
  obtain ⟨refs,spine,count,contents⟩ := references table
  obtain ⟨r,found,stored⟩ := contents _ _ within
  rw [← count] at found
  obtain ⟨t,ext,u,v,paid,run⟩ := trace tape spine found
  rw [count] at paid run
  rw [← start] at run
  have stop : tickNatural program (state (eraseHeap (pack xs).heap++ext) u v
      (value (pack xs).root) r (result xs.length tape).suffix 168) = none := rfl
  obtain ⟨q,out,actual,eq,halt,charge,suffix⟩ := terminating_simulation bounded run stop
  refine ⟨t,q,out,paid.trans (fits len),actual,halt,charge,suffix,?_⟩
  rw [eq]
  exact PackedBooleanConstructor.boolList_extend stored ext

end DirectedFlowCutGap.FusedFamilyMachine
