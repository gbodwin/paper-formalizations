import DirectedFlowCutGap.EmittedFamilyProgram

/-! One stored family, one machine entry and a trace of requests followed
by the entire selected payload, including padding. -/
namespace DirectedFlowCutGap.EmittedFamilyMachine
open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open StoredWordFamily (pack pack_spec references)
open StoredCountExecution (cells)
open EmittedFamilyProgram (state program family family_slots print_word chain)
open FusedFamilyRejection (result)
open FusedFamilyTrace (trace fits)
open BooleanTableRead (BoolList)

def input (xs : List Bits) (tape : Bits) : BitState 174 × ℕ :=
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

def gas (N : ℕ) := FusedFamilyTrace.gas N+(4*N+2)

attribute [local irreducible] pack input in
set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
theorem terminal {xs : List Bits} {tape x : Bits}
    (within : xs[value (result xs.length tape).index]? = some x) :
    let s := (input xs tape).1
    let got := result xs.length tape
    ∃ t q out, t ≤ gas (cells xs) ∧
      Run program t q s (got.requests.map Event.request ++ x.map Event.emit) out ∧
      (attempt program out).result = none ∧
      q+(attempt program out).operations ≤ completeBound 174 (cells xs+1) (cells xs) t ∧
      out.source = got.suffix := by
  obtain ⟨bounded,size,_,start,_,len⟩ := ready xs tape
  obtain ⟨_,table,_⟩ := pack_spec xs
  obtain ⟨refs,spine,count,contents⟩ := references table
  obtain ⟨r,found,stored⟩ := contents _ _ within
  rw [← count] at found
  obtain ⟨t,ext,u,v,paid,run⟩ := trace tape spine found
  rw [count] at paid run
  let h := eraseHeap (pack xs).heap++ext
  let a := value (pack xs).root
  let rest := (result xs.length tape).suffix
  have core : NaturalRun program t (state (eraseHeap (pack xs).heap) a 0 a 0 tape 102)
      ((result xs.length tape).requests.map Event.request) (state h u v a r rest 168) :=
    ReferenceProgramLabels.run family FusedFamilyProgram.program program family_slots run
  obtain ⟨tail,flag,print⟩ := print_word (PackedBooleanConstructor.boolList_extend stored ext) u v a rest
  have joined := chain core print
  rw [← start] at joined
  have stop : tickNatural program (state h tail v flag r rest 173) = none := rfl
  obtain ⟨q,out,actual,_,halt,charge,suffix⟩ := terminating_simulation bounded joined stop
  have width : x.length ≤ cells xs := by
    have bound := StoredFamilyOutput.word_length within
    unfold cells StoredFamilyPolynomial.size
    omega
  exact ⟨t+(4*x.length+2),q,out,Nat.add_le_add (paid.trans (fits len)) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 width) 2),actual,halt,charge,suffix⟩

end DirectedFlowCutGap.EmittedFamilyMachine
