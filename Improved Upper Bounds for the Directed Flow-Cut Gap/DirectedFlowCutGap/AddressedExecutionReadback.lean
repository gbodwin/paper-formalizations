import DirectedFlowCutGap.AddressedPayloadObservation
import DirectedFlowCutGap.CachedReferenceExecution
import DirectedFlowCutGap.CachedWordPairTable

/-! Executable readout of an actual addressed machine trace. A fuel limit
only stops an unfinished run. A halt retains its charged attempt, and the
returned event list charges copying each emitted event and each record step. -/
namespace DirectedFlowCutGap.AddressedExecutionReadback

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PayloadTrieReadProgram (Trie)

structure Execution (C : ℕ) where
  state : BitState C
  events : List Event
  operations : ℕ

def execute {C : ℕ} (program : Program C) : ℕ → BitState C → Option (Execution C)
  | 0,s =>
    let terminal := attempt program s
    if terminal.result.isNone then some ⟨s,[],terminal.operations+8⟩ else none
  | fuel+1,s =>
    let first := attempt program s
    match first.result with
    | none => some ⟨s,[],first.operations+8⟩
    | some step => (execute program fuel step.state).map fun tail =>
      ⟨tail.state,step.events++tail.events,
        first.operations+tail.operations+4*step.events.length+8⟩

structure RetainedExecution (C : ℕ) where
  state : CachedReferenceExecution.FastState C
  events : List Event
  operations : ℕ

def RetainedExecution.freeze {C : ℕ} (result : RetainedExecution C) : Execution C :=
  ⟨result.state.freeze,result.events,result.operations⟩

def executeRetained {C : ℕ} (program : Program C) :
    ℕ → CachedReferenceExecution.FastState C → Option (RetainedExecution C)
  | 0,s =>
    match CachedReferenceExecution.attempt program s with
    | .stopped out pay => some ⟨out,[],pay+8⟩
    | .completed _ => none
  | fuel+1,s =>
    match CachedReferenceExecution.attempt program s with
    | .stopped out pay => some ⟨out,[],pay+8⟩
    | .completed step => (executeRetained program fuel step.state).map fun tail =>
      ⟨tail.state,step.events++tail.events,step.cost+tail.operations+4*step.events.length+8⟩

def executeFromCache {C : ℕ} (program : Program C) (fuel : ℕ) (s : CachedReferenceExecution.FastState C) :
    Option (Execution C) := (executeRetained program fuel s).map RetainedExecution.freeze

theorem executeFromCache_eq {C : ℕ} (program : Program C) (fuel : ℕ)
    (s : CachedReferenceExecution.FastState C) :
    executeFromCache program fuel s = execute program fuel s.freeze := by
  induction fuel generalizing s with
  | zero =>
    have refinement := CachedReferenceExecution.attempt_eq program s
    cases seen : CachedReferenceExecution.attempt program s with
    | stopped out pay =>
      have same := CachedReferenceExecution.stopped_state program seen
      subst out
      rw [seen] at refinement
      simp only [executeFromCache,executeRetained,seen,execute,← refinement,Option.map_some]
      rfl
    | completed step =>
      rw [seen] at refinement
      simp only [executeFromCache,executeRetained,seen,execute,← refinement]
      rfl
  | succ fuel ih =>
    have refinement := CachedReferenceExecution.attempt_eq program s
    cases seen : CachedReferenceExecution.attempt program s with
    | stopped out pay =>
      have same := CachedReferenceExecution.stopped_state program seen
      subst out
      rw [seen] at refinement
      simp only [executeFromCache,executeRetained,seen,execute,← refinement,Option.map_some]
      rfl
    | completed step =>
      rw [seen] at refinement
      have tail := ih step.state
      simp only [executeFromCache] at tail
      simp only [executeFromCache,executeRetained,seen,execute,← refinement,Option.map_map,
        CachedReferenceExecution.FastAttempt.freeze,success,CachedReferenceExecution.FastResult.freeze,
        ← tail,Function.comp_def,RetainedExecution.freeze]

private def executeCached {C : ℕ} (program : Program C) (fuel : ℕ) (s : BitState C) :
    Option (Execution C) :=
  executeFromCache program fuel (CachedReferenceExecution.FastState.ofReference s)

/-- The native path reuses the existing exact cached interpreter. The
terminal state, event order, fuel boundary and modeled work all agree. -/
@[csimp] theorem execute_compiler_eq : @execute = @executeCached := by
  funext C program fuel s
  rw [executeCached,executeFromCache_eq,CachedReferenceExecution.freeze_ofReference]

theorem execute_exact {C t charge : ℕ} {program : Program C} {s out : BitState C} {events : List Event}
    (ran : Run program t charge s events out) (stopped : (attempt program out).result = none)
    (fuel : ℕ) (enough : t ≤ fuel) :
    execute program fuel s = some ⟨out,events,
      charge+(attempt program out).operations+4*events.length+8*(t+1)⟩ := by
  induction ran generalizing fuel with
  | done s =>
    cases fuel <;> simp [execute,stopped]
  | @step s _ result t charge events tick _ ih =>
    have actual : (attempt program s).result = some result := by rwa [attempt_result]
    cases fuel with
    | zero => omega
    | succ gas =>
      simp only [execute,actual,ih stopped gas (by omega),Option.map_some,List.length_append,success_cost actual]
      congr 2
      omega

structure Result (C : ℕ) where
  payload : Option Bits
  state : BitState C
  operations : ℕ

private def finishRead {C : ℕ} (prior : BitState C) (preparation : ℕ) :
    Option (Execution 19) → Option (Result C)
  | none => none
  | some got =>
    let finish (payload : Option Bits) : Result C :=
      ⟨payload,{prior with heap:=got.state.heap,next:=got.state.next,source:=got.state.source},
        preparation+got.operations+4*got.events.length+20⟩
    if got.state.pc = 17 then
      some (finish (some (got.events.filterMap fun event => match event with
        | .emit bit => some bit
        | .request _ => none)))
    else if got.state.pc = 18 then some (finish none) else none

def readValue {C : ℕ} (width : ℕ) (prior : BitState C) (root : Reg) (address : Bits) :
    Option (Result C) :=
  let query := AddressedPayloadObservation.prepare prior root address
  finishRead prior query.2 (execute PayloadTrieEmitProgram.program (7*address.length+4*width+6) query.1)

private def prepareRetained {C : ℕ} (prior : CachedReferenceExecution.FastState C) (root : Reg)
    (address : Bits) : CachedReferenceExecution.FastState 19 × ℕ :=
  let key := trim address
  let before : CachedWordPairTable.Prepared := ⟨prior.store,prior.next,prior.registers.get root,0⟩
  let stored := CachedWordPairTable.word key.1 before
  (⟨stored.store,stored.next,⟨stored.root,prior.registers.get root,[],[]⟩,[],0,prior.source⟩,
    stored.operations+key.2+12)

private theorem prepareRetained_eq {C : ℕ} (prior : CachedReferenceExecution.FastState C) (root : Reg)
    (address : Bits) :
    let cached := prepareRetained prior root address
    (cached.1.freeze,cached.2)=AddressedPayloadObservation.prepare prior.freeze root address := by
  let key := trim address
  let before : CachedWordPairTable.Prepared := ⟨prior.store,prior.next,prior.registers.get root,0⟩
  let finish (s : PackedWordPairTable.Prepared) : BitState 19 × ℕ :=
    (⟨s.heap,s.next,⟨s.root,prior.registers.get root,[],[]⟩,[],0,prior.source⟩,s.operations+key.2+12)
  exact congrArg finish (CachedWordPairTable.freeze_word key.1 before)

structure RetainedRead (C : ℕ) where
  payload : Option Bits
  state : CachedReferenceExecution.FastState C
  operations : ℕ

def RetainedRead.freeze {C : ℕ} (r : RetainedRead C) : Result C := ⟨r.payload,r.state.freeze,r.operations⟩

private def finishRetainedRead {C : ℕ} (prior : CachedReferenceExecution.FastState C) (preparation : ℕ) :
    Option (RetainedExecution 19) → Option (RetainedRead C)
  | none => none
  | some got =>
    let finish (payload : Option Bits) : RetainedRead C :=
      ⟨payload,{prior with store:=got.state.store,next:=got.state.next,source:=got.state.source},
        preparation+got.operations+4*got.events.length+20⟩
    if got.state.pc = 17 then
      some (finish (some (got.events.filterMap fun event => match event with
        | .emit bit => some bit
        | .request _ => none)))
    else if got.state.pc = 18 then some (finish none) else none

private theorem finishRetainedRead_eq {C : ℕ} (prior : CachedReferenceExecution.FastState C)
    (preparation : ℕ) (r : Option (RetainedExecution 19)) :
    (finishRetainedRead prior preparation r).map RetainedRead.freeze =
      finishRead prior.freeze preparation (r.map RetainedExecution.freeze) := by
  cases r with
  | none => rfl
  | some result =>
    by_cases first : result.state.pc=17
    · simp only [finishRetainedRead,finishRead,Option.map_some,RetainedExecution.freeze,
        CachedReferenceExecution.FastState.freeze,first,ite_true,RetainedRead.freeze]
    · by_cases last : result.state.pc=18
      · have different : (18 : Fin 19) ≠ 17 := by decide
        simp only [finishRetainedRead,finishRead,Option.map_some,RetainedExecution.freeze,
          CachedReferenceExecution.FastState.freeze,last,different,ite_false,ite_true,RetainedRead.freeze]
      · simp only [finishRetainedRead,finishRead,Option.map_some,RetainedExecution.freeze,
          CachedReferenceExecution.FastState.freeze,first,last,ite_false,Option.map_none]

def readRetained {C : ℕ} (width : ℕ) (prior : CachedReferenceExecution.FastState C) (root : Reg)
    (address : Bits) : Option (RetainedRead C) :=
  let query := prepareRetained prior root address
  finishRetainedRead prior query.2 (executeRetained PayloadTrieEmitProgram.program (7*address.length+4*width+6) query.1)

theorem readRetained_eq {C : ℕ} (width : ℕ) (prior : CachedReferenceExecution.FastState C) (root : Reg)
    (address : Bits) : (readRetained width prior root address).map RetainedRead.freeze =
      readValue width prior.freeze root address := by
  simp only [readRetained,finishRetainedRead_eq]
  let query := prepareRetained prior root address
  change finishRead prior.freeze query.2
    (executeFromCache PayloadTrieEmitProgram.program (7*address.length+4*width+6) query.1)=_
  rw [executeFromCache_eq]
  let finish (query : BitState 19 × ℕ) :=
    finishRead prior.freeze query.2 (execute PayloadTrieEmitProgram.program (7*address.length+4*width+6) query.1)
  exact congrArg finish (prepareRetained_eq prior root address)

private def readValueCached {C : ℕ} (width : ℕ) (prior : BitState C) (root : Reg) (address : Bits) :
    Option (Result C) :=
  (readRetained width (CachedReferenceExecution.FastState.ofReference prior) root address).map RetainedRead.freeze

/-- Native preparation and execution share one prefix cache. The compiled
reader returns the same complete heap, tape, retained word and charge. -/
@[csimp] theorem readValue_compiler_eq : @readValue = @readValueCached := by
  funext C width prior root address
  simp only [readValueCached,readRetained_eq,CachedReferenceExecution.freeze_ofReference]

private theorem events_decode (word : Bits) :
    (word.map Event.emit).filterMap (fun event => match event with
      | .emit bit => some bit | .request _ => none) = word := by
  induction word with
  | nil => rfl
  | cons b word ih => simp [ih]

theorem readValue_spec {C W : ℕ} (prior : BitState C) (root : Reg) (address : Bits) (s : BinaryPayloadTrie.Store)
    (fits : ReusableAddressedHeap.Fits prior)
    (trie : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree)
    (width : ((BinaryPayloadTrie.read s address).1.getD []).length ≤ W) :
    let n := AddressedPayloadObservation.heapLimit prior address
    let answer := (BinaryPayloadTrie.read s address).1
    ∃ result extra t, readValue W prior root address = some result ∧ result.payload = answer ∧
      t ≤ 7*address.length+4*W+6 ∧
      result.state.heap = prior.heap++extra ∧ extra.length ≤ 2*address.length+1 ∧
      result.state.registers = prior.registers ∧ result.state.stack = prior.stack ∧
      result.state.source = prior.source ∧
      ReusableAddressedHeap.Fits result.state ∧
      Trie (eraseState result.state).heap ((eraseState prior).registers.get root) s.tree ∧
      result.operations ≤ 64*n^3+8*address.length+33+completeBound 19 n n t+8*(W+t+1) := by
  let n := AddressedPayloadObservation.heapLimit prior address
  let query := AddressedPayloadObservation.prepare prior root address
  let answer := (BinaryPayloadTrie.read s address).1
  obtain ⟨t,pay,out,extra,steps,ran,heap,space,cursor,tape,retained,pc,halt,budget⟩ :=
    AddressedPayloadObservation.read prior root address s fits trie
  change (answer.getD []).length ≤ W at width
  change t ≤ 7*address.length+3+PayloadTrieEmitProgram.emitSteps answer at steps
  have emitted : PayloadTrieEmitProgram.emitSteps answer ≤ 4*W+3 := by
    cases seen : answer with
    | none => change 1 ≤ 4*W+3; omega
    | some digits =>
      have fitsWidth : digits.length ≤ W := by first | exact width | rwa [seen] at width
      change 4*digits.length+3 ≤ 4*W+3
      omega
  have enough : t ≤ 7*address.length+4*W+6 := by omega
  have evaluated := execute_exact ran halt _ enough
  let output : BitState C := {prior with heap:=out.heap,next:=out.next,source:=out.source}
  let cost := query.2+pay+(attempt PayloadTrieEmitProgram.program out).operations+
    8*(answer.getD []).length+8*(t+1)+20
  have metadata := PackedWordPairTable.word_spec (trim address).1 (ReusableAddressedHeap.seed_spec fits root)
  have dense : value output.next = output.heap.length := by
    change value out.next = out.heap.length
    have heapUnchanged := (PayloadTrieEmitProgram.run_preserves ran).1
    rw [cursor,heapUnchanged]
    exact metadata.bound.next_value
  have outputWidths : output.Bounded output.records output.heap.length := by
    have keepSize : prior.heap.length ≤ output.heap.length := by
      change _ ≤ out.heap.length
      rw [heap,List.length_append]
      omega
    have heapUnchanged := (PayloadTrieEmitProgram.run_preserves ran).1
    refine ⟨le_rfl,?_,?_,?_,?_⟩
    · change out.next.length ≤ out.heap.length
      rw [cursor,heapUnchanged]
      exact metadata.bound.next_width
    · change Heap.Bounded out.heap.length out.heap
      rw [heapUnchanged]
      exact metadata.bound.heap_bound
    · exact fits.2.2.2.2.1.mono (fun _ h => h.trans keepSize)
    · intro frame member
      exact (fits.2.2.2.2.2 frame member).mono fun _ h => h.trans keepSize
  refine ⟨⟨answer,output,cost⟩,extra,t,?_,rfl,enough,heap,space,rfl,rfl,tape,⟨dense,outputWidths⟩,retained,?_⟩
  · dsimp only [readValue,finishRead]
    rw [evaluated]
    change out.pc = PayloadTrieEmitProgram.terminal answer at pc
    cases selected : answer with
    | none =>
      have atExit : out.pc = 18 := by simpa only [selected,PayloadTrieEmitProgram.terminal] using pc
      have different : (18 : Fin 19) ≠ 17 := by decide
      change (BinaryPayloadTrie.read s address).1 = none at selected
      simp only [atExit,ite_eq_right different,ite_true,selected,Option.getD_none,
        List.map_nil,List.length_nil,Option.some.injEq]
      have noEvents : (answer.getD []).length = 0 := by unfold answer; rw [selected]; rfl
      change Result.mk none output (query.2+(pay+(attempt PayloadTrieEmitProgram.program out).operations+
        4*0+8*(t+1))+4*0+20) = Result.mk none output cost
      apply congrArg (Result.mk none output)
      unfold cost
      rw [noEvents]
      omega
    | some digits =>
      have atExit : out.pc = 17 := by simpa only [selected,PayloadTrieEmitProgram.terminal] using pc
      change (BinaryPayloadTrie.read s address).1 = some digits at selected
      simp only [atExit,ite_true,selected,Option.getD_some,events_decode,List.length_map,Option.some.injEq]
      have length : (answer.getD []).length = digits.length := by unfold answer; rw [selected]; rfl
      change Result.mk (some digits) output (query.2+(pay+(attempt PayloadTrieEmitProgram.program out).operations+
        4*digits.length+8*(t+1))+4*digits.length+20) = Result.mk (some digits) output cost
      apply congrArg (Result.mk (some digits) output)
      unfold cost
      rw [length]
      omega
  · change query.2+pay+(attempt PayloadTrieEmitProgram.program out).operations+
      8*(answer.getD []).length+8*(t+1)+20 ≤
      64*n^3+8*address.length+33+completeBound 19 n n t+8*(W+t+1)
    change (answer.getD []).length ≤ W at width
    change query.2+pay+(attempt PayloadTrieEmitProgram.program out).operations ≤
      64*n^3+8*address.length+13+completeBound 19 n n t at budget
    omega

end DirectedFlowCutGap.AddressedExecutionReadback
