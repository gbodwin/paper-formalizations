import DirectedFlowCutGap.AddressedLiveSampleStore
import DirectedFlowCutGap.CanonicalArithmeticProgram
import DirectedFlowCutGap.PayloadTrieEmitProgram
import DirectedFlowCutGap.AddressedExecutionReadback

/-! Add two stored index words and use their canonical sum as a trie key in
one addressed execution. The payload is emitted from the same heap. -/
namespace DirectedFlowCutGap.AddressedSampleLookupProgram

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open PhysicalCoverAccess (Read)
open PayloadTrieReadProgram (Trie)
open AddressedLiveSampleStore (Arena)
open PackedWordPairTable (Extends word word_spec)
open AddressedSampleFrameCodec (Frame readPayload writePayload payloadBudget payload_spec)

private def arithmeticLabel (pc : Fin 116) : Fin 136 := ⟨pc.val,by omega⟩
private def lookupLabel (pc : Fin 19) : Fin 136 := ⟨pc.val+116,by omega⟩
def terminal (answer : Option Bits) : Fin 136 := lookupLabel (PayloadTrieEmitProgram.terminal answer)

def program : Program 136 := fun pc =>
  if pc.val = 115 then .move .r0 .r3 135
  else if h : pc.val < 116 then
    ReferenceProgramLabels.instruction arithmeticLabel (CanonicalArithmeticProgram.program ⟨pc.val,h⟩)
  else if h : pc.val < 135 then
    ReferenceProgramLabels.instruction lookupLabel (PayloadTrieEmitProgram.program ⟨pc.val-116,by omega⟩)
  else .move .r1 .r2 116

private theorem arithmetic_slots (pc : Fin 116) (continues : CanonicalArithmeticProgram.program pc ≠ .halt) :
    program (arithmeticLabel pc) =
      ReferenceProgramLabels.instruction arithmeticLabel (CanonicalArithmeticProgram.program pc) := by
  by_cases last : pc.val = 115
  · have endPc : pc = 115 := Fin.ext last
    subst pc
    exact (continues rfl).elim
  · simp [program,arithmeticLabel,last,pc.isLt]

private theorem lookup_slots (pc : Fin 19) :
    program (lookupLabel pc) =
      ReferenceProgramLabels.instruction lookupLabel (PayloadTrieEmitProgram.program pc) := by
  simp [program,lookupLabel,show ¬pc.val+116=115 by omega,show ¬pc.val+116<116 by omega,
    show pc.val+116<135 by omega]

private theorem terminal_halt (answer : Option Bits) : program (terminal answer) = .halt := by
  rw [terminal,lookup_slots]
  cases answer <;> rfl

def entry : Fin 136 := arithmeticLabel (CanonicalArithmeticProgram.top false)

private def key (xs ys : Bits) : Bits := CanonicalArithmeticProgram.result false xs ys

private theorem key_value (xs ys : Bits) : key xs ys = (value xs+value ys).bits := by
  have h := normal_bits (trim_spec (add false xs ys).1).1
  rw [(trim_spec (add false xs ys).1).2.1,(add_spec false xs ys).1] at h
  simpa [key,CanonicalArithmeticProgram.result,CanonicalArithmeticProgram.raw] using h.symm

private theorem key_width (xs ys : Bits) : (key xs ys).length ≤ xs.length+ys.length+1 := by
  have trimmed := (trim_spec (add false xs ys).1).2.2.1
  have raw := (add_spec false xs ys).2.1
  have maxLe : max xs.length ys.length ≤ xs.length+ys.length := by omega
  exact trimmed.trans (raw.trans (Nat.add_le_add_right maxLe 1))

private theorem expected (store : BinaryPayloadTrie.Store) (xs ys : Bits) :
    (BinaryPayloadTrie.read store (value xs+value ys).bits).1 = store.tree.lookup (key xs ys) := by
  rw [BinaryPayloadTrie.read_key]
  congr 1
  have exactKey := normal_bits (trim_spec (value xs+value ys).bits).1
  rw [(trim_spec (value xs+value ys).bits).2.1,value_bits] at exactKey
  exact exactKey.symm.trans (key_value xs ys).symm

private theorem join {s u v : NaturalState 136} {t k : ℕ} {events more : List Event}
    (first : NaturalRun program t s events u) (second : NaturalRun program k u more v) :
    NaturalRun program (t+k) s (events++more) v := by
  induction first with
  | done s => simpa using second
  | step head _ ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,List.append_assoc] using
      NaturalRun.step head (ih second)

private def readStart (heap : NaturalHeap) (next sum root : ℕ) (source : Bits) : NaturalState 12 :=
  ⟨heap,next,⟨sum,root,root,sum⟩,[],0,source⟩

set_option maxHeartbeats 1100000 in
private theorem read_high {xs ys : Bits} {tree : BinaryPayloadTrie.Tree}
    (input : NaturalState 116) (pc : input.pc = CanonicalArithmeticProgram.top false)
    (dense : input.next = input.heap.length) (empty : input.stack = [])
    (left : BoolList input.heap input.registers.a xs) (right : BoolList input.heap input.registers.b ys)
    (root : Trie input.heap input.registers.c tree) :
    let answer := tree.lookup (key xs ys)
    ∃ t out, t ≤ CanonicalArithmeticProgram.instructions false xs ys+2+
        PayloadTrieReadProgram.stepBudget (key xs ys)+PayloadTrieEmitProgram.emitSteps answer ∧
      NaturalRun program t (ReferenceProgramLabels.state arithmeticLabel input)
        ((answer.getD []).map Event.emit) out ∧
      out.heap.length = input.heap.length+CanonicalArithmeticProgram.rawCells false xs ys+(key xs ys).length ∧
      out.next = out.heap.length ∧ out.source = input.source ∧ out.pc = terminal answer ∧
      Trie out.heap input.registers.c tree := by
  obtain ⟨more,sum,moreSize,addition,sumBits⟩ :=
    CanonicalArithmeticProgram.canonical_high false input pc dense left right empty
  let heap := input.heap++more
  let next := input.next+more.length
  let oldRoot := input.registers.c
  let source := input.source
  let finishAdd : NaturalState 136 :=
    ⟨heap,next,⟨input.registers.a,input.registers.b,oldRoot,sum⟩,[],115,source⟩
  let moveSum : NaturalState 136 :=
    ⟨heap,next,⟨sum,input.registers.b,oldRoot,sum⟩,[],135,source⟩
  let before := readStart heap next sum oldRoot source
  let startLookup : NaturalState 136 :=
    ⟨heap,next,⟨sum,oldRoot,oldRoot,sum⟩,[],116,source⟩
  have added : NaturalRun program (CanonicalArithmeticProgram.instructions false xs ys)
      (ReferenceProgramLabels.state arithmeticLabel input) [] finishAdd := by
    exact ReferenceProgramLabels.run arithmeticLabel CanonicalArithmeticProgram.program program arithmetic_slots addition
  have first : tickNatural program finishAdd = some ⟨moveSum,[],0⟩ := by
    simp [tickNatural,program,finishAdd,moveSum,Registers.get,Registers.set]
  have second : tickNatural program moveSum = some ⟨startLookup,[],0⟩ := by
    simp [tickNatural,program,moveSum,startLookup,Registers.get,Registers.set]
  have extended := PayloadTrieWriteProgram.trie_extend root more
  obtain ⟨steps,after,bound,lookup,sameHeap,sameNext,sameSource,done⟩ :=
    PayloadTrieEmitProgram.read_high before rfl sumBits extended
  change steps ≤ PayloadTrieReadProgram.stepBudget (key xs ys)+
    PayloadTrieEmitProgram.emitSteps (tree.lookup (key xs ys)) at bound
  have copied := ReferenceProgramLabels.run lookupLabel PayloadTrieEmitProgram.program program
    (fun pc _ => lookup_slots pc) lookup
  have readRun : NaturalRun program steps startLookup
      (((tree.lookup (key xs ys)).getD []).map Event.emit) (ReferenceProgramLabels.state lookupLabel after) := copied
  have routed : NaturalRun program (2+steps) finishAdd (((tree.lookup (key xs ys)).getD []).map Event.emit)
      (ReferenceProgramLabels.state lookupLabel after) := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      NaturalRun.step first (NaturalRun.step second readRun)
  refine ⟨CanonicalArithmeticProgram.instructions false xs ys+(2+steps),ReferenceProgramLabels.state lookupLabel after,
    by omega,?_,?_,?_,sameSource,?_,?_⟩
  · simpa only [List.nil_append] using join added routed
  · change after.heap.length = _
    rw [sameHeap]
    simp [before,readStart,heap,moreSize,key,Nat.add_assoc]
  · change after.next = after.heap.length
    rw [sameNext,sameHeap]
    simp [before,readStart,heap,next,dense]
  · exact congrArg lookupLabel done
  · change Trie after.heap input.registers.c tree
    rw [sameHeap]
    exact extended

private def initialNat (input : BitState 136) : NaturalState 116 :=
  ⟨eraseHeap input.heap,value input.next,(eraseState input).registers,[],CanonicalArithmeticProgram.top false,input.source⟩

set_option maxHeartbeats 1300000 in
theorem read_bit_with_growth {H B : ℕ} (input : BitState 136) (bounded : input.Bounded H B)
    (pc : input.pc = entry) (stack : input.stack = []) (dense : value input.next = input.heap.length)
    (xs ys : Bits) (store : BinaryPayloadTrie.Store)
    (left : BoolList (eraseHeap input.heap) (eraseState input).registers.a xs)
    (right : BoolList (eraseHeap input.heap) (eraseState input).registers.b ys)
    (root : Trie (eraseHeap input.heap) (eraseState input).registers.c store.tree) :
    let answer := (BinaryPayloadTrie.read store (value xs+value ys).bits).1
    ∃ t charge out, t ≤ 200*(xs.length+ys.length+2)^2+2+
        7*(xs.length+ys.length+1)+3+PayloadTrieEmitProgram.emitSteps answer ∧
      Run program t charge input ((answer.getD []).map Event.emit) out ∧
      Extends input.heap out.heap ∧ value out.next = out.heap.length ∧ out.source = input.source ∧
      out.pc = terminal answer ∧ Trie (eraseHeap out.heap) (eraseState input).registers.c store.tree ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 136 H B t ∧
      out.heap.length ≤ input.heap.length+3*(xs.length+ys.length)+4 := by
  have known : (initialNat input).next = (initialNat input).heap.length := by
    simpa [initialNat,eraseHeap] using dense
  have sameInput : ReferenceProgramLabels.state arithmeticLabel (initialNat input) = eraseState input := by
    cases input with
    | mk heap next registers frames counter source =>
      change frames = [] at stack
      change counter = entry at pc
      subst frames
      subst counter
      rfl
  obtain ⟨t,final,time,trace,heapSize,next,source,exit,retained⟩ :=
    read_high (initialNat input) rfl known rfl left right root
  rw [sameInput] at trace
  have stopped : tickNatural program final = none := by rw [tickNatural,exit,terminal_halt]
  obtain ⟨charge,out,run,erased,halt,paid,_⟩ := terminating_simulation bounded trace stopped
  have cost := CanonicalArithmeticProgram.instructions_bound false xs ys
  have width := key_width xs ys
  simp only [expected]
  refine ⟨t,charge,out,?_,run,PayloadTrieWriteProgram.run_extends run,?_,?_,?_,?_,halt,paid,?_⟩
  · unfold PayloadTrieReadProgram.stepBudget at time
    omega
  · have h : (eraseState out).next = (eraseState out).heap.length := erased ▸ next
    simpa [eraseState,State.map] using h
  · exact (congrArg State.source erased).trans source
  · exact (congrArg State.pc erased).trans exit
  · change Trie (eraseState out).heap _ _
    rw [erased]
    exact retained
  · have outputCells : out.heap.length = final.heap.length := by
      rw [← erased]
      simp [eraseState,State.map]
    have inputCells : (initialNat input).heap.length = input.heap.length := by
      simp [initialNat,eraseHeap]
    have added := BinaryAdditionProgram.cells_bound false xs ys
    change final.heap.length = (initialNat input).heap.length+
      BinaryAdditionProgram.cells false xs ys+(key xs ys).length at heapSize
    rw [outputCells,heapSize,inputCells]
    omega

/-- Prepare both indices on the live heap while keeping the trie root. -/
def prepare (arena : Arena) (first offset source : Bits) : BitState 136 × ℕ :=
  let left := word first arena.memory
  let right := word offset left
  (⟨right.heap,right.next,⟨left.root,right.root,arena.memory.root,[]⟩,[],entry,source⟩,
    right.operations+12)

private def capacity (arena : Arena) (first offset : Bits) : ℕ :=
  arena.memory.heap.length+2*first.length+2*offset.length+3

private theorem prepare_spec {arena : Arena} {store : BinaryPayloadTrie.Store}
    (represented : arena.Represents store) (first offset source : Bits) :
    let input := prepare arena first offset source
    let size := capacity arena first offset
    input.1.Bounded size size ∧ ReusableAddressedHeap.Fits input.1 ∧
      Extends arena.memory.heap input.1.heap ∧
      BoolList (eraseHeap input.1.heap) (eraseState input.1).registers.a first ∧
      BoolList (eraseHeap input.1.heap) (eraseState input.1).registers.b offset ∧
      Trie (eraseHeap input.1.heap) (eraseState input.1).registers.c store.tree ∧
      input.2 ≤ 64*size^3+12 ∧ input.1.heap.length+1 = size := by
  obtain ⟨ready,_,_,trie,_,_⟩ := represented
  let left := word first arena.memory
  let right := word offset left
  have ls := word_spec first ready
  have rs := word_spec offset ls.bound
  have fresh := ls.extension.trans rs.extension
  have size : right.heap.length+1 = capacity arena first offset := by
    rw [rs.length,ls.length]
    unfold capacity
    omega
  have room : (word offset (word first arena.memory)).heap.length ≤ capacity arena first offset := by
    change right.heap.length ≤ _
    rw [← size]
    exact Nat.le_succ _
  have roots : (⟨left.root,right.root,arena.memory.root,[]⟩ : Registers Bits).All
      (fun index => index.length ≤ right.heap.length) :=
    ⟨ls.bound.root_width.trans rs.extension.length_le,
      rs.bound.root_width,ready.root_width.trans fresh.length_le,by simp⟩
  have fit : ReusableAddressedHeap.Fits (prepare arena first offset source).1 :=
    ⟨rs.bound.next_value,le_rfl,rs.bound.next_width,rs.bound.heap_bound,roots,by simp [prepare]⟩
  have bounded : (prepare arena first offset source).1.Bounded (capacity arena first offset)
      (capacity arena first offset) := by
    exact fit.2.mono (by simpa [prepare,State.records] using size.le) room
  refine ⟨bounded,fit,fresh,rs.extension.word ls.representation,rs.representation,?_,?_,size⟩
  · obtain ⟨added,after⟩ := fresh
    change Trie (eraseHeap right.heap) (value arena.memory.root) store.tree
    rw [after,PackedBooleanConstructor.eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend trie (eraseHeap added)
  · change right.operations+12 ≤ 64*(capacity arena first offset)^3+12
    exact Nat.add_le_add_right (rs.bound.charge.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 3))) _

/-- The actual program emits the stored word from the shared live arena and
extends that arena by a physical prefix. The sum and lookup consume no source
bits, and the charge includes the final halt. -/
theorem read_in_arena {arena : Arena} {store : BinaryPayloadTrie.Store}
    (represented : arena.Represents store) (first offset source : Bits) :
    let input := prepare arena first offset source
    let size := capacity arena first offset
    let answer := (BinaryPayloadTrie.read store (value first+value offset).bits).1
    ∃ t charge out, t ≤ 200*(first.length+offset.length+2)^2+2+
        7*(first.length+offset.length+1)+3+PayloadTrieEmitProgram.emitSteps answer ∧
      Run program t charge input.1 ((answer.getD []).map Event.emit) out ∧
      Extends arena.memory.heap out.heap ∧ value out.next = out.heap.length ∧ out.source = source ∧
      out.pc = terminal answer ∧ Trie (eraseHeap out.heap) (value arena.memory.root) store.tree ∧
      (attempt program out).result = none ∧
      input.2+charge+(attempt program out).operations ≤ 64*size^3+12+completeBound 136 size size t := by
  obtain ⟨bounded,fit,preparation,left,right,root,prepPaid,_⟩ := prepare_spec represented first offset source
  obtain ⟨t,charge,out,time,executed,extended,next,tape,exit,retained,halt,paid,_⟩ :=
    read_bit_with_growth (prepare arena first offset source).1 bounded rfl rfl fit.1 first offset store left right root
  refine ⟨t,charge,out,time,executed,preparation.trans extended,next,tape,exit,retained,halt,?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add prepPaid paid

private def lookupSteps (width payloadWidth : ℕ) : ℕ :=
  200*(width+2)^2+2+7*(width+1)+3+4*payloadWidth+3

private def lookupFuel (first offset : Bits) (payloadWidth : ℕ) : ℕ :=
  lookupSteps (first.length+offset.length) payloadWidth

private def eventBit : Event → Option Bool
  | .emit bit => some bit
  | .request _ => none

private theorem emit_bits (payload : Bits) : (payload.map Event.emit).filterMap eventBit = payload := by
  induction payload with
  | nil => rfl
  | cons bit rest ih => simp [eventBit,ih]

private def withOutput (arena : Arena) (out : BitState 136) : Arena :=
  {arena with memory := ⟨out.heap,out.next,arena.memory.root,0⟩}

/-- A missing key is a completed lookup with no payload. An absent outer
result denotes an unfinished or invalid machine observation. -/
def readWord (arena : Arena) (first offset source : Bits) : Read (Option Bits × Arena) :=
  let input := prepare arena first offset source
  match AddressedExecutionReadback.execute program (lookupFuel first offset arena.payloadTotal) input.1 with
  | none => (none,input.2+4)
  | some answer =>
    let next := withOutput arena answer.state
    let paid := input.2+answer.operations+4*answer.events.length+8
    if answer.state.pc = terminal (some []) then (some (some (answer.events.filterMap eventBit),next),paid)
    else if answer.state.pc = terminal none then (some (none,next),paid)
    else (none,paid)

set_option maxHeartbeats 1500000 in
theorem readWord_spec_with_growth {arena : Arena} {store : BinaryPayloadTrie.Store}
    (represented : arena.Represents store) (first offset source : Bits) :
    let answer := (BinaryPayloadTrie.read store (value first+value offset).bits).1
    let size := capacity arena first offset
    let fuel := lookupFuel first offset arena.payloadTotal
    ∃ next, (readWord arena first offset source).1 = some (answer,next) ∧ next.Represents store ∧
      Extends arena.memory.heap next.memory.heap ∧ next.payloadTotal = arena.payloadTotal ∧
      (readWord arena first offset source).2 ≤
        64*size^3+12+completeBound 136 size size fuel+8*arena.payloadTotal+8*(fuel+1)+8 ∧
      next.memory.heap.length ≤ arena.memory.heap.length+5*(first.length+offset.length)+6 := by
  let input := prepare arena first offset source
  let answer := (BinaryPayloadTrie.read store (value first+value offset).bits).1
  let fuel := lookupFuel first offset arena.payloadTotal
  let size := capacity arena first offset
  obtain ⟨bounded,fit,preparation,left,right,root,prepPaid,preparedSize⟩ := prepare_spec represented first offset source
  obtain ⟨t,charge,out,time,executed,extended,_,_,exit,trie,halt,paid,outSize⟩ :=
    read_bit_with_growth input.1 bounded rfl rfl fit.1 first offset store left right root
  obtain ⟨old,limit,limitWidth,_,extent,occupied⟩ := represented
  have seenWidth : (answer.getD []).length ≤ arena.payloadTotal := by
    cases found : answer with
    | none => simp
    | some payload =>
      have stored : store.tree.lookup (key first offset) = some payload :=
        (expected store first offset).symm.trans found
      simpa only [Option.getD_some] using occupied _ _ stored
  have emitBound : PayloadTrieEmitProgram.emitSteps answer ≤ 4*arena.payloadTotal+3 := by
    cases h : answer <;> simp only [PayloadTrieEmitProgram.emitSteps,h,Option.getD_some,Option.getD_none] at seenWidth ⊢ <;> omega
  have enough : t ≤ fuel := by
    change t ≤ 200*(first.length+offset.length+2)^2+2+
      7*(first.length+offset.length+1)+3+PayloadTrieEmitProgram.emitSteps answer at time
    unfold fuel lookupFuel lookupSteps
    omega
  let next := withOutput arena out
  let paidRun := charge+(attempt program out).operations+4*(answer.getD []).length+8*(t+1)
  have exactRun : AddressedExecutionReadback.execute program fuel input.1 =
      some ⟨out,(answer.getD []).map Event.emit,paidRun⟩ := by
    simpa only [List.length_map] using AddressedExecutionReadback.execute_exact executed halt fuel enough
  have result : readWord arena first offset source =
      (some (answer,next),input.2+paidRun+4*(answer.getD []).length+8) := by
    simp only [readWord]
    rw [exactRun]
    dsimp only
    cases observed : answer with
    | none =>
      have missed : out.pc = terminal none := exit.trans (congrArg terminal observed)
      have distinct : terminal none ≠ terminal (some []) := by decide
      have wrong : out.pc ≠ terminal (some []) := fun wouldHit => distinct (missed.symm.trans wouldHit)
      rw [ite_eq_right wrong,ite_eq_left missed]
      simp only [List.length_map,Option.getD_none]
      rfl
    | some payload =>
      have known : out.pc = terminal (some payload) := exit.trans (congrArg terminal observed)
      have found : out.pc = terminal (some []) := known
      rw [ite_eq_left found]
      simp only [List.length_map,Option.getD_some,emit_bits]
      rfl
  have grows : Extends arena.memory.heap out.heap := preparation.trans extended
  have fits := ReusableAddressedHeap.run executed fit
  have stored : next.Represents store :=
    ⟨⟨fits.1,fits.2.2.1,old.root_width.trans grows.length_le,fits.2.2.2.1,Nat.zero_le _⟩,
      limit.trans grows.length_le,limitWidth,trie,grows.word extent,occupied⟩
  have monotone : completeBound 136 size size t ≤ completeBound 136 size size fuel := by
    unfold completeBound runBound stepBound
    gcongr
  rw [result]
  refine ⟨next,rfl,stored,grows,rfl,?_,?_⟩
  · have total : charge+(attempt program out).operations ≤ completeBound 136 size size fuel := paid.trans monotone
    change input.2 ≤ 64*size^3+12 at prepPaid
    change input.2+(charge+(attempt program out).operations+4*(answer.getD []).length+8*(t+1))+
      4*(answer.getD []).length+8 ≤
        64*size^3+12+completeBound 136 size size fuel+8*arena.payloadTotal+8*(fuel+1)+8
    omega
  · change input.1.heap.length+1 = capacity arena first offset at preparedSize
    unfold capacity at preparedSize
    change out.heap.length ≤ _
    omega

/-- Decode the frame emitted by the indexed lookup, keeping the extended
physical arena. Only a present and correctly encoded payload is a sample. -/
def readFrame (n : ℕ) (arena : Arena) (first offset source : Bits) : Read (Frame n × Arena) :=
  let stored := readWord arena first offset source
  match stored.1 with
  | some (some payload,next) =>
    let decoded := readPayload n payload
    (decoded.1.map fun frame => (frame,next),stored.2+decoded.2)
  | _ => (none,stored.2)

def frameReadBudget (n width heap payload fieldWidth : ℕ) : ℕ :=
  let size := heap+2*width+3
  let steps := lookupSteps width payload
  64*size^3+12+completeBound 136 size size steps+8*payload+8*(steps+1)+8+payloadBudget n fieldWidth

theorem frameReadBudget_mono {n width heap payload fieldWidth w h p : ℕ}
    (bits : width ≤ w) (cells : heap ≤ h) (words : payload ≤ p) :
    frameReadBudget n width heap payload fieldWidth ≤ frameReadBudget n w h p fieldWidth := by
  unfold frameReadBudget lookupSteps completeBound runBound stepBound
  dsimp only
  gcongr

theorem readFrame_spec_with_growth {n B : ℕ} {arena : Arena} {store : BinaryPayloadTrie.Store}
    (represented : arena.Represents store) (first offset source : Bits) (frame : Frame n)
    (stored : (BinaryPayloadTrie.read store (value first+value offset).bits).1 = some (writePayload frame).1)
    (fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    ∃ next, (readFrame n arena first offset source).1 = some (frame,next) ∧ next.Represents store ∧
      Extends arena.memory.heap next.memory.heap ∧ next.payloadTotal = arena.payloadTotal ∧
      (readFrame n arena first offset source).2 ≤
        frameReadBudget n (first.length+offset.length) arena.memory.heap.length arena.payloadTotal B ∧
      next.memory.heap.length ≤ arena.memory.heap.length+5*(first.length+offset.length)+6 := by
  obtain ⟨_,_,decoded,decodePaid⟩ := payload_spec frame fits
  obtain ⟨next,result,representedNext,ext,total,paid,growth⟩ := readWord_spec_with_growth represented first offset source
  rw [stored] at result
  have exactFrame : readFrame n arena first offset source = (some (frame,next),
      (readWord arena first offset source).2+(readPayload n (writePayload frame).1).2) := by
    simp only [readFrame,result,decoded,Option.map_some]
  rw [exactFrame]
  refine ⟨next,rfl,representedNext,ext,total,?_,growth⟩
  have expanded : capacity arena first offset = arena.memory.heap.length+2*(first.length+offset.length)+3 := by
    unfold capacity
    omega
  simpa only [frameReadBudget,lookupFuel,expanded] using Nat.add_le_add paid decodePaid

theorem read_bit {H B : ℕ} (input : BitState 136) (bounded : input.Bounded H B)
    (pc : input.pc = entry) (stack : input.stack = []) (dense : value input.next = input.heap.length)
    (xs ys : Bits) (store : BinaryPayloadTrie.Store)
    (left : BoolList (eraseHeap input.heap) (eraseState input).registers.a xs)
    (right : BoolList (eraseHeap input.heap) (eraseState input).registers.b ys)
    (root : Trie (eraseHeap input.heap) (eraseState input).registers.c store.tree) :
    let answer := (BinaryPayloadTrie.read store (value xs+value ys).bits).1
    ∃ t charge out, t ≤ 200*(xs.length+ys.length+2)^2+2+
        7*(xs.length+ys.length+1)+3+PayloadTrieEmitProgram.emitSteps answer ∧
      Run program t charge input ((answer.getD []).map Event.emit) out ∧
      Extends input.heap out.heap ∧ value out.next = out.heap.length ∧ out.source = input.source ∧
      out.pc = terminal answer ∧ Trie (eraseHeap out.heap) (eraseState input).registers.c store.tree ∧
      (attempt program out).result = none ∧
      charge+(attempt program out).operations ≤ completeBound 136 H B t := by
  obtain ⟨t,charge,out,time,run,extension,dense,tape,terminal,retained,halt,paid,_⟩ :=
    read_bit_with_growth input bounded pc stack dense xs ys store left right root
  exact ⟨t,charge,out,time,run,extension,dense,tape,terminal,retained,halt,paid⟩

theorem readWord_spec {arena : Arena} {store : BinaryPayloadTrie.Store}
    (represented : arena.Represents store) (first offset source : Bits) :
    let answer := (BinaryPayloadTrie.read store (value first+value offset).bits).1
    let size := capacity arena first offset
    let fuel := lookupFuel first offset arena.payloadTotal
    ∃ next, (readWord arena first offset source).1 = some (answer,next) ∧ next.Represents store ∧
      Extends arena.memory.heap next.memory.heap ∧ next.payloadTotal = arena.payloadTotal ∧
      (readWord arena first offset source).2 ≤
        64*size^3+12+completeBound 136 size size fuel+8*arena.payloadTotal+8*(fuel+1)+8 := by
  obtain ⟨next,result,tracks,extension,payload,paid,_⟩ :=
    readWord_spec_with_growth represented first offset source
  exact ⟨next,result,tracks,extension,payload,paid⟩

theorem readFrame_spec {n B : ℕ} {arena : Arena} {store : BinaryPayloadTrie.Store}
    (represented : arena.Represents store) (first offset source : Bits) (frame : Frame n)
    (stored : (BinaryPayloadTrie.read store (value first+value offset).bits).1 = some (writePayload frame).1)
    (fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    let size := capacity arena first offset
    let fuel := lookupFuel first offset arena.payloadTotal
    ∃ next, (readFrame n arena first offset source).1 = some (frame,next) ∧ next.Represents store ∧
      Extends arena.memory.heap next.memory.heap ∧ next.payloadTotal = arena.payloadTotal ∧
      (readFrame n arena first offset source).2 ≤
        64*size^3+12+completeBound 136 size size fuel+8*arena.payloadTotal+8*(fuel+1)+8+payloadBudget n B := by
  obtain ⟨next,result,tracks,extension,payload,paid,_⟩ :=
    readFrame_spec_with_growth represented first offset source frame stored fits
  refine ⟨next,result,tracks,extension,payload,?_⟩
  have width : capacity arena first offset = arena.memory.heap.length+2*(first.length+offset.length)+3 := by
    unfold capacity
    omega
  simpa only [frameReadBudget,lookupFuel,width] using paid

end DirectedFlowCutGap.AddressedSampleLookupProgram
