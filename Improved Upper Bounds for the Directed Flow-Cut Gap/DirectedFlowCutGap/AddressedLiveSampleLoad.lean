import DirectedFlowCutGap.AddressedLiveSampleStore
import DirectedFlowCutGap.PayloadTrieEmitProgram

/-! Read the saved sample at a reached key in the live heap. Only the key
is prepared again. The interpreter emits the actual payload, and the decoder
returns its frame together with the updated arena. -/
namespace DirectedFlowCutGap.AddressedLiveSampleLoad

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open AddressedLiveSampleStore (Arena)
open PackedWordPairTable (Prepared StateBound Extends word word_spec)
open PhysicalCoverAccess (Read)
open AddressedSampleFrameCodec (Frame writePayload readPayload payloadWidth payloadBudget payload_spec)

private def readInput (arena : Arena) (address tape : Bits) : BitState 12 × ℕ :=
  let trimmed := trim address
  let key := word trimmed.1 arena.memory
  (⟨key.heap,key.next,⟨key.root,arena.memory.root,[],[]⟩,[],0,tape⟩,key.operations+trimmed.2+12)

private def start (input : BitState 12) : BitState 19 :=
  ⟨input.heap,input.next,input.registers,[],0,input.source⟩

private def execute : ℕ → BitState 19 → Option (BitState 19 × List Event × ℕ)
  | 0,_ => none
  | fuel+1,state =>
    let step := attempt PayloadTrieEmitProgram.program state
    match step.result with
    | none => some (state,[],step.operations+2)
    | some next => (execute fuel next.state).map fun (out,events,work) =>
      (out,next.events++events,step.operations+work+2)

private theorem execute_eq {t charge : ℕ} {input output : BitState 19} {events : List Event}
    (ran : Run PayloadTrieEmitProgram.program t charge input events output)
    (halt : (attempt PayloadTrieEmitProgram.program output).result = none) {fuel : ℕ} (enough : t < fuel) :
    execute fuel input = some (output,events,charge+(attempt PayloadTrieEmitProgram.program output).operations+2*(t+1)) := by
  induction ran generalizing fuel with
  | done _ =>
    cases fuel with
    | zero => omega
    | succ _ => simp [execute,halt]
  | @step s u r t q es taken tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have next := (attempt_result PayloadTrieEmitProgram.program s).trans taken
      rw [execute,next]
      dsimp only
      rw [ih halt (by omega),success_cost next]
      simp only [Option.map_some]
      let haltWork := (attempt PayloadTrieEmitProgram.program u).operations
      have work : r.cost+(q+haltWork+2*(t+1))+2 = r.cost+q+haltWork+2*(t+1+1) := by omega
      change some (u,r.events++es,r.cost+(q+haltWork+2*(t+1))+2) =
        some (u,r.events++es,r.cost+q+haltWork+2*(t+1+1))
      rw [work]

private def outputBit : Event → Option Bool
  | .emit bit => some bit
  | .request _ => none

private theorem decode_events (bits : Bits) : (bits.map Event.emit).filterMap outputBit = bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [outputBit,ih]

private def readFuel (address : Bits) (width : ℕ) : ℕ := 7*address.length+4*width+7

def loadWord (arena : Arena) (address tape : Bits) : Read (Bits × Arena) :=
  let prep := readInput arena address tape
  match execute (readFuel address arena.payloadTotal) (start prep.1) with
  | none => (none,prep.2+4)
  | some (output,events,spent) =>
    if output.pc = PayloadTrieEmitProgram.terminal (some []) then
      let next : Arena := {arena with memory := ⟨output.heap,output.next,arena.memory.root,0⟩}
      (some (events.filterMap outputBit,next),prep.2+spent+4*events.length+8)
    else (none,prep.2+spent+4)

theorem loadWord_spec {D P : ℕ} {arena : Arena} {logical : BinaryPayloadTrie.Store}
    (represented : arena.Represents logical) (address payload tape : Bits)
    (index : address.length ≤ D) (stored : (BinaryPayloadTrie.read logical address).1 = some payload)
    (payloadLength : payload.length ≤ P) :
    let h := arena.memory.heap.length+2*D+1
    let steps := 7*D+4*P+6
    ∃ next : Arena,
      (loadWord arena address tape).1 = some (payload,next) ∧ next.Represents logical ∧
      Extends arena.memory.heap next.memory.heap ∧ next.memory.heap.length ≤ h ∧
      next.payloadTotal = arena.payloadTotal ∧
      (loadWord arena address tape).2 ≤ 64*h^3+8*D+13+completeBound 19 (h+1) h steps+2*(steps+1)+4*P+8 := by
  obtain ⟨base,limit,limitWidth,trie,extent,occupied⟩ := represented
  let key := word (trim address).1 arena.memory
  let prep := readInput arena address tape
  let h := arena.memory.heap.length+2*D+1
  let cap := 7*D+4*P+6
  have keySpec := word_spec (trim address).1 base
  have trimmed := (trim_spec address).2.2.1.trans index
  have keySize : key.heap.length ≤ h := by
    rw [keySpec.length]
    dsimp only [h]
    omega
  have initial : (start prep.1).Bounded (h+1) h := by
    have regs : (⟨key.root,arena.memory.root,[],[]⟩ : Registers Bits).All
        (fun address => address.length ≤ key.heap.length) :=
      ⟨keySpec.bound.root_width,base.root_width.trans keySpec.extension.length_le,by simp,by simp⟩
    apply State.Bounded.mono (H := key.heap.length+1) (B := key.heap.length) _ (Nat.add_le_add_right keySize 1) keySize
    exact ⟨le_rfl,keySpec.bound.next_width,keySpec.bound.heap_bound,regs,by simp [start,prep]⟩
  have oldRoot : PayloadTrieReadProgram.Trie (eraseHeap key.heap) (value arena.memory.root) logical.tree := by
    obtain ⟨added,prefixEq⟩ := keySpec.extension
    change key.heap = arena.memory.heap++added at prefixEq
    rw [prefixEq,PackedBooleanConstructor.eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend trie (eraseHeap added)
  obtain ⟨t,terminal,steps,high,_,_,_,pc⟩ := PayloadTrieEmitProgram.read_high (eraseState prep.1) rfl
    keySpec.representation oldRoot
  rw [BinaryPayloadTrie.read_key] at stored
  rw [stored] at steps high pc
  change NaturalRun PayloadTrieEmitProgram.program t (eraseState (start prep.1)) (payload.map Event.emit) terminal at high
  have stopped : tickNatural PayloadTrieEmitProgram.program terminal = none := by
    rw [tickNatural,pc]
    rfl
  obtain ⟨charge,out,ran,seen,halt,paid,_⟩ := terminating_simulation initial high stopped
  obtain ⟨sameHeap,sameNext,_,_⟩ := PayloadTrieEmitProgram.run_preserves ran
  simp only [PayloadTrieReadProgram.stepBudget,PayloadTrieEmitProgram.emitSteps] at steps
  change t ≤ 7*(trim address).1.length+3+(4*payload.length+3) at steps
  have fuel : t < readFuel address arena.payloadTotal := by
    have normalized := (trim_spec address).2.2.1
    have fitsWidth : payload.length ≤ arena.payloadTotal := occupied _ _ stored
    unfold readFuel
    omega
  have time : t ≤ cap := by
    dsimp only [cap]
    omega
  have execution := execute_eq ran halt fuel
  have endPc : out.pc = PayloadTrieEmitProgram.terminal (some []) := (congrArg State.pc seen).trans pc
  let next : Arena := {arena with memory := ⟨key.heap,key.next,arena.memory.root,0⟩}
  have hasNext : next.Represents logical :=
    ⟨⟨keySpec.bound.next_value,keySpec.bound.next_width,base.root_width.trans keySpec.extension.length_le,
      keySpec.bound.heap_bound,Nat.zero_le _⟩,limit.trans keySpec.extension.length_le,limitWidth,
      oldRoot,keySpec.extension.word extent,occupied⟩
  let used := charge+(attempt PayloadTrieEmitProgram.program out).operations+2*(t+1)
  change execute (readFuel address arena.payloadTotal) (start (readInput arena address tape).1) =
    some (out,payload.map Event.emit,used) at execution
  have loaded : loadWord arena address tape = (some (payload,next),prep.2+used+4*payload.length+8) := by
    simp only [loadWord]
    rw [execution]
    dsimp only
    rw [ite_eq_left endPc,decode_events]
    change out.heap = key.heap at sameHeap
    change out.next = key.next at sameNext
    rw [sameHeap,sameNext,List.length_map]
  have prepBound : prep.2 ≤ 64*h^3+8*D+13 := by
    change key.operations+(trim address).2+12 ≤ _
    have preparePaid := keySpec.bound.charge.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left keySize 3))
    have addressPaid := (trim_spec address).2.2.2
    change key.operations ≤ 64*h^3 at preparePaid
    change (trim address).2 = 8*address.length+1 at addressPaid
    omega
  have capPaid : completeBound 19 (h+1) h t ≤ completeBound 19 (h+1) h cap := by
    unfold completeBound runBound stepBound
    gcongr
  have usedBound := paid.trans capPaid
  refine ⟨next,by rw [loaded],hasNext,keySpec.extension,keySize,rfl,?_⟩
  rw [loaded]
  change prep.2+used+4*payload.length+8 ≤ 64*h^3+8*D+13+completeBound 19 (h+1) h cap+2*(cap+1)+4*P+8
  unfold used
  omega

def load (n : ℕ) (arena : Arena) (address tape : Bits) : Read (Frame n × Arena) :=
  let stored := loadWord arena address tape
  match stored.1 with
  | none => (none,stored.2)
  | some (payload,next) =>
    let decoded := readPayload n payload
    (decoded.1.map fun frame => (frame,next),stored.2+decoded.2)

theorem load_spec {n B D : ℕ} {arena : Arena} {logical : BinaryPayloadTrie.Store}
    (represented : arena.Represents logical) (address : Bits) (frame : Frame n) (tape : Bits)
    (index : address.length ≤ D)
    (stored : (BinaryPayloadTrie.read logical address).1 = some (writePayload frame).1)
    (fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    let h := arena.memory.heap.length+2*D+1
    let steps := 7*D+4*payloadWidth n B+6
    ∃ next : Arena,
      (load n arena address tape).1 = some (frame,next) ∧ next.Represents logical ∧
      Extends arena.memory.heap next.memory.heap ∧ next.memory.heap.length ≤ h ∧
      next.payloadTotal = arena.payloadTotal ∧
      (load n arena address tape).2 ≤ 64*h^3+8*D+13+completeBound 19 (h+1) h steps+
        2*(steps+1)+4*payloadWidth n B+8+payloadBudget n B := by
  obtain ⟨width,_,decoded,decodePaid⟩ := payload_spec frame fits
  obtain ⟨next,result,track,extension,cells,total,paid⟩ :=
    loadWord_spec represented address (writePayload frame).1 tape index stored width
  have loaded : load n arena address tape = (some (frame,next),
      (loadWord arena address tape).2+(readPayload n (writePayload frame).1).2) := by
    simp only [load,result,decoded,Option.map_some]
  refine ⟨next,by rw [loaded],track,extension,cells,total,?_⟩
  rw [loaded]
  exact Nat.add_le_add paid decodePaid

end DirectedFlowCutGap.AddressedLiveSampleLoad
