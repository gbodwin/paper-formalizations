import DirectedFlowCutGap.ReusableAddressedHeap
import DirectedFlowCutGap.PayloadTrieEmitProgram
import DirectedFlowCutGap.PayloadTrieWriteProgram

/-! Read an existing trie on a previously executed heap. Only the binary
query key is appended. The old trie is neither decoded nor reconstructed. -/
namespace DirectedFlowCutGap.AddressedPayloadObservation

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store)
open PayloadTrieReadProgram (Trie)
open ReusableAddressedHeap (Fits seed)
open PackedBooleanConstructor (heapBound_mono eraseHeap_append)

def heapLimit {C : ℕ} (prior : BitState C) (address : Bits) : ℕ := prior.heap.length+2*address.length+2

def prepare {C : ℕ} (prior : BitState C) (root : Reg) (address : Bits) : BitState 19 × ℕ :=
  let key := trim address
  let stored := PackedWordPairTable.word key.1 (seed prior root)
  (⟨stored.heap,stored.next,⟨stored.root,prior.registers.get root,[],[]⟩,[],0,prior.source⟩,
    stored.operations+key.2+12)

theorem prepare_spec {C : ℕ} (prior : BitState C) (root : Reg) (address : Bits) (s : Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree) :
    let n := heapLimit prior address
    let query := prepare prior root address
    query.1.Bounded n n ∧ query.1.source = prior.source ∧ PackedWordPairTable.Extends prior.heap query.1.heap ∧
    query.1.heap.length ≤ prior.heap.length+2*address.length+1 ∧
    BoolList (eraseState query.1).heap (eraseState query.1).registers.a (trim address).1 ∧
    Trie (eraseState query.1).heap (eraseState query.1).registers.b s.tree ∧
    query.2 ≤ 64*n^3+8*address.length+13 := by
  let packed := PackedWordPairTable.word (trim address).1 (seed prior root)
  let n := heapLimit prior address
  have valid := PackedWordPairTable.word_spec (trim address).1 (ReusableAddressedHeap.seed_spec fits root)
  have grows : packed.heap.length = prior.heap.length+1+2*(trim address).1.length := valid.length
  have trimmed := (trim_spec address).2.2.1
  have width : packed.heap.length ≤ prior.heap.length+2*address.length+1 := by omega
  have finalSize : packed.heap.length+1 ≤ n := by unfold n heapLimit; omega
  have length : packed.heap.length ≤ n := by omega
  have extension : PackedWordPairTable.Extends prior.heap packed.heap := valid.extension
  have held : Trie (eraseHeap packed.heap) (value (prior.registers.get root)) s.tree := by
    obtain ⟨tail,what⟩ := extension
    rw [what,eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend
      (by simpa only [eraseState,State.map,Registers.map_get,eraseHeap,eraseCell] using trie) _
  refine ⟨?_,rfl,extension,width,valid.representation,held,?_⟩
  · refine ⟨?_,valid.bound.next_width.trans length,heapBound_mono valid.bound.heap_bound length,
      ⟨valid.bound.root_width.trans length,?_,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    · change packed.heap.length+0+1 ≤ n
      omega
    · exact ((Registers.get_all fits.2.2.2.2.1 root).trans extension.length_le).trans length
    · intro frame found
      cases found
  · have paid : packed.operations ≤ 64*n^3 := valid.bound.charge.trans
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left length 3))
    have trimFee := (trim_spec address).2.2.2
    change packed.operations+(trim address).2+12 ≤ 64*n^3+8*address.length+13
    omega

/-- Reach a paid read terminal in the actual 19-slot program from a reused
heap, including for absent keys and exactly padded or empty stored words. -/
theorem read {C : ℕ} (prior : BitState C) (root : Reg) (address : Bits) (s : Store)
    (fits : Fits prior) (trie : Trie (eraseState prior).heap ((eraseState prior).registers.get root) s.tree) :
    let n := heapLimit prior address
    let query := prepare prior root address
    let answer := (BinaryPayloadTrie.read s address).1
    ∃ t charge out extra, t ≤ 7*address.length+3+PayloadTrieEmitProgram.emitSteps answer ∧
      Run PayloadTrieEmitProgram.program t charge query.1 ((answer.getD []).map Event.emit) out ∧
      out.heap = prior.heap++extra ∧ extra.length ≤ 2*address.length+1 ∧
      out.next = query.1.next ∧ out.source = prior.source ∧
      Trie (eraseState out).heap ((eraseState prior).registers.get root) s.tree ∧
      out.pc = PayloadTrieEmitProgram.terminal answer ∧
      (attempt PayloadTrieEmitProgram.program out).result = none ∧
      query.2+charge+(attempt PayloadTrieEmitProgram.program out).operations ≤
        64*n^3+8*address.length+13+completeBound 19 n n t := by
  let query := prepare prior root address
  let answer := (BinaryPayloadTrie.read s address).1
  let before := eraseState query.1
  let input : NaturalState 12 := ⟨before.heap,before.next,before.registers,[],0,before.source⟩
  obtain ⟨bounded,tape,⟨extra,growth⟩,size,key,stored,prep⟩ := prepare_spec prior root address s fits trie
  obtain ⟨t,early,steps,high,_,_,_,exit⟩ := PayloadTrieEmitProgram.read_high input rfl key stored
  have replaced : s.tree.lookup (trim address).1 = answer := (BinaryPayloadTrie.read_key _ _).symm
  rw [replaced] at high exit steps
  have checked : NaturalRun PayloadTrieEmitProgram.program t before ((answer.getD []).map Event.emit) early := high
  obtain ⟨charge,out,ran,same,_,_,_⟩ := polynomial_simulation bounded checked
  have final : out.pc = PayloadTrieEmitProgram.terminal answer := (congrArg State.pc same).trans exit
  have halt : PayloadTrieEmitProgram.program (PayloadTrieEmitProgram.terminal answer) = .halt := by
    cases answer <;> rfl
  have stopped : (attempt PayloadTrieEmitProgram.program out).result = none := by
    rw [attempt_result,tick,final,halt]
  have tFee := (terminal_accounting ran bounded stopped).2
  have ⟨heap,next,_,source⟩ := PayloadTrieEmitProgram.run_preserves ran
  have sizeExtra : extra.length ≤ 2*address.length+1 := by rw [growth,List.length_append] at size; omega
  have trieOut : Trie (eraseState out).heap ((eraseState prior).registers.get root) s.tree := by
    change Trie (eraseHeap out.heap) _ _
    rw [heap]
    change Trie (eraseHeap query.1.heap) (value (prior.registers.get root)) s.tree at stored
    have projected : (eraseState prior).registers.get root = value (prior.registers.get root) :=
      Registers.map_get value prior.registers root
    rw [projected]
    exact stored
  refine ⟨t,charge,out,extra,?_,ran,heap.trans growth,sizeExtra,next,source.trans tape,trieOut,final,stopped,?_⟩
  · have len := (trim_spec address).2.2.1
    unfold PayloadTrieReadProgram.stepBudget at steps
    change t ≤ 7*address.length+3+PayloadTrieEmitProgram.emitSteps answer
    omega
  · omega

end DirectedFlowCutGap.AddressedPayloadObservation
