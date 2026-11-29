import DirectedFlowCutGap.PayloadTrieArrayBatch
import DirectedFlowCutGap.PreparedPayloadTrieCommands

/-! Build one linked script and initial heap for a batch. The generator uses
only the literal source addresses, numerical lengths and appended words. -/
namespace DirectedFlowCutGap.PreparedPayloadTrieArrayBatch

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadTrie (Store ofStorePaid migrationSize slotsSize)
open PayloadTrieReadProgram (Trie)
open PayloadTrieCommandProgram (Schedule)
open PayloadTrieArrayBatch (Request Ready Stored totalSpan)
open PayloadTrieCommands (Command)
open PackedBooleanConstructor (eraseHeap_append heapBound_mono)
open PackedWordPairTable (word)
open PreparedLegacyReserveBlock (encodeCount encodeCount_spec)

structure Part where
  source : Bits
  size : ℕ
  payload : Bits

def Part.ofRequest (r : Request) : Part := ⟨r.source,r.words.size,r.payload⟩

structure Script where
  commands : List Command
  count : Bits
  work : ℕ

def generate (base : Bits) : List Part → Script
  | [] => ⟨[],[],1⟩
  | first::rest =>
    let instructions := PayloadTrieArrayPush.commandsPaid first.source base first.size first.payload
    let length := encodeCount (first.size+3)
    let next := addCanonical base length.1
    let later := generate next.1 rest
    let combined := addCanonical length.1 later.count
    ⟨instructions.1++later.commands,combined.1,
      instructions.2+length.2+next.2+later.work+combined.2+4*(first.size+3)+16⟩

theorem generate_exact (base : Bits) (requests : List Request) :
    let result := generate base (requests.map Part.ofRequest)
    result.commands = PayloadTrieArrayBatch.commands base requests ∧ value result.count = totalSpan requests := by
  induction requests generalizing base with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rest ih =>
    let extent := (encodeCount (r.words.size+3)).1
    let next := (addCanonical base extent).1
    let other := generate next (rest.map Part.ofRequest)
    have ⟨commands,count⟩ := ih next
    change PayloadTrieArrayPush.commands r.source base r.words.size r.payload++other.commands =
      PayloadTrieArrayPush.commands r.source base r.words.size r.payload++PayloadTrieArrayBatch.commands next rest ∧
      value (addCanonical extent other.count).1 = r.words.size+3+totalSpan rest
    refine ⟨congrArg _ commands,?_⟩
    rw [(canonical_values extent other.count).1,count,(encodeCount_spec (r.words.size+3)).1]

def total (parts : List Part) : ℕ := (parts.map fun part => part.size+3).sum

def width (base : Bits) (parts : List Part) : ℕ :=
  base.length+(parts.map fun part => part.source.length+part.payload.length).sum+3*total parts+8

private theorem add_width (a b : Bits) : (addCanonical a b).1.length ≤ a.length+b.length+1 := by
  have added := (add_spec false a b).2.1
  have reduced := (trim_spec (add false a b).1).2.2.1
  have bits : max a.length b.length ≤ a.length+b.length := max_le (by omega) (by omega)
  exact reduced.trans (added.trans (by omega))

private theorem generation_limits (base : Bits) (parts : List Part) (W : ℕ)
    (space : base.length+3*total parts+8 ≤ W)
    (inputs : ∀ part ∈ parts, max part.source.length part.payload.length+3*total parts+8 ≤ W) :
    let script := generate base parts
    script.count.length ≤ 2*total parts ∧ script.commands.length = total parts ∧
    script.work ≤ parts.length*(1024*(W+2)^2)+1 ∧
    ∀ row ∈ script.commands, match row with
      | .copy source address => source.length ≤ W ∧ address.length ≤ W
      | .write address payload => address.length ≤ W ∧ payload.length ≤ W := by
  induction parts generalizing base with
  | nil => simp [generate,total]
  | cons first rest ih =>
    let q := encodeCount (first.size+3)
    let next := addCanonical base q.1
    let script := generate next.1 rest
    let rows := PayloadTrieArrayPush.commandsPaid first.source base first.size first.payload
    let m := PayloadTrieArrayPush.widthBound first.source base first.size first.payload
    have split : total (first::rest) = first.size+3+total rest := rfl
    have headFits := inputs first (List.mem_cons_self ..)
    have ⟨_,qWidth,qPaid⟩ := encodeCount_spec (first.size+3)
    change q.1.length ≤ first.size+3 at qWidth
    change q.2 ≤ 32*(first.size+4)^2 at qPaid
    have baseFits : next.1.length ≤ base.length+q.1.length+1 := add_width _ _
    have mBound : m ≤ W := by
      unfold m PayloadTrieArrayPush.widthBound
      have both := max_le (show first.source.length+3*first.size+8 ≤ W by omega)
        (show base.length+3*first.size+8 ≤ W by omega)
      omega
    have tailFits (part : Part) (present : part ∈ rest) :
        max part.source.length part.payload.length+3*total rest+8 ≤ W := by
      have full := inputs part (List.mem_cons_of_mem _ present)
      omega
    have ⟨widthTail,lengthTail,paidTail,fitTail⟩ := ih next.1 (by omega) tailFits
    change script.count.length ≤ 2*total rest at widthTail
    change script.commands.length = total rest at lengthTail
    change script.work ≤ rest.length*(1024*(W+2)^2)+1 at paidTail
    have ⟨lengthHead,paidHead,fitHead⟩ :=
      PayloadTrieArrayPush.generation_bounds first.source base first.size first.payload
    change rows.1.length = first.size+3 at lengthHead
    change rows.2 ≤ PayloadTrieArrayPush.generationBudget m first.size at paidHead
    have addLimit := add_width q.1 script.count
    have setExtent : next.2 ≤ 32*(W+2) :=
      (canonical_charges (show base.length ≤ W by omega) (show q.1.length ≤ W by omega)).1
    have tally : (addCanonical q.1 script.count).2 ≤ 32*(W+2) :=
      (canonical_charges (show q.1.length ≤ W by omega) (show script.count.length ≤ W by omega)).1
    refine ⟨?_,?_,?_,?_⟩
    · change (addCanonical q.1 script.count).1.length ≤ 2*total (first::rest)
      omega
    · change (rows.1++script.commands).length = total (first::rest)
      rw [List.length_append,lengthHead,lengthTail,split]
    · have quadPower : (first.size+4)^2 ≤ (W+2)^2 := Nat.pow_le_pow_left (by omega) 2
      have smallPower : (first.size+3)^2 ≤ (W+2)^2 := Nat.pow_le_pow_left (by omega) 2
      have product : 80*(first.size+2)*(m+2) ≤ 80*(W+2)^2 := by
        simpa only [pow_two,Nat.mul_assoc] using
          Nat.mul_le_mul (show 80*(first.size+2) ≤ 80*(W+2) by omega) (show m+2 ≤ W+2 by omega)
      have linear : W+2 ≤ (W+2)^2 := by
        rw [pow_two]
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (W+2) (show 1 ≤ W+2 by omega)
      have positive : 4 ≤ (W+2)^2 := Nat.pow_le_pow_left (show 2 ≤ W+2 by omega) 2
      change rows.2+q.2+next.2+script.work+(addCanonical q.1 script.count).2+4*(first.size+3)+16 ≤
        (first::rest).length*(1024*(W+2)^2)+1
      unfold PayloadTrieArrayPush.generationBudget at paidHead
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro row member
      change row ∈ rows.1++script.commands at member
      rcases List.mem_append.mp member with h | h
      · have fit := fitHead row h
        cases row with
        | copy a b => exact ⟨fit.1.trans mBound,fit.2.trans mBound⟩
        | write a b => exact ⟨fit.1.trans mBound,fit.2.trans mBound⟩
      · exact fitTail row h

private theorem item_size (part : Part) (parts : List Part) (mem : part ∈ parts) :
    part.source.length+part.payload.length ≤ (parts.map fun part => part.source.length+part.payload.length).sum := by
  induction parts with
  | nil => simp at mem
  | cons first rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_add_right ..
    · exact (ih later).trans (Nat.le_add_left ..)

theorem generate_bounds (base : Bits) (parts : List Part) :
    let W := width base parts
    let result := generate base parts
    result.count.length ≤ 2*total parts ∧ result.commands.length = total parts ∧
    result.work ≤ parts.length*(1024*(W+2)^2)+1 ∧
    ∀ row ∈ result.commands, match row with
      | .copy source address => source.length ≤ W ∧ address.length ≤ W
      | .write address payload => address.length ≤ W ∧ payload.length ≤ W := by
  apply generation_limits base parts (width base parts)
  · unfold width
    omega
  · intro part mem
    have present := item_size part parts mem
    have maximum : max part.source.length part.payload.length ≤ part.source.length+part.payload.length :=
      max_le (by omega) (by omega)
    unfold width
    omega

def heapBudget (s : Store) (script : Script) : ℕ :=
  7*PreparedPayloadTrieCommands.scriptSize script.commands+PreparedPayloadTrie.cells s.tree+
    2*s.next.length+2*script.count.length+4

def pack (s : Store) (script : Script) (tape : Bits) : BitState 244 × ℕ :=
  let encoded := PreparedPayloadTrieCommands.into script.commands PackedWordPairTable.empty
  let trie := PreparedPayloadTrie.trieInto s.tree encoded.1
  let base := word s.next trie
  let count := word script.count base
  (⟨count.heap,count.next,⟨base.root,count.root,encoded.1.root,trie.root⟩,[],0,tape⟩,
    encoded.2+count.operations+24)

theorem pack_spec (s : Store) (script : Script) (tape : Bits) :
    let p := pack s script tape
    let h := heapBudget s script
    p.1.Bounded h h ∧ (eraseState p.1).next = (eraseState p.1).heap.length ∧ p.1.source = tape ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.a s.next ∧
    BoolList (eraseState p.1).heap (eraseState p.1).registers.b script.count ∧
    Schedule (eraseState p.1).heap (eraseState p.1).registers.c script.commands ∧
    Trie (eraseState p.1).heap (eraseState p.1).registers.d s.tree ∧
    p.2 ≤ 64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25 := by
  let first := PreparedPayloadTrieCommands.into script.commands PackedWordPairTable.empty
  let trie := PreparedPayloadTrie.trieInto s.tree first.1
  let base := word s.next trie
  let count := word script.count base
  let h := heapBudget s script
  obtain ⟨bound,_,size,rows,paid⟩ :=
    PreparedPayloadTrieCommands.into_spec script.commands PackedWordPairTable.empty_bound
  have tr := PreparedPayloadTrie.trie_spec s.tree bound
  have b := PackedWordPairTable.word_spec s.next tr.bound
  have c := PackedWordPairTable.word_spec script.count b.bound
  have ext := b.extension.trans c.extension
  have whole := tr.extension.trans ext
  have final : count.heap.length+1 ≤ h := by
    change first.1.heap.length ≤ 0+7*PreparedPayloadTrieCommands.scriptSize script.commands+1 at size
    have physical : count.heap.length = first.1.heap.length+PreparedPayloadTrie.cells s.tree+
        1+2*s.next.length+1+2*script.count.length := by
      calc
        _ = base.heap.length+1+2*script.count.length := c.length
        _ = (trie.heap.length+1+2*s.next.length)+1+2*script.count.length := by
          rw [show base.heap.length = trie.heap.length+1+2*s.next.length from b.length]
        _ = _ := by rw [show trie.heap.length = first.1.heap.length+PreparedPayloadTrie.cells s.tree from tr.length]
    unfold h heapBudget
    omega
  have fit : count.heap.length ≤ h := by omega
  have storedRows : Schedule (eraseHeap count.heap) (value first.1.root) script.commands := by
    obtain ⟨extra,shape⟩ := whole
    rw [shape,eraseHeap_append]
    exact rows.extend _
  have storedTrie : Trie (eraseHeap count.heap) (value trie.root) s.tree := by
    obtain ⟨extra,shape⟩ := ext
    rw [shape,eraseHeap_append]
    exact PayloadTrieWriteProgram.trie_extend tr.representation _
  refine ⟨?_,?_,rfl,c.extension.word b.representation,c.representation,storedRows,storedTrie,?_⟩
  · refine ⟨?_,c.bound.next_width.trans fit,heapBound_mono c.bound.heap_bound fit,?_,?_⟩
    · change count.heap.length+1+0 ≤ h
      exact final
    · exact ⟨b.bound.root_width.trans (c.extension.length_le.trans fit),c.bound.root_width.trans fit,
        bound.root_width.trans (whole.length_le.trans fit),tr.bound.root_width.trans (ext.length_le.trans fit)⟩
    · intro f member
      cases member
  · change value count.next = (eraseHeap count.heap).length
    simpa [eraseHeap] using c.bound.next_value
  · have op : count.operations ≤ 64*h^3 :=
      c.bound.charge.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left fit 3))
    change first.2 ≤ 18*PreparedPayloadTrieCommands.scriptSize script.commands+1 at paid
    change first.2+count.operations+24 ≤ 64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25
    omega

def prepare (legacy : BinaryPayloadStore.Store) (parts : List Part) (tape : Bits) : BitState 244 × ℕ :=
  let s := ofStorePaid legacy
  let commands := generate s.1.next parts
  let first := pack s.1 commands tape
  (first.1,s.2+commands.work+first.2+12)

def preparationBudget (legacy : BinaryPayloadStore.Store) (script : Script) : ℕ :=
  let s := (ofStorePaid legacy).1
  32*migrationSize legacy+script.work+64*(heapBudget s script)^3+
    18*PreparedPayloadTrieCommands.scriptSize script.commands+37

def heapBound (legacy : BinaryPayloadStore.Store) (parts : List Part) : ℕ :=
  7*(total parts*(2*width legacy.next parts+1))+5*slotsSize legacy.slots+
    2*legacy.next.length+4*total parts+5

def prepareBound (legacy : BinaryPayloadStore.Store) (parts : List Part) : ℕ :=
  let W := width legacy.next parts
  32*migrationSize legacy+parts.length*(1024*(W+2)^2)+64*(heapBound legacy parts)^3+
    18*(total parts*(2*W+1))+38

def instructionBound (base : Bits) (parts : List Part) : ℕ :=
  200*(base.length+2*total parts+2)^2+total parts*(56*width base parts+54)+7

def cellBound (base : Bits) (parts : List Part) : ℕ :=
  2*(base.length+2*total parts)+3+width base parts+total parts*(6*width base parts+7)

private theorem sum_bound {α : Type*} (xs : List α) (f : α → ℕ) (K : ℕ)
    (fits : ∀ x ∈ xs, f x ≤ K) : (xs.map f).sum ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons first rest ih =>
    have firstFits := fits first (List.mem_cons_self ..)
    have restFits := ih fun x h => fits x (List.mem_cons_of_mem _ h)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Polynomial envelopes in the list of requests and legacy store.
The numerical old lengths, binary addresses and new payloads all contribute. -/
theorem budgets (legacy : BinaryPayloadStore.Store) (parts : List Part) :
    let s := (ofStorePaid legacy).1
    let script := generate s.next parts
    heapBudget s script ≤ heapBound legacy parts ∧
    preparationBudget legacy script ≤ prepareBound legacy parts ∧
    PayloadTrieReserveCommandProgram.stepBudget s script.commands script.count ≤
      instructionBound legacy.next parts ∧
    PayloadTrieReserveCommandProgram.cellBudget s script.commands script.count ≤
      cellBound legacy.next parts := by
  let s := (ofStorePaid legacy).1
  let script := generate s.next parts
  let count := total parts
  let W := width legacy.next parts
  have migrated := (BinaryPayloadTrie.ofStorePaid_spec legacy).1
  have same : s.next = legacy.next := congrArg Store.next migrated
  have tree : s.tree = (BinaryPayloadTrie.ofStore legacy).tree := congrArg Store.tree migrated
  have widthEq : width s.next parts = W := congrArg (fun b => width b parts) same
  have ⟨countWidth,length,fees,fits⟩ := generate_bounds s.next parts
  change (generate s.next parts).work ≤ parts.length*(1024*(width s.next parts+2)^2)+1 at fees
  change ∀ row ∈ script.commands, (match row with
    | .copy a b => a.length ≤ width s.next parts ∧ b.length ≤ width s.next parts
    | .write a b => a.length ≤ width s.next parts ∧ b.length ≤ width s.next parts) at fits
  rw [widthEq] at fees fits
  have sizeOne (c : Command) (member : c ∈ script.commands) :
      PreparedPayloadTrieCommands.sizeOfCommand c ≤ 2*W+1 := by
    have window := fits c member
    cases c with
    | copy a b => change a.length+b.length+1 ≤ 2*W+1; omega
    | write a b => change b.length+a.length+1 ≤ 2*W+1; omega
  have scriptSize : PreparedPayloadTrieCommands.scriptSize script.commands ≤ count*(2*W+1) := by
    change (script.commands.map PreparedPayloadTrieCommands.sizeOfCommand).sum ≤ count*(2*W+1)
    have sum := sum_bound _ _ _ sizeOne
    change script.commands.length = count at length
    rwa [length] at sum
  have bound : heapBudget s script ≤ heapBound legacy parts := by
    unfold heapBudget heapBound
    have stored := PreparedPayloadTrie.cells_ofStore legacy
    rw [same,tree]
    change script.count.length ≤ 2*count at countWidth
    change 7*PreparedPayloadTrieCommands.scriptSize script.commands+PreparedPayloadTrie.cells (BinaryPayloadTrie.ofStore legacy).tree+
      2*legacy.next.length+2*script.count.length+4 ≤
        7*(count*(2*W+1))+5*slotsSize legacy.slots+2*legacy.next.length+4*count+5
    omega
  have packFee : preparationBudget legacy script ≤ prepareBound legacy parts := by
    have cubic := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left bound 3)
    change script.work ≤ parts.length*(1024*(W+2)^2)+1 at fees
    change 32*migrationSize legacy+script.work+64*(heapBudget s script)^3+
      18*PreparedPayloadTrieCommands.scriptSize script.commands+37 ≤
      32*migrationSize legacy+parts.length*(1024*(W+2)^2)+64*(heapBound legacy parts)^3+
        18*(count*(2*W+1))+38
    omega
  let extent := (BinaryPayloadTrie.allocate s script.count).1.1.next
  have extentWidth : extent.length ≤ W := by
    change (addCanonical s.next script.count).1.length ≤ W
    have grow := add_width s.next script.count
    have room : legacy.next.length+3*count+8 ≤ W := by unfold W width; omega
    change script.count.length ≤ 2*count at countWidth
    rw [same] at grow
    rw [same]
    omega
  have step (c : Command) (member : c ∈ script.commands) : c.steps extent+13 ≤ 56*W+54 := by
    have window := fits c member
    cases c <;> simp only [Command.steps,PayloadTrieCopyProgram.stepBudget,
      PayloadTrieCopyProgram.writeStepBudget] <;> omega
  have cells (c : Command) (member : c ∈ script.commands) :
      PayloadTrieCopyProgram.cellBudget c.destination extent+1 ≤ 6*W+7 := by
    have window := fits c member
    cases c <;> simp only [Command.destination,PayloadTrieCopyProgram.cellBudget] <;> omega
  have everyStep := sum_bound _ _ _ step
  have everyCell := sum_bound _ _ _ cells
  change script.commands.length = count at length
  rw [length] at everyStep everyCell
  have qtyWidth : s.next.length+script.count.length+2 ≤ legacy.next.length+2*count+2 := by
    rw [same]
    change script.count.length ≤ 2*count at countWidth
    omega
  have addTime := (CanonicalArithmeticProgram.instructions_bound false s.next script.count).trans
    (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left qtyWidth 2))
  have addCells : CanonicalArithmeticProgram.rawCells false s.next script.count ≤
      2*(legacy.next.length+2*count)+3 :=
    (BinaryAdditionProgram.cells_bound false s.next script.count).trans (by omega)
  refine ⟨bound,packFee,?_,?_⟩
  · change CanonicalArithmeticProgram.instructions false s.next script.count+6+
      ((script.commands.map fun c => c.steps extent+13).sum+1) ≤
        200*(legacy.next.length+2*count+2)^2+count*(56*W+54)+7
    omega
  · change CanonicalArithmeticProgram.rawCells false s.next script.count+extent.length+
      (script.commands.map fun c => PayloadTrieCopyProgram.cellBudget c.destination extent+1).sum ≤
        2*(legacy.next.length+2*count)+3+W+count*(6*W+7)
    omega

theorem push (legacy : BinaryPayloadStore.Store) (tape : Bits) (requests : List Request)
    (ready : Ready legacy (value legacy.next) requests) :
    let s := (ofStorePaid legacy).1
    let parts := requests.map Part.ofRequest
    let script := generate s.next parts
    let initial := (prepare legacy parts tape).1
    let h := heapBudget s script
    ∃ t pay out fresh updated reference,
      t ≤ PayloadTrieReserveCommandProgram.stepBudget s script.commands script.count ∧
      fresh.length ≤ PayloadTrieReserveCommandProgram.cellBudget s script.commands script.count ∧
      Run PayloadTrieReserveCommandProgram.program t pay initial [] out ∧ out.heap = initial.heap++fresh ∧
      out.source = tape ∧ (eraseState out).stack = [] ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧ updated.Represents reference ∧
      Trie (eraseState out).heap (eraseState initial).registers.d s.tree ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
      Stored reference (value legacy.next) requests ∧ value reference.next = value legacy.next+totalSpan requests ∧
      (∀ q, q < value legacy.next ∨ value legacy.next+totalSpan requests ≤ q →
        BinaryPayloadStore.observe q reference.slots = BinaryPayloadStore.observe q legacy.slots) ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      (prepare legacy parts tape).2+pay+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤
        preparationBudget legacy script+completeBound 244 h h t := by
  let migrated := ofStorePaid legacy
  let s := migrated.1
  let parts := requests.map Part.ofRequest
  let script := generate s.next parts
  let initial := (prepare legacy parts tape).1
  let h := heapBudget s script
  have same : s.Represents legacy := by
    unfold s migrated
    rw [(BinaryPayloadTrie.ofStorePaid_spec legacy).1]
    exact BinaryPayloadTrie.ofStore_represents legacy
  have ⟨commandList,count⟩ := generate_exact s.next requests
  have ⟨bounded,dense,tapeRead,base,quantity,rows,trie,packFee⟩ := pack_spec s script tape
  change script.commands = PayloadTrieArrayBatch.commands s.next requests at commandList
  rw [commandList] at rows
  obtain ⟨t,pay,out,fresh,updated,reference,steps,cells,ran,heap,tapeOut,stack,
    result,rep,oldTrie,extent,stored,extended,preserved,stop,paid⟩ :=
    PayloadTrieArrayBatch.batch_bit s legacy requests script.count initial same count ready bounded rfl dense
      base quantity rows trie
  refine ⟨t,pay,out,fresh,updated,reference,?_,?_,ran,heap,tapeOut.trans tapeRead,stack,result,rep,oldTrie,extent,
    stored,extended,preserved,stop,?_⟩
  · rwa [commandList]
  · rwa [commandList]
  · have migration := (BinaryPayloadTrie.ofStorePaid_spec legacy).2
    change migrated.2 ≤ 32*migrationSize legacy at migration
    change (pack s script tape).2 ≤ 64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+25 at packFee
    change pay+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤ completeBound 244 h h t at paid
    change migrated.2+script.work+(pack s script tape).2+12+pay+
      (attempt PayloadTrieReserveCommandProgram.program out).operations ≤
      32*migrationSize legacy+script.work+64*h^3+18*PreparedPayloadTrieCommands.scriptSize script.commands+37+
        completeBound 244 h h t
    omega

end DirectedFlowCutGap.PreparedPayloadTrieArrayBatch
