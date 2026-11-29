import DirectedFlowCutGap.PayloadTrieReserveCommandProgram

/-! Several persistent array pushes use one reserved range. All old data
segments end by its base. Each successive range is disjoint from the ones
already written and holds one complete pushed array. -/
namespace DirectedFlowCutGap.PayloadTrieArrayBatch

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryPayloadStore (Store observe)
open PayloadTrieReadProgram (Trie)
open PayloadTrieCommandProgram (Schedule)
open PayloadTrieCommands (Command referenceRun referenceStep)
open PreparedLegacyReserveBlock (encodeCount_spec)

structure Request where
  source : Bits
  words : Array Bits
  payload : Bits

def Request.span (r : Request) : ℕ := r.words.size+3

def totalSpan (requests : List Request) : ℕ := (requests.map Request.span).sum

def commands (base : Bits) : List Request → List Command
  | [] => []
  | r::rest =>
    let quantity := PayloadTrieArrayPush.amount r.words.size
    let next := (addCanonical base quantity).1
    PayloadTrieArrayPush.commands r.source base r.words.size r.payload++commands next rest

def Ready (s : Store) (base : ℕ) (requests : List Request) : Prop :=
  ∀ r ∈ requests, value r.source+r.words.size ≤ base ∧
    BinaryPayloadBlockMove.Segment (value r.source) s.slots r.words.toList

def Stored (s : Store) (base : ℕ) : List Request → Prop
  | [] => True
  | r::rest =>
    PayloadTrieArrayPush.Represents s base (r.words.push r.payload) ∧
    Stored s (base+r.span) rest

private theorem reference_append (xs ys : List Command) (s : Store) :
    referenceRun (xs++ys) s = (referenceRun xs s).bind (referenceRun ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.cons_append,referenceRun]
    cases read : referenceStep s c with
    | none => rfl
    | some after => exact ih after

private theorem reference_copy (s : Store) (a b : Bits) :
    referenceStep s (.copy a b) =
      (BinaryPayloadStore.read a s.slots).1.bind (fun payload => (BinaryPayloadStore.write s b payload).1) := by
  rw [referenceStep,BinaryPayloadBlockMove.run]
  dsimp only
  cases load : (BinaryPayloadStore.read a s.slots).1 with
  | none => rfl
  | some payload =>
    dsimp only [Option.bind]
    cases stored : (BinaryPayloadStore.write s b payload).1 <;> rfl

private theorem write_widen {s out : Store} {key payload : Bits}
    (success : (BinaryPayloadStore.write s key payload).1 = some out)
    (limit : Bits) (wider : value s.next ≤ value limit) :
    (BinaryPayloadStore.write {s with next := limit} key payload).1 = some {out with next := limit} ∧
    out.next = s.next := by
  rw [BinaryPayloadStore.write_value] at success
  by_cases inside : value key < value s.next
  · rw [ite_eq_left inside] at success
    obtain rfl := (Option.some.inj success).symm
    have fit : value key < value limit := inside.trans_le wider
    constructor
    · rw [BinaryPayloadStore.write_value]
      change (if value key < value limit then some (⟨limit,⟨key,payload⟩::s.slots⟩ : Store) else none) = _
      rw [ite_eq_left fit]
    · rfl
  · rw [ite_eq_right inside] at success
    cases success

private theorem step_widen {r : Command} {s out : Store} (success : referenceStep s r = some out)
    (limit : Bits) (wider : value s.next ≤ value limit) :
    referenceStep {s with next := limit} r = some {out with next := limit} ∧ out.next = s.next := by
  cases r with
  | write key payload => exact write_widen success limit wider
  | copy a b =>
    rw [reference_copy] at success ⊢
    change Option.bind (BinaryPayloadStore.read a s.slots).1
      (fun payload => (BinaryPayloadStore.write {s with next := limit} b payload).1) = _ ∧ _
    cases found : (BinaryPayloadStore.read a s.slots).1 with
    | none => simp [found] at success
    | some payload =>
      rw [found] at success
      change (BinaryPayloadStore.write s b payload).1 = some out at success
      exact write_widen success limit wider

theorem reference_widen (reqs : List Command) {s out : Store}
    (success : referenceRun reqs s = some out) (limit : Bits) (wider : value s.next ≤ value limit) :
    referenceRun reqs {s with next := limit} = some {out with next := limit} := by
  induction reqs generalizing s with
  | nil =>
    have same : s = out := Option.some.inj success
    subst out
    rfl
  | cons r rest ih =>
    rw [referenceRun] at success ⊢
    cases seen : referenceStep s r with
    | none => rw [seen] at success; cases success
    | some mid =>
      rw [seen] at success
      have ⟨running,extent⟩ := step_widen seen limit wider
      rw [running]
      exact ih success (by rwa [extent])

private theorem first_array {first final : Store} {q : ℕ} {r : Request}
    (before : PayloadTrieArrayPush.Represents first q (r.words.push r.payload))
    (preserve : ∀ index, index < q+r.span → observe index final.slots = observe index first.slots) :
    PayloadTrieArrayPush.Represents final q (r.words.push r.payload) := by
  unfold PayloadTrieArrayPush.Represents at before ⊢
  have size : r.span = r.words.size+3 := rfl
  refine ⟨(preserve q (by omega)).trans before.1,(preserve (q+1) (by omega)).trans before.2.1,?_⟩
  intro i bound
  have within : i < r.words.size+1 := by
    simpa only [Array.length_toList,Array.size_push] using bound
  exact (preserve (q+2+i) (by omega)).trans (before.2.2 i bound)

theorem reference_batch (requests : List Request) (base : Bits) (s : Store)
    (capacity : value base+totalSpan requests ≤ value s.next) (ready : Ready s (value base) requests) :
    ∃ out, referenceRun (commands base requests) s = some out ∧ out.next = s.next ∧
      Stored out (value base) requests ∧
      ∀ q, q < value base ∨ value base+totalSpan requests ≤ q → observe q out.slots = observe q s.slots := by
  induction requests generalizing base s with
  | nil =>
    exact ⟨s,rfl,rfl,trivial,fun _ _ => rfl⟩
  | cons r rest ih =>
    let narrowed : Store := ⟨base,s.slots⟩
    let quantity := PayloadTrieArrayPush.amount r.words.size
    let next := (addCanonical base quantity).1
    let allocated := (BinaryPayloadStore.allocate narrowed quantity).1
    have old : allocated.2 = base := (BinaryPayloadStore.allocate_value narrowed quantity).2.2
    have after : allocated.1.next = next := rfl
    have qWidth : value quantity = r.span := (encodeCount_spec _).1
    have nextValue : value next = value base+r.span := by
      rw [← after,(BinaryPayloadStore.allocate_value narrowed quantity).1]
      exact congrArg (value base+·) qWidth
    have across : totalSpan (r::rest) = r.span+totalSpan rest := rfl
    have enough : value allocated.1.next ≤ value s.next := by rw [after,nextValue]; omega
    obtain ⟨disjoint,firstReady⟩ := ready r (List.mem_cons_self ..)
    obtain ⟨first,executed,created,_,_,stable,_⟩ :=
      PayloadTrieArrayPush.push narrowed r.source r.words r.payload firstReady disjoint
    change referenceRun (PayloadTrieArrayPush.commands r.source allocated.2 r.words.size r.payload)
      allocated.1 = some first at executed
    rw [old] at executed
    let extended : Store := {first with next := s.next}
    have ran := reference_widen _ executed s.next enough
    have same : {allocated.1 with next := s.next} = s := by cases s; rfl
    rw [same] at ran
    have oldLookups (q : ℕ) (outside : q < value base ∨ value next ≤ q) :
        observe q extended.slots = observe q s.slots := by
      change observe q first.slots = observe q narrowed.slots
      apply stable
      change q < value base ∨ value base+r.words.size+3 ≤ q
      have span : r.span = r.words.size+3 := rfl
      omega
    have restReady : Ready extended (value next) rest := by
      intro request mem
      obtain ⟨before,has⟩ := ready request (List.mem_cons_of_mem _ mem)
      refine ⟨by omega,?_⟩
      intro i inside
      have bound : i < request.words.size := by
        simpa only [Array.length_toList] using inside
      rw [oldLookups _ (.inl (by omega))]
      exact has i inside
    obtain ⟨out,finished,extent,arrays,preserved⟩ :=
      ih next extended (by change value next+totalSpan rest ≤ value s.next; omega) restReady
    refine ⟨out,?_,extent,?_,?_⟩
    · change referenceRun (PayloadTrieArrayPush.commands r.source base r.words.size r.payload++
        commands next rest) s = _
      rw [reference_append,ran]
      exact finished
    · change PayloadTrieArrayPush.Represents out (value base) (r.words.push r.payload) ∧
        Stored out (value base+r.span) rest
      rw [← nextValue]
      constructor
      · rw [old] at created
        exact first_array created (fun q below => preserved q (.inl (by omega)))
      · exact arrays
    · intro q outside
      have beforeRest : q < value next ∨ value next+totalSpan rest ≤ q := by omega
      have beforeFirst : q < value base ∨ value next ≤ q := by omega
      exact (preserved q beforeRest).trans (oldLookups q beforeFirst)

theorem from_legacy (legacy : Store) (requests : List Request) (qty : Bits)
    (count : value qty = totalSpan requests) (ready : Ready legacy (value legacy.next) requests) :
    let reserved := (BinaryPayloadStore.allocate legacy qty).1.1
    ∃ out, referenceRun (commands legacy.next requests) reserved = some out ∧
      Stored out (value legacy.next) requests ∧ out.next = reserved.next ∧
      value out.next = value legacy.next+totalSpan requests ∧
      ∀ q, q < value legacy.next ∨ value legacy.next+totalSpan requests ≤ q →
        observe q out.slots = observe q legacy.slots := by
  let reserved := (BinaryPayloadStore.allocate legacy qty).1.1
  have ⟨extent,slots,_⟩ := BinaryPayloadStore.allocate_value legacy qty
  change value reserved.next = value legacy.next+value qty at extent
  change reserved.slots = legacy.slots at slots
  rw [count] at extent
  have data : Ready reserved (value legacy.next) requests := by
    intro r mem
    obtain ⟨before,stored⟩ := ready r mem
    refine ⟨before,?_⟩
    rw [slots]
    exact stored
  obtain ⟨out,ran,closed,stored,preserved⟩ := reference_batch requests legacy.next reserved extent.ge data
  refine ⟨out,ran,stored,closed,(congrArg value closed).trans extent,?_⟩
  intro q outside
  rw [preserved q outside,slots]

/-- All requested pushes execute on one initialized addressed heap, with
one reservation and a single linked command schedule. -/
theorem batch_bit_exact_extent {H B : ℕ} (s : BinaryPayloadTrie.Store) (legacy : Store) (requests : List Request)
    (count : Bits) (initial : BitState 244) (same : s.Represents legacy)
    (countValue : value count = totalSpan requests)
    (ready : Ready legacy (value legacy.next) requests)
    (bounded : initial.Bounded H B) (start : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (oldExtent : BoolList (eraseState initial).heap (eraseState initial).registers.a s.next)
    (quantity : BoolList (eraseState initial).heap (eraseState initial).registers.b count)
    (encoded : Schedule (eraseState initial).heap (eraseState initial).registers.c (commands s.next requests))
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.d s.tree) :
    let rows := commands s.next requests
    ∃ t charge out physical updated reference,
      t ≤ PayloadTrieReserveCommandProgram.stepBudget s rows count ∧
      physical.length ≤ PayloadTrieReserveCommandProgram.cellBudget s rows count ∧
      Run PayloadTrieReserveCommandProgram.program t charge initial [] out ∧ out.heap = initial.heap++physical ∧
      out.source = initial.source ∧ (eraseState out).stack = (eraseState initial).stack ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧ updated.Represents reference ∧
      Trie (eraseState out).heap (eraseState initial).registers.d s.tree ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
      Stored reference (value legacy.next) requests ∧ value reference.next = value legacy.next+totalSpan requests ∧
      (∀ q, q < value legacy.next ∨ value legacy.next+totalSpan requests ≤ q →
        observe q reference.slots = observe q legacy.slots) ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      charge+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤ completeBound 244 H B t ∧
      reference.next = (addCanonical legacy.next count).1 := by
  obtain ⟨reference,executed,stored,extent,size,retained⟩ := from_legacy legacy requests count countValue ready
  have equality : s.next = legacy.next := same.1
  obtain ⟨t,charge,out,fresh,steps,cells,ran,heap,_,stack,tape,status,_,extentWord,oldTrie,stop,paid⟩ :=
    PayloadTrieReserveCommandProgram.reserve_run_bit s (commands s.next requests) count initial bounded start
      dense oldExtent quantity encoded trie
  have result := PayloadTrieReserveCommandProgram.matches_reference same status
  rw [equality,executed] at result
  obtain ⟨updated,related,success⟩ := result
  have onHeap : BoolList (eraseState out).heap (eraseState out).registers.d reference.next := by
    have ⟨h,_,_⟩ := BinaryPayloadTrie.allocate_refines same count
    rwa [h.1,← extent] at extentWord
  exact ⟨t,charge,out,fresh,updated,reference,steps,cells,ran,heap,tape,stack,success,related,oldTrie,
    onHeap,stored,size,retained,stop,paid,extent⟩

theorem batch_bit {H B : ℕ} (s : BinaryPayloadTrie.Store) (legacy : Store) (requests : List Request)
    (count : Bits) (initial : BitState 244) (same : s.Represents legacy)
    (countValue : value count = totalSpan requests)
    (ready : Ready legacy (value legacy.next) requests)
    (bounded : initial.Bounded H B) (start : initial.pc = 0)
    (dense : (eraseState initial).next = (eraseState initial).heap.length)
    (oldExtent : BoolList (eraseState initial).heap (eraseState initial).registers.a s.next)
    (quantity : BoolList (eraseState initial).heap (eraseState initial).registers.b count)
    (encoded : Schedule (eraseState initial).heap (eraseState initial).registers.c (commands s.next requests))
    (trie : Trie (eraseState initial).heap (eraseState initial).registers.d s.tree) :
    let rows := commands s.next requests
    ∃ t charge out physical updated reference,
      t ≤ PayloadTrieReserveCommandProgram.stepBudget s rows count ∧
      physical.length ≤ PayloadTrieReserveCommandProgram.cellBudget s rows count ∧
      Run PayloadTrieReserveCommandProgram.program t charge initial [] out ∧ out.heap = initial.heap++physical ∧
      out.source = initial.source ∧ (eraseState out).stack = (eraseState initial).stack ∧
      PayloadTrieReserveCommandProgram.OutputSpec (eraseState out) (some updated) ∧ updated.Represents reference ∧
      Trie (eraseState out).heap (eraseState initial).registers.d s.tree ∧
      BoolList (eraseState out).heap (eraseState out).registers.d reference.next ∧
      Stored reference (value legacy.next) requests ∧ value reference.next = value legacy.next+totalSpan requests ∧
      (∀ q, q < value legacy.next ∨ value legacy.next+totalSpan requests ≤ q →
        observe q reference.slots = observe q legacy.slots) ∧
      (attempt PayloadTrieReserveCommandProgram.program out).result = none ∧
      charge+(attempt PayloadTrieReserveCommandProgram.program out).operations ≤ completeBound 244 H B t := by
  obtain ⟨t,pay,out,fresh,typed,reference,steps,cells,ran,heap,tape,frames,answer,related,oldRoot,next,storage,
    size,retained,halted,charge,_⟩ := batch_bit_exact_extent s legacy requests count initial same countValue ready
      bounded start dense oldExtent quantity encoded trie
  exact ⟨t,pay,out,fresh,typed,reference,steps,cells,ran,heap,tape,frames,answer,related,oldRoot,next,storage,
    size,retained,halted,charge⟩

end DirectedFlowCutGap.PayloadTrieArrayBatch
