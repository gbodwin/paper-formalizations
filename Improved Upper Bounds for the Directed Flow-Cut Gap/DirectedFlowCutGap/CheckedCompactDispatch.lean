import DirectedFlowCutGap.BitRecordSequences
import DirectedFlowCutGap.BitIndexedRecords
import DirectedFlowCutGap.MeasuredBinaryValue
import DirectedFlowCutGap.BitRecordAllocation
import DirectedFlowCutGap.CheckedCompactionLayout

/-! A copying collector for the register machine. The collector follows the
four active registers, the saved registers, and the two fields of every
reachable pair. Allocation totals count the original machine instructions. -/
namespace DirectedFlowCutGap.CheckedCompactDispatch

open DispatchCore CheckedCompactionLayout

private structure Copy where
  forwarding : Array Nat
  relocated : Array Cell
  owners : Array Nat

private def copyAddress (heap : Array Cell) (old : Nat) (copy : Copy) :
    Option (Nat × Copy) := do
  let cell ← heap[old]?
  let entry ← copy.forwarding[old]?
  if entry = 0 then
    let next := copy.relocated.size
    return (next, ⟨copy.forwarding.setIfInBounds old (next + 1),
      copy.relocated.push cell, copy.owners.push old⟩)
  else
    return (entry - 1, copy)

private def copyRegisters (heap : Array Cell) (roots : Registers) (copy : Copy) :
    Option (Registers × Copy) := do
  let (a, copy) ← copyAddress heap roots.a copy
  let (b, copy) ← copyAddress heap roots.b copy
  let (c, copy) ← copyAddress heap roots.c copy
  let (d, copy) ← copyAddress heap roots.d copy
  return (⟨a,b,c,d⟩, copy)

private def copyStack {slots : Nat} (heap : Array Cell) :
    List (Frame slots) → List (Frame slots) → Copy → Option (List (Frame slots) × Copy)
  | [], done, copy => some (done.reverse, copy)
  | frame :: rest, done, copy => do
    let (saved, copy) ← copyRegisters heap frame.saved copy
    copyStack heap rest ({frame with saved} :: done) copy

private def complete (heap : Array Cell) : Nat → Nat → Copy → Option Copy
  | 0, cursor, copy =>
    if cursor = copy.relocated.size then some copy else none
  | fuel + 1, cursor, copy => do
    match copy.relocated[cursor]? with
    | none => return copy
    | some (.pair left right) =>
      let (a, copy) ← copyAddress heap left copy
      let (b, copy) ← copyAddress heap right copy
      let next := {copy with relocated := copy.relocated.setIfInBounds cursor (.pair a b)}
      complete heap fuel (cursor + 1) next
    | some .nil | some (.flag _) => complete heap fuel (cursor + 1) copy

def collect {slots : Nat} (state : State slots) : Option (Payload slots) := do
  let initial : Copy := ⟨Array.replicate state.heap.size 0, #[], #[]⟩
  let (registers, copy) ← copyRegisters state.heap state.registers initial
  let (stack, copy) ← copyStack state.heap state.stack [] copy
  let done ← complete state.heap state.heap.size 0 copy
  return ⟨done.relocated, registers, stack, done.owners⟩

def propose {slots : Nat} (threshold : Nat) (_ : Nat) (state : State slots) :
    Option (Payload slots) :=
  if state.heap.size < threshold then none else collect state

def run {slots : Nat} (program : Fin slots → Instruction slots)
    (threshold fuel : Nat) (state : State slots) : Run slots :=
  CheckedCompactionLayout.drive program (propose threshold) fuel state [] 0

private theorem reserve_zero (entries : List Nat) {index value : Nat}
    (zeroEntry : entries[index]? = some 0) (nonzero : value ≠ 0) :
    (entries.set index value).count 0 + 1 = entries.count 0 := by
  induction entries generalizing index with
  | nil => simp at zeroEntry
  | cons head tail ih =>
    cases index with
    | zero =>
      have same : head = 0 := Option.some.inj zeroEntry
      subst head
      simp only [List.set, List.count_cons_of_ne nonzero, List.count_cons_self]
    | succ index =>
      have tailZero := ih (index := index) zeroEntry
      simp only [List.set, List.count_cons]
      omega

private def Copy.Fits (space : Nat) (copy : Copy) : Prop :=
  copy.relocated.size + copy.forwarding.toList.count 0 = space ∧
    copy.owners.size = copy.relocated.size ∧ copy.forwarding.size = space

private theorem address_fits {space : Nat} {heap : Array Cell} {old new : Nat}
    {before after : Copy} (fits : before.Fits space)
    (found : copyAddress heap old before = some (new,after)) : after.Fits space := by
  unfold copyAddress at found
  obtain ⟨cell,_,next⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry,original,finish⟩ := Option.bind_eq_some_iff.mp next
  by_cases unseen : entry = 0
  · rw [ite_eq_left unseen] at finish
    subst entry
    have same := congrArg Prod.snd (Option.some.inj finish)
    change (⟨before.forwarding.setIfInBounds old (before.relocated.size+1),
      before.relocated.push cell,before.owners.push old⟩ : Copy) = after at same
    subst after
    have spent := reserve_zero before.forwarding.toList (index := old)
      (value := before.relocated.size+1)
      (by simpa only [Array.getElem?_toList] using original) (Nat.succ_ne_zero before.relocated.size)
    obtain ⟨bank,owners,length⟩ := fits
    simp only [Copy.Fits, Array.size_push, Array.size_setIfInBounds, Array.toList_setIfInBounds]
    exact ⟨by omega,by omega,length⟩
  · rw [ite_eq_right unseen] at finish
    have same := congrArg Prod.snd (Option.some.inj finish)
    change before = after at same
    subst after
    exact fits

private theorem registers_fit {space : Nat} {heap : Array Cell} {roots relocated : Registers}
    {before after : Copy} (fits : before.Fits space)
    (found : copyRegisters heap roots before = some (relocated,after)) : after.Fits space := by
  unfold copyRegisters at found
  obtain ⟨⟨a,first⟩,ha,remain⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨b,second⟩,hb,remain⟩ := Option.bind_eq_some_iff.mp remain
  obtain ⟨⟨c,third⟩,hc,remain⟩ := Option.bind_eq_some_iff.mp remain
  obtain ⟨⟨d,fourth⟩,hd,finish⟩ := Option.bind_eq_some_iff.mp remain
  change some ((⟨a,b,c,d⟩ : Registers), fourth) = some (relocated,after) at finish
  have same := congrArg Prod.snd (Option.some.inj finish)
  change fourth = after at same
  subst after
  exact address_fits (address_fits (address_fits (address_fits fits ha) hb) hc) hd

private theorem stack_fits {slots space : Nat} {heap : Array Cell}
    {todo done observed : List (Frame slots)} {before after : Copy} (fits : before.Fits space)
    (found : copyStack heap todo done before = some (observed,after)) :
    after.Fits space ∧ observed.length = done.length + todo.length := by
  induction todo generalizing done before after observed with
  | nil =>
    have same : (done.reverse,before) = (observed,after) := Option.some.inj found
    have updated := congrArg Prod.snd same
    change before = after at updated
    have frames := congrArg (fun p : List (Frame slots) × Copy => p.1.length) same
    exact ⟨updated ▸ fits, by simpa only [List.length_reverse,List.length_nil,Nat.add_zero] using frames.symm⟩
  | cons frame todo ih =>
    unfold copyStack at found
    obtain ⟨⟨saved,middle⟩,crossed,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨reached,length⟩ := ih (registers_fit fits crossed) rest
    simp only [List.length_cons] at length ⊢
    exact ⟨reached,by omega⟩

private theorem complete_fits {space : Nat} {heap : Array Cell} {fuel cursor : Nat}
    {before after : Copy} (fits : before.Fits space)
    (found : complete heap fuel cursor before = some after) : after.Fits space := by
  induction fuel generalizing cursor before after with
  | zero =>
    unfold complete at found
    split at found
    · exact Option.some.inj found ▸ fits
    · contradiction
  | succ fuel ih =>
    unfold complete at found
    cases seen : before.relocated[cursor]? with
    | none =>
      rw [seen] at found
      exact Option.some.inj found ▸ fits
    | some cell =>
      cases cell with
      | nil | flag =>
        rw [seen] at found
        exact ih fits found
      | pair a b =>
        rw [seen] at found
        obtain ⟨⟨left,first⟩,ha,remain⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨⟨right,second⟩,hb,rest⟩ := Option.bind_eq_some_iff.mp remain
        have counted := address_fits (address_fits fits ha) hb
        apply ih _ rest
        simpa only [Copy.Fits, Array.size_setIfInBounds] using counted

/-- Each new copy marks one previously unused forwarding entry. Consequently
the collector uses at most one output cell and map entry per old address. -/
theorem collect_slot_counts {slots : Nat} {s : State slots} {payload : Payload slots}
    (found : collect s = some payload) :
    payload.heap.size ≤ s.heap.size ∧ payload.owners.size = payload.heap.size ∧
      payload.stack.length = s.stack.length := by
  unfold collect at found
  obtain ⟨⟨registers,first⟩,ha,remain⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨frames,second⟩,hb,remain⟩ := Option.bind_eq_some_iff.mp remain
  obtain ⟨third,hc,finish⟩ := Option.bind_eq_some_iff.mp remain
  change some (⟨third.relocated,registers,frames,third.owners⟩ : Payload slots) = some payload at finish
  have same := Option.some.inj finish
  subst payload
  have initial : (⟨Array.replicate s.heap.size 0,#[],#[]⟩ : Copy).Fits s.heap.size := by
    simp only [Copy.Fits, Array.size_empty, Array.toList_replicate, List.count_replicate_self,
      Nat.zero_add, Array.size_replicate, and_self]
  obtain ⟨ordered,framesCount⟩ := stack_fits (registers_fit initial ha) hb
  obtain ⟨bank,owners,_⟩ := complete_fits ordered hc
  change third.relocated.size ≤ s.heap.size ∧ third.owners.size = third.relocated.size ∧
    frames.length = s.stack.length
  exact ⟨by omega,owners,by simpa only [List.length_nil,Nat.zero_add] using framesCount⟩

/-! Charge the actual loops, including visits that fail. One address attempt
covers the fixed sequence of heap and forwarding accesses. Initializing a
forwarding entry, visiting a saved frame or cell, moving a pair, and reversing
one saved frame also each have a unit charge. -/

private abbrev Measured (A : Type) := Option A × Nat

private def follow {A B : Type} (start : Measured A) (next : A → Measured B) : Measured B :=
  match start.1 with
  | none => (none,start.2)
  | some value =>
    let done := next value
    (done.1,start.2+done.2)

private theorem follow_value {A B : Type} (start : Measured A) (next : A → Measured B) :
    (follow start next).1 = start.1.bind (fun value => (next value).1) := by
  cases found : start.1 <;> simp only [follow, found, Option.bind]

private theorem follow_work {A B : Type} {start : Measured A} {next : A → Measured B}
    {first rest : Nat} (paid : start.2 ≤ first)
    (later : ∀ value, start.1 = some value → (next value).2 ≤ rest) :
    (follow start next).2 ≤ first+rest := by
  cases found : start.1 with
  | none => simpa only [follow, found] using Nat.le_trans paid (Nat.le_add_right first rest)
  | some value => simpa only [follow, found] using Nat.add_le_add paid (later value found)

private def charge {A : Type} (work : Nat) (measured : Measured A) : Measured A :=
  (measured.1,measured.2+work)

private theorem charge_value {A : Type} (work : Nat) (m : Measured A) :
    (charge work m).1 = m.1 := rfl

private theorem charge_work {A : Type} (work : Nat) (m : Measured A) :
    (charge work m).2 = m.2+work := rfl

private def measuredAddress (heap : Array Cell) (old : Nat) (copy : Copy) : Measured (Nat × Copy) :=
  (copyAddress heap old copy,1)

private def measuredRegisters (heap : Array Cell) (roots : Registers) (copy : Copy) :
    Measured (Registers × Copy) :=
  follow (measuredAddress heap roots.a copy) fun (a,first) =>
  follow (measuredAddress heap roots.b first) fun (b,second) =>
  follow (measuredAddress heap roots.c second) fun (c,third) =>
  follow (measuredAddress heap roots.d third) fun (d,last) =>
    (some (⟨a,b,c,d⟩,last),0)

private theorem measuredRegisters_value (heap : Array Cell) (roots : Registers) (copy : Copy) :
    (measuredRegisters heap roots copy).1 = copyRegisters heap roots copy := by
  simp only [measuredRegisters, follow_value, measuredAddress, copyRegisters]
  rfl

private theorem measuredRegisters_work (heap : Array Cell) (roots : Registers) (copy : Copy) :
    (measuredRegisters heap roots copy).2 ≤ 4 := by
  change (measuredRegisters heap roots copy).2 ≤ 1+(1+(1+(1+0)))
  unfold measuredRegisters
  apply follow_work (Nat.le_refl 1)
  rintro ⟨a,first⟩ _
  apply follow_work (Nat.le_refl 1)
  rintro ⟨b,second⟩ _
  apply follow_work (Nat.le_refl 1)
  rintro ⟨c,third⟩ _
  apply follow_work (Nat.le_refl 1)
  rintro ⟨d,last⟩ _
  exact Nat.le_refl 0

private def measuredStack {slots : Nat} (heap : Array Cell) :
    List (Frame slots) → List (Frame slots) → Copy → Measured (List (Frame slots) × Copy)
  | [], done, copy => (some (done.reverse,copy),done.length+1)
  | frame::rest, done, copy => charge 1 <|
    follow (measuredRegisters heap frame.saved copy) fun (saved,next) =>
      measuredStack heap rest ({frame with saved}::done) next

private theorem measuredStack_value {slots : Nat} (heap : Array Cell)
    (todo done : List (Frame slots)) (copy : Copy) :
    (measuredStack heap todo done copy).1 = copyStack heap todo done copy := by
  induction todo generalizing done copy with
  | nil => rfl
  | cons frame rest ih =>
    simp only [measuredStack, charge_value, follow_value, measuredRegisters_value, copyStack]
    exact congrArg (Option.bind (copyRegisters heap frame.saved copy)) (funext fun ⟨saved,next⟩ => ih _ next)

private theorem measuredStack_work {slots : Nat} (heap : Array Cell)
    (todo done : List (Frame slots)) (copy : Copy) :
    (measuredStack heap todo done copy).2 ≤ 6*todo.length+done.length+1 := by
  induction todo generalizing done copy with
  | nil => simp only [measuredStack, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.le_refl]
  | cons frame rest ih =>
    have nested : (follow (measuredRegisters heap frame.saved copy) fun crossed =>
        measuredStack heap rest ({frame with saved := crossed.1}::done) crossed.2).2 ≤
          4+(6*rest.length+(done.length+1)+1) := by
      apply follow_work (measuredRegisters_work heap frame.saved copy)
      rintro ⟨saved,next⟩ _
      simpa only [List.length_cons] using ih ({frame with saved}::done) next
    simp only [measuredStack, charge_work, List.length_cons]
    omega

private def measuredComplete (heap : Array Cell) : Nat → Nat → Copy → Measured Copy
  | 0, cursor, copy => ((if cursor = copy.relocated.size then some copy else none),1)
  | fuel+1, cursor, copy =>
    match copy.relocated[cursor]? with
    | none => (some copy,1)
    | some (.pair a b) => charge 2 <|
      follow (measuredAddress heap a copy) fun (left,first) =>
      follow (measuredAddress heap b first) fun (right,second) =>
        let next := {second with relocated := second.relocated.setIfInBounds cursor (.pair left right)}
        measuredComplete heap fuel (cursor+1) next
    | some .nil | some (.flag _) => charge 1 (measuredComplete heap fuel (cursor+1) copy)

private theorem measuredComplete_value (heap : Array Cell) (fuel cursor : Nat) (copy : Copy) :
    (measuredComplete heap fuel cursor copy).1 = complete heap fuel cursor copy := by
  induction fuel generalizing cursor copy with
  | zero => rfl
  | succ fuel ih =>
    cases seen : copy.relocated[cursor]? with
    | none => simp only [measuredComplete, complete, seen]; rfl
    | some cell =>
      cases cell with
      | nil | flag => simp only [measuredComplete, complete, seen, charge_value, ih]
      | pair a b =>
        simp only [measuredComplete, complete, seen, charge_value, follow_value, measuredAddress]
        apply congrArg (Option.bind (copyAddress heap a copy))
        funext ⟨left,first⟩
        apply congrArg (Option.bind (copyAddress heap b first))
        funext ⟨right,second⟩
        exact ih _ _

private theorem measuredComplete_work (heap : Array Cell) (fuel cursor : Nat) (copy : Copy) :
    (measuredComplete heap fuel cursor copy).2 ≤ 4*fuel+1 := by
  induction fuel generalizing cursor copy with
  | zero => exact Nat.le_refl 1
  | succ fuel ih =>
    cases seen : copy.relocated[cursor]? with
    | none => simp only [measuredComplete, seen]; omega
    | some cell =>
      cases cell with
      | nil | flag =>
        simp only [measuredComplete, seen, charge_work]
        have tail := ih (cursor+1) copy
        omega
      | pair a b =>
        have nested : (follow (measuredAddress heap a copy) fun left =>
          follow (measuredAddress heap b left.2) fun right =>
            measuredComplete heap fuel (cursor+1)
              {right.2 with relocated := right.2.relocated.setIfInBounds cursor (.pair left.1 right.1)}).2 ≤
                1+(1+(4*fuel+1)) := by
          apply follow_work (Nat.le_refl 1)
          rintro ⟨left,first⟩ _
          apply follow_work (Nat.le_refl 1)
          rintro ⟨right,second⟩ _
          exact ih _ _
        simp only [measuredComplete, seen, charge_work]
        apply Nat.le_trans (Nat.add_le_add_right nested 2)
        omega

def measuredCollect {slots : Nat} (s : State slots) : Option (Payload slots) × Nat :=
  let before : Copy := ⟨Array.replicate s.heap.size 0,#[],#[]⟩
  charge (s.heap.size+1) <|
  follow (measuredRegisters s.heap s.registers before) fun (registers,first) =>
  follow (measuredStack s.heap s.stack [] first) fun (frames,second) =>
  follow (measuredComplete s.heap s.heap.size 0 second) fun last =>
    (some ⟨last.relocated,registers,frames,last.owners⟩,1)

theorem measuredCollect_value {slots : Nat} (s : State slots) :
    (measuredCollect s).1 = collect s := by
  simp only [measuredCollect, collect, charge_value, follow_value, measuredRegisters_value,
    measuredStack_value, measuredComplete_value]
  rfl

theorem measuredCollect_work {slots : Nat} (s : State slots) :
    (measuredCollect s).2 ≤ 5*s.heap.size+6*s.stack.length+8 := by
  let before : Copy := ⟨Array.replicate s.heap.size 0,#[],#[]⟩
  have nested : (follow (measuredRegisters s.heap s.registers before) fun (registers,first) =>
    follow (measuredStack s.heap s.stack [] first) fun (frames,second) =>
    follow (measuredComplete s.heap s.heap.size 0 second) fun last =>
      (some (⟨last.relocated,registers,frames,last.owners⟩ : Payload slots),1)).2 ≤
        4+((6*s.stack.length+1)+((4*s.heap.size+1)+1)) := by
    apply follow_work (measuredRegisters_work s.heap s.registers before)
    rintro ⟨registers,first⟩ _
    apply follow_work
    · simpa only [List.length_nil, Nat.add_zero] using measuredStack_work s.heap s.stack [] first
    rintro ⟨frames,second⟩ _
    apply follow_work (measuredComplete_work s.heap s.heap.size 0 second)
    intro last _
    exact Nat.le_refl 1
  unfold measuredCollect
  simp only [charge_work]
  change _ ≤ _
  dsimp only [before] at nested
  omega

/-! The collector's address attempt with binary lookup, updating and
forwarding arithmetic. Array and natural values are the interpretation of
the record lists and binary words. Record moves still carry a unit charge. -/

open BinaryArithmetic

private def addressLookup {A : Type} (records : Array A) (index : Nat) : Measured A :=
  BitIndexedRecords.read records.toList index.bits

private theorem addressLookup_value {A : Type} (records : Array A) (index : Nat) :
    (addressLookup records index).1 = records[index]? := by
  rw [addressLookup, BitIndexedRecords.array_read, value_bits]

private theorem addressLookup_work {A : Type} (records : Array A) {index space : Nat}
    (boundedIndex : index ≤ space) (boundedRecords : records.size ≤ space) :
    (addressLookup records index).2 ≤ BitIndexedRecords.scanBound space space.size :=
  (BitIndexedRecords.natural_read records boundedIndex).2.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right boundedRecords 1))

private def addressStore {A : Type} (records : Array A) (index : Nat) (item : A) :
    Array A × Nat :=
  let written := BitIndexedRecords.write records.toList index.bits item
  (written.1.toArray,written.2)

private theorem addressStore_value {A : Type} (records : Array A) (index : Nat) (item : A) :
    (addressStore records index item).1 = records.setIfInBounds index item := by
  simp only [addressStore, BitIndexedRecords.array_write, value_bits, Array.toArray_toList]

private theorem addressStore_work {A : Type} (records : Array A) {index space : Nat}
    (boundedIndex : index ≤ space) (boundedRecords : records.size ≤ space) (item : A) :
    (addressStore records index item).2 ≤ BitIndexedRecords.scanBound space space.size :=
  (BitIndexedRecords.natural_write records boundedIndex item).2.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right boundedRecords 1))

private def recordAppend {A : Type} (records : Array A) (item : A) : Array A × Nat :=
  let written := BitRecordAllocation.append item records.toList
  (written.1.toArray,written.2)

private theorem recordAppend_value {A : Type} (records : Array A) (item : A) :
    (recordAppend records item).1 = records.push item := by
  simp only [recordAppend, (BitRecordAllocation.array_append item records).1, Array.toArray_toList]

private theorem recordAppend_work {A : Type} (records : Array A) (item : A) :
    (recordAppend records item).2 = records.size+1 :=
  (BitRecordAllocation.array_append item records).2

private def newForwarding (old : Nat) (copy : Copy) (cell : Cell) : Measured (Nat × Copy) :=
  let next := copy.relocated.size
  let incremented := increment true next.bits
  let decoded := MeasuredBinaryValue.read incremented.1
  let forwarded := addressStore copy.forwarding old decoded.1
  let moved := recordAppend copy.relocated cell
  let owned := recordAppend copy.owners old
  (some (next,⟨forwarded.1,moved.1,owned.1⟩),
    incremented.2+decoded.2+forwarded.2+moved.2+owned.2)

private theorem newForwarding_value (old : Nat) (copy : Copy) (cell : Cell) :
    (newForwarding old copy cell).1 =
      some (copy.relocated.size,⟨copy.forwarding.setIfInBounds old (copy.relocated.size+1),
        copy.relocated.push cell,copy.owners.push old⟩) := by
  simp only [newForwarding, MeasuredBinaryValue.read_value, (increment_spec _ _).1,
    value_bits, Bool.toNat_true, addressStore_value, recordAppend_value]

private def existingForwarding (copy : Copy) (entry : Nat) : Measured (Nat × Copy) :=
  let lowered := predCore entry.bits
  let decoded := MeasuredBinaryValue.read lowered.1
  (some (decoded.1,copy),lowered.2+decoded.2)

private theorem existingForwarding_value (copy : Copy) {entry : Nat} (nonzero : entry ≠ 0) :
    (existingForwarding copy entry).1 = some (entry-1,copy) := by
  have positive : 0 < value entry.bits := by
    rw [value_bits]
    exact Nat.pos_of_ne_zero nonzero
  have lowered := (predCore_spec entry.bits).1 positive
  rw [value_bits] at lowered
  have smaller : value (predCore entry.bits).1 = entry-1 := by omega
  simp only [existingForwarding, MeasuredBinaryValue.read_value, smaller]

private def measuredForwarding (old : Nat) (copy : Copy) (cell : Cell) (entry : Nat) :
    Measured (Nat × Copy) :=
  let zero := isZero entry.bits
  charge (zero.2+1) (if zero.1 then newForwarding old copy cell else existingForwarding copy entry)

private theorem measuredForwarding_value (old : Nat) (copy : Copy) (cell : Cell) (entry : Nat) :
    (measuredForwarding old copy cell entry).1 =
      if entry = 0 then
        some (copy.relocated.size,⟨copy.forwarding.setIfInBounds old (copy.relocated.size+1),
          copy.relocated.push cell,copy.owners.push old⟩)
      else some (entry-1,copy) := by
  have tested : (isZero entry.bits).1 = true ↔ entry = 0 := by
    simpa only [value_bits] using (isZero_spec entry.bits).1
  by_cases unseen : entry = 0
  · have zero := tested.mpr unseen
    rw [measuredForwarding, charge_value, ite_eq_left zero, ite_eq_left unseen]
    exact newForwarding_value old copy cell
  · simp only [measuredForwarding, charge_value, ite_eq_right (fun yes => unseen (tested.mp yes)),
      ite_eq_right unseen, existingForwarding_value copy unseen]

private def measuredAddressBits (heap : Array Cell) (old : Nat) (copy : Copy) :
    Measured (Nat × Copy) :=
  follow (addressLookup heap old) fun cell =>
  follow (addressLookup copy.forwarding old) fun entry =>
    measuredForwarding old copy cell entry

private theorem measuredAddressBits_value (heap : Array Cell) (old : Nat) (copy : Copy) :
    (measuredAddressBits heap old copy).1 = copyAddress heap old copy := by
  simp only [measuredAddressBits, follow_value, addressLookup_value,
    measuredForwarding_value, copyAddress]
  rfl

private def forwardingWork (space : Nat) : Nat :=
  BitIndexedRecords.scanBound space space.size + 2*(space+1) +
    12*(space.size+2)+MeasuredBinaryValue.budget (space.size+1)+1

private def addressBitWork (space : Nat) : Nat :=
  BitIndexedRecords.scanBound space space.size +
    (BitIndexedRecords.scanBound space space.size + forwardingWork space)

private theorem measuredForwarding_work {old space : Nat} (copy : Copy) (cell : Cell) {entry : Nat}
    (index : old ≤ space) (fits : copy.Fits space) (entryFit : entry ≤ space) :
    (measuredForwarding old copy cell entry).2 ≤ forwardingWork space := by
  obtain ⟨remaining,ownerSize,tableSize⟩ := fits
  have used : copy.relocated.size ≤ space := by omega
  have entryWidth : entry.bits.length ≤ space.size := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_size entryFit
  have nextWidth : copy.relocated.size.bits.length ≤ space.size := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_size used
  have zeroWork := (isZero_spec entry.bits).2
  have incrementWork := (increment_spec true copy.relocated.size.bits).2.2
  have incrementWidth : (increment true copy.relocated.size.bits).1.length ≤ space.size+1 :=
    (increment_spec true copy.relocated.size.bits).2.1.trans (Nat.add_le_add_right nextWidth 1)
  have incrementDecode := (MeasuredBinaryValue.read_work (increment true copy.relocated.size.bits).1).trans
    (MeasuredBinaryValue.budget_mono incrementWidth)
  have storeWork := addressStore_work copy.forwarding index tableSize.le
    (MeasuredBinaryValue.read (increment true copy.relocated.size.bits).1).1
  have predWork := (predCore_spec entry.bits).2.2
  have predWidth : (predCore entry.bits).1.length ≤ space.size+1 :=
    (predCore_spec entry.bits).2.1.trans (entryWidth.trans (Nat.le_add_right _ _))
  have predDecode := (MeasuredBinaryValue.read_work (predCore entry.bits).1).trans
    (MeasuredBinaryValue.budget_mono predWidth)
  unfold measuredForwarding
  simp only [charge_work]
  split
  · simp only [newForwarding, recordAppend_work, forwardingWork]
    omega
  · simp only [existingForwarding, forwardingWork]
    omega

private def Copy.ForwardingBound (space : Nat) (copy : Copy) : Prop :=
  ∀ index entry : Nat, copy.forwarding[index]? = some entry → entry ≤ space

private theorem measuredAddressBits_work {heap : Array Cell} {old space : Nat} {copy : Copy}
    (index : old ≤ space) (heapFit : heap.size ≤ space)
    (fits : copy.Fits space) (values : copy.ForwardingBound space) :
    (measuredAddressBits heap old copy).2 ≤ addressBitWork space := by
  unfold measuredAddressBits addressBitWork
  apply follow_work (addressLookup_work heap index heapFit)
  intro cell _
  apply follow_work (addressLookup_work copy.forwarding index fits.2.2.le)
  intro entry found
  rw [addressLookup_value] at found
  exact measuredForwarding_work copy cell index fits (values old entry found)


private def CellsFit (space : Nat) (cells : Array Cell) : Prop :=
  ∀ {index : Nat} {cell : Cell}, cells[index]? = some cell →
    DispatchRelocation.CellRange (space+1) cell

private def Copy.Bounded (space : Nat) (copy : Copy) : Prop :=
  copy.Fits space ∧ copy.ForwardingBound space ∧ CellsFit space copy.relocated ∧
    ∀ {index owner : Nat}, copy.owners[index]? = some owner → owner < space

private theorem address_bounds {space : Nat} {heap : Array Cell} {old new : Nat}
    {before after : Copy} (heapSize : heap.size ≤ space) (heapFit : CellsFit space heap)
    (fits : before.Bounded space) (found : copyAddress heap old before = some (new,after)) :
    new ≤ space ∧ after.Bounded space := by
  have sizes := address_fits fits.1 found
  unfold copyAddress at found
  obtain ⟨cell,heapRead,next⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry,forwardRead,finish⟩ := Option.bind_eq_some_iff.mp next
  by_cases unseen : entry = 0
  · rw [ite_eq_left unseen] at finish
    have pair := Option.some.inj finish
    have returned : before.relocated.size = new := congrArg Prod.fst pair
    have updated : (⟨before.forwarding.setIfInBounds old (before.relocated.size+1),
      before.relocated.push cell,before.owners.push old⟩ : Copy) = after := congrArg Prod.snd pair
    subst new
    subst after
    have bank := sizes.1
    simp only [Array.size_push] at bank
    refine ⟨by omega,sizes,?_,?_,?_⟩
    · intro index value observed
      change (before.forwarding.setIfInBounds old (before.relocated.size+1))[index]? = some value at observed
      by_cases written : old = index
      · subst index
        have inBounds := (Array.getElem?_eq_some_iff.mp forwardRead).1
        rw [Array.getElem?_setIfInBounds_self_of_lt inBounds] at observed
        have eq := Option.some.inj observed
        omega
      · rw [Array.getElem?_setIfInBounds_ne written] at observed
        exact fits.2.1 index value observed
    · intro index item observed
      change (before.relocated.push cell)[index]? = some item at observed
      rw [Array.getElem?_push] at observed
      by_cases added : index = before.relocated.size
      · rw [ite_eq_left added] at observed
        cases Option.some.inj observed
        exact heapFit heapRead
      · rw [ite_eq_right added] at observed
        exact fits.2.2.1 observed
    · intro index owner observed
      change (before.owners.push old)[index]? = some owner at observed
      rw [Array.getElem?_push] at observed
      by_cases added : index = before.owners.size
      · rw [ite_eq_left added] at observed
        cases Option.some.inj observed
        exact (Array.getElem?_eq_some_iff.mp heapRead).1.trans_le heapSize
      · rw [ite_eq_right added] at observed
        exact fits.2.2.2 observed
  · rw [ite_eq_right unseen] at finish
    have pair := Option.some.inj finish
    have returned : entry-1 = new := congrArg Prod.fst pair
    have stored : before = after := congrArg Prod.snd pair
    rw [← returned, ← stored]
    exact ⟨(Nat.sub_le _ _).trans (fits.2.1 old entry forwardRead),fits⟩

private def writePair (cursor a b : Nat) (copy : Copy) : Copy :=
  {copy with relocated := copy.relocated.setIfInBounds cursor (.pair a b)}

private theorem writePair_bounds {space cursor a b : Nat} {copy : Copy}
    (fits : copy.Bounded space) (left : a ≤ space) (right : b ≤ space) :
    (writePair cursor a b copy).Bounded space := by
  refine ⟨?_,fits.2.1,?_,fits.2.2.2⟩
  · simpa only [writePair, Copy.Fits, Array.size_setIfInBounds] using fits.1
  · intro index item observed
    change (copy.relocated.setIfInBounds cursor (.pair a b))[index]? = some item at observed
    by_cases updated : cursor = index
    · subst index
      rw [Array.getElem?_setIfInBounds_self] at observed
      split at observed
      · cases Option.some.inj observed
        exact ⟨Nat.lt_succ_of_le left,Nat.lt_succ_of_le right⟩
      · contradiction
    · rw [Array.getElem?_setIfInBounds_ne updated] at observed
      exact fits.2.2.1 observed

private def registerBits (heap : Array Cell) (roots : Registers) (copy : Copy) :
    Measured (Registers × Copy) :=
  follow (measuredAddressBits heap roots.a copy) fun (a,first) =>
  follow (measuredAddressBits heap roots.b first) fun (b,second) =>
  follow (measuredAddressBits heap roots.c second) fun (c,third) =>
  follow (measuredAddressBits heap roots.d third) fun (d,last) =>
    (some (⟨a,b,c,d⟩,last),0)

private theorem registerBits_value (heap : Array Cell) (roots : Registers) (copy : Copy) :
    (registerBits heap roots copy).1 = copyRegisters heap roots copy := by
  simp only [registerBits, follow_value, measuredAddressBits_value, copyRegisters]
  rfl

private theorem registerBits_work {heap : Array Cell} {roots : Registers} {copy : Copy} {space : Nat}
    (heapSize : heap.size ≤ space) (heapFields : CellsFit space heap)
    (rootFit : DispatchRelocation.RegisterRange (space+1) roots) (copyFit : copy.Bounded space) :
    (registerBits heap roots copy).2 ≤ 4*addressBitWork space := by
  have aFit : roots.a ≤ space := Nat.le_of_lt_succ (rootFit .r0)
  have bFit : roots.b ≤ space := Nat.le_of_lt_succ (rootFit .r1)
  have cFit : roots.c ≤ space := Nat.le_of_lt_succ (rootFit .r2)
  have dFit : roots.d ≤ space := Nat.le_of_lt_succ (rootFit .r3)
  have pay (current : Copy) (fit : current.Bounded space) {old : Nat} (valid : old ≤ space) :=
    measuredAddressBits_work valid heapSize fit.1 fit.2.1
  have keep {input output : Copy} {old new : Nat} (fit : input.Bounded space)
      (ok : (measuredAddressBits heap old input).1 = some (new,output)) :
      output.Bounded space :=
    (address_bounds heapSize heapFields fit ((measuredAddressBits_value heap old input) ▸ ok)).2
  rw [show 4*addressBitWork space = addressBitWork space+
    (addressBitWork space+(addressBitWork space+(addressBitWork space+0))) by omega]
  unfold registerBits
  apply follow_work (pay copy copyFit aFit)
  rintro ⟨a,first⟩ didA
  have firstFit := keep copyFit didA
  apply follow_work (pay first firstFit bFit)
  rintro ⟨b,second⟩ didB
  have secondFit := keep firstFit didB
  apply follow_work (pay second secondFit cFit)
  rintro ⟨c,third⟩ didC
  have thirdFit := keep secondFit didC
  apply follow_work (pay third thirdFit dFit)
  rintro ⟨d,last⟩ _
  exact Nat.le_refl 0

private theorem registers_bounds {space : Nat} {heap : Array Cell} {roots updated : Registers}
    {before after : Copy} (heapSize : heap.size ≤ space) (heapFit : CellsFit space heap) (fits : before.Bounded space)
    (copied : copyRegisters heap roots before = some (updated,after)) :
    DispatchRelocation.RegisterRange (space+1) updated ∧ after.Bounded space := by
  unfold copyRegisters at copied
  obtain ⟨⟨a,first⟩,didA,tail⟩ := Option.bind_eq_some_iff.mp copied
  obtain ⟨⟨b,second⟩,didB,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨c,third⟩,didC,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨d,last⟩,didD,done⟩ := Option.bind_eq_some_iff.mp tail
  have final := Option.some.inj done
  have newRegisters : (⟨a,b,c,d⟩ : Registers) = updated := congrArg Prod.fst final
  have lastEq : last = after := congrArg Prod.snd final
  subst updated
  subst after
  obtain ⟨fa,firstFit⟩ := address_bounds heapSize heapFit fits didA
  obtain ⟨fb,secondFit⟩ := address_bounds heapSize heapFit firstFit didB
  obtain ⟨fc,thirdFit⟩ := address_bounds heapSize heapFit secondFit didC
  obtain ⟨fd,lastFit⟩ := address_bounds heapSize heapFit thirdFit didD
  refine ⟨?_,lastFit⟩
  intro which
  cases which
  · exact Nat.lt_succ_of_le fa
  · exact Nat.lt_succ_of_le fb
  · exact Nat.lt_succ_of_le fc
  · exact Nat.lt_succ_of_le fd

private def stackBits {slots : Nat} (heap : Array Cell) :
    List (Frame slots) → List (Frame slots) → Copy → Measured (List (Frame slots) × Copy)
  | [], done, copy => (some (done.reverse,copy),done.length+1)
  | frame::rest, done, copy => charge 2 <|
    follow (registerBits heap frame.saved copy) fun copied =>
      stackBits heap rest ({frame with saved := copied.1}::done) copied.2

private theorem stackBits_value {slots : Nat} (heap : Array Cell)
    (todo done : List (Frame slots)) (copy : Copy) :
    (stackBits heap todo done copy).1 = copyStack heap todo done copy := by
  induction todo generalizing done copy with
  | nil => rfl
  | cons head rest ih =>
    simp only [stackBits, charge_value, follow_value, registerBits_value, copyStack]
    apply congrArg (Option.bind (copyRegisters heap head.saved copy))
    funext next
    exact ih _ _

private theorem stackBits_work {slots space : Nat} {heap : Array Cell}
    (heapSize : heap.size ≤ space) (heapFields : CellsFit space heap)
    (todo done : List (Frame slots)) (copy : Copy)
    (rootsFit : ∀ frame ∈ todo, DispatchRelocation.RegisterRange (space+1) frame.saved)
    (copyFit : copy.Bounded space) :
    (stackBits heap todo done copy).2 ≤ (4*addressBitWork space+3)*todo.length+done.length+1 := by
  induction todo generalizing done copy with
  | nil => simp only [stackBits, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.le_refl]
  | cons head rest ih =>
    have headFit := rootsFit head List.mem_cons_self
    have tailFit : ∀ frame ∈ rest, DispatchRelocation.RegisterRange (space+1) frame.saved :=
      fun frame member => rootsFit frame (List.mem_cons_of_mem _ member)
    have bounded : (follow (registerBits heap head.saved copy) fun copied =>
      stackBits heap rest ({head with saved := copied.1}::done) copied.2).2 ≤
        4*addressBitWork space + ((4*addressBitWork space+3)*rest.length+(done.length+1)+1) := by
      apply follow_work (registerBits_work heapSize heapFields headFit copyFit)
      rintro ⟨saved,next⟩ reached
      rw [registerBits_value] at reached
      exact ih ({head with saved}::done) next tailFit (registers_bounds heapSize heapFields copyFit reached).2
    simp only [stackBits, charge_work, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem stack_bounds {slots space : Nat} {heap : Array Cell}
    {todo done updated : List (Frame slots)} {before after : Copy}
    (heapSize : heap.size ≤ space) (heapFields : CellsFit space heap) (fits : before.Bounded space)
    (doneFit : ∀ f ∈ done, DispatchRelocation.RegisterRange (space+1) f.saved)
    (copied : copyStack heap todo done before = some (updated,after)) :
    (∀ f ∈ updated, DispatchRelocation.RegisterRange (space+1) f.saved) ∧ after.Bounded space := by
  induction todo generalizing done updated before after with
  | nil =>
    have seen := Option.some.inj copied
    have same : before = after := congrArg Prod.snd seen
    have order : done.reverse = updated := congrArg Prod.fst seen
    subst updated
    refine ⟨?_,same ▸ fits⟩
    intro f member
    exact doneFit f (List.mem_reverse.mp member)
  | cons head rest ih =>
    unfold copyStack at copied
    obtain ⟨⟨saved,next⟩,moved,copied⟩ := Option.bind_eq_some_iff.mp copied
    obtain ⟨savedFit,nextFit⟩ := registers_bounds heapSize heapFields fits moved
    apply ih nextFit _ copied
    intro f member
    rcases List.mem_cons.mp member with same | others
    · subst f
      exact savedFit
    · exact doneFit f others

private theorem complete_bounds {space : Nat} {heap : Array Cell} {fuel cursor : Nat}
    {before after : Copy} (heapSize : heap.size ≤ space) (heapFields : CellsFit space heap) (fits : before.Bounded space)
    (found : complete heap fuel cursor before = some after) : after.Bounded space := by
  induction fuel generalizing cursor before after with
  | zero =>
    unfold complete at found
    split at found
    · exact Option.some.inj found ▸ fits
    · contradiction
  | succ fuel ih =>
    unfold complete at found
    cases seen : before.relocated[cursor]? with
    | none =>
      rw [seen] at found
      exact Option.some.inj found ▸ fits
    | some cell =>
      cases cell with
      | nil | flag =>
        rw [seen] at found
        exact ih fits found
      | pair a b =>
        rw [seen] at found
        obtain ⟨⟨left,first⟩,ha,remain⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨⟨right,second⟩,hb,rest⟩ := Option.bind_eq_some_iff.mp remain
        obtain ⟨leftFit,firstFit⟩ := address_bounds heapSize heapFields fits ha
        obtain ⟨rightFit,secondFit⟩ := address_bounds heapSize heapFields firstFit hb
        exact ih (writePair_bounds secondFit leftFit rightFit) rest

private def advanceCursor (cursor : Nat) : Nat × Nat :=
  let next := increment true cursor.bits
  let decoded := MeasuredBinaryValue.read next.1
  (decoded.1,next.2+decoded.2)

private theorem advanceCursor_value (cursor : Nat) : (advanceCursor cursor).1 = cursor+1 := by
  simp only [advanceCursor, MeasuredBinaryValue.read_value, (increment_spec _ _).1,
    value_bits, Bool.toNat_true]

private def cursorWork (space : Nat) : Nat :=
  8*(space.size+1)+MeasuredBinaryValue.budget (space.size+1)

private theorem advanceCursor_work {cursor space : Nat} (bounded : cursor ≤ space) :
    (advanceCursor cursor).2 ≤ cursorWork space := by
  have width : cursor.bits.length ≤ space.size := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le_size bounded
  have nextWidth := (increment_spec true cursor.bits).2.1.trans (Nat.add_le_add_right width 1)
  have paid := (increment_spec true cursor.bits).2.2
  have decoded := (MeasuredBinaryValue.read_work (increment true cursor.bits).1).trans
    (MeasuredBinaryValue.budget_mono nextWidth)
  unfold advanceCursor cursorWork
  dsimp only
  omega

private def completeBits (heap : Array Cell) : Nat → Nat → Copy → Measured Copy
  | 0, cursor, copy =>
    let same := BinaryArithmetic.compare cursor.bits copy.relocated.size.bits
    (if same.equal then some copy else none,same.steps+1)
  | fuel+1, cursor, copy =>
    let current := addressLookup copy.relocated cursor
    charge (current.2+1) <|
      match current.1 with
      | none => (some copy,0)
      | some (.pair a b) =>
        follow (measuredAddressBits heap a copy) fun left =>
        follow (measuredAddressBits heap b left.2) fun right =>
          let written := addressStore right.2.relocated cursor (.pair left.1 right.1)
          let next := advanceCursor cursor
          charge (written.2+next.2) <|
            completeBits heap fuel next.1 {right.2 with relocated := written.1}
      | some .nil | some (.flag _) =>
        let next := advanceCursor cursor
        charge next.2 (completeBits heap fuel next.1 copy)

private theorem completeBits_value (heap : Array Cell) (fuel cursor : Nat) (copy : Copy) :
    (completeBits heap fuel cursor copy).1 = complete heap fuel cursor copy := by
  induction fuel generalizing cursor copy with
  | zero =>
    have same : (BinaryArithmetic.compare cursor.bits copy.relocated.size.bits).equal = true ↔ cursor = copy.relocated.size := by
      simpa only [value_bits] using (compare_spec cursor.bits copy.relocated.size.bits).2.1
    simp only [completeBits,complete,same]
  | succ fuel ih =>
    cases current : copy.relocated[cursor]? with
    | none => simp only [completeBits,charge_value,addressLookup_value,complete,current]; rfl
    | some cell =>
      cases cell with
      | nil | flag =>
        simp only [completeBits,charge_value,addressLookup_value,complete,current,advanceCursor_value,ih]
      | pair a b =>
        simp only [completeBits,charge_value,addressLookup_value,complete,current,
          follow_value,measuredAddressBits_value,advanceCursor_value,addressStore_value]
        apply congrArg (Option.bind (copyAddress heap a copy))
        funext ⟨left,first⟩
        apply congrArg (Option.bind (copyAddress heap b first))
        funext ⟨right,second⟩
        exact ih _ _

private def completionCheckWork (space : Nat) : Nat := 16*(space.size+1)+1

private def completionStepWork (space : Nat) : Nat :=
  BitIndexedRecords.scanBound space space.size+1 +
    (addressBitWork space+(addressBitWork space+
      (BitIndexedRecords.scanBound space space.size+cursorWork space)))

private theorem completeBits_work {heap : Array Cell} {space : Nat}
    (heapSize : heap.size ≤ space) (heapFields : CellsFit space heap)
    (fuel cursor : Nat) (copy : Copy) (room : cursor+fuel ≤ space) (copyFit : copy.Bounded space) :
    (completeBits heap fuel cursor copy).2 ≤ fuel*completionStepWork space+completionCheckWork space := by
  let scan := BitIndexedRecords.scanBound space space.size
  have present : copy.relocated.size ≤ space := by
    have reserved := copyFit.1.1
    omega
  induction fuel generalizing cursor copy with
  | zero =>
    have width : max cursor.bits.length copy.relocated.size.bits.length ≤ space.size := by
      apply max_le
      · rw [Nat.size_eq_bits_len]
        exact Nat.size_le_size (by omega : cursor ≤ space)
      · rw [Nat.size_eq_bits_len]
        exact Nat.size_le_size present
    have paid := (compare_spec cursor.bits copy.relocated.size.bits).2.2
    simp only [completeBits,Nat.zero_mul,Nat.zero_add,completionCheckWork]
    omega
  | succ fuel ih =>
    let remaining := fuel*completionStepWork space+completionCheckWork space
    have roomNow : cursor ≤ space := by omega
    have nextRoom : cursor+1+fuel ≤ space := by omega
    have lookup := addressLookup_work copy.relocated roomNow present
    have advance := advanceCursor_work roomNow
    have collectMore (candidate : Copy) (fit : candidate.Bounded space) :
        (completeBits heap fuel (cursor+1) candidate).2 ≤ remaining := by
      have reserved := fit.1.1
      exact ih (cursor+1) candidate nextRoom fit (by omega)
    have keep {inCopy outCopy : Copy} {old new : Nat} (bounds : inCopy.Bounded space)
        (success : (measuredAddressBits heap old inCopy).1 = some (new,outCopy)) :=
      address_bounds heapSize heapFields bounds ((measuredAddressBits_value heap old inCopy) ▸ success)
    rw [Nat.succ_mul]
    cases found : copy.relocated[cursor]? with
    | none =>
      simp only [completeBits, charge_work, addressLookup_value, found, Nat.zero_add]
      unfold completionStepWork
      omega
    | some cell =>
      cases cell with
      | nil | flag =>
        have rest := collectMore copy copyFit
        simp only [completeBits, charge_work, addressLookup_value, found, advanceCursor_value]
        dsimp only [remaining] at rest
        unfold completionStepWork at rest ⊢
        omega
      | pair a b =>
        obtain ⟨leftBound,rightBound⟩ := copyFit.2.2.1 found
        have nested : (follow (measuredAddressBits heap a copy) fun left =>
          follow (measuredAddressBits heap b left.2) fun right =>
            let written := addressStore right.2.relocated cursor (.pair left.1 right.1)
            let next := advanceCursor cursor
            charge (written.2+next.2) (completeBits heap fuel next.1 {right.2 with relocated := written.1})).2 ≤
              addressBitWork space+(addressBitWork space+(scan+cursorWork space+remaining)) := by
          apply follow_work (measuredAddressBits_work (Nat.le_of_lt_succ leftBound) heapSize copyFit.1 copyFit.2.1)
          rintro ⟨left,first⟩ successA
          obtain ⟨leftFit,firstFit⟩ := keep copyFit successA
          apply follow_work (measuredAddressBits_work (Nat.le_of_lt_succ rightBound) heapSize firstFit.1 firstFit.2.1)
          rintro ⟨right,second⟩ successB
          obtain ⟨rightFit,secondFit⟩ := keep firstFit successB
          have secondSize : second.relocated.size ≤ space := by
            have bank := secondFit.1.1
            omega
          have stored := addressStore_work second.relocated roomNow secondSize (.pair left right)
          have rest := collectMore (writePair cursor left right second) (writePair_bounds secondFit leftFit rightFit)
          simp only [charge_work,advanceCursor_value,addressStore_value]
          change (completeBits heap fuel (cursor+1) (writePair cursor left right second)).2 +
            ((addressStore second.relocated cursor (.pair left right)).2+(advanceCursor cursor).2) ≤ _
          unfold scan
          omega
        simp only [completeBits, charge_work, addressLookup_value, found]
        dsimp only [scan,remaining] at nested
        unfold completionStepWork at nested ⊢
        omega

private def startedCopy (capacity : Nat) : Copy :=
  ⟨Array.replicate capacity 0,#[],#[]⟩

private theorem startedCopy_bounded (space : Nat) : (startedCopy space).Bounded space := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [startedCopy, Copy.Fits, Array.size_empty, Array.toList_replicate,List.count_replicate_self,
      Nat.zero_add,Array.size_replicate,and_self]
  · intro index entry seen
    simp only [startedCopy,Array.getElem?_replicate] at seen
    split at seen
    · cases Option.some.inj seen
      exact Nat.zero_le _
    · contradiction
  · intro index cell seen
    simp only [startedCopy, Array.getElem?_empty, reduceCtorEq] at seen
  · intro index owner seen
    simp only [startedCopy, Array.getElem?_empty, reduceCtorEq] at seen

private def allocateForwarding (capacity : Nat) : Measured Copy :=
  let written := BitRecordAllocation.fill (0 : Nat) capacity capacity.bits
  (written.1.map (fun items => ⟨items.toArray,#[],#[]⟩),written.2)

private theorem allocateForwarding_value (capacity : Nat) :
    (allocateForwarding capacity).1 = some (startedCopy capacity) := by
  simp only [allocateForwarding,(BitRecordAllocation.array_initialize (0 : Nat) capacity).1,
    Option.map_some,Array.toArray_toList,startedCopy]

def collectBits {slots : Nat} (s : State slots) : Option (Payload slots) × Nat :=
  follow (allocateForwarding s.heap.size) fun before =>
  follow (registerBits s.heap s.registers before) fun (roots,first) =>
  follow (stackBits s.heap s.stack [] first) fun (frames,second) =>
  follow (completeBits s.heap s.heap.size 0 second) fun last =>
    (some ⟨last.relocated,roots,frames,last.owners⟩,1)

theorem collectBits_value {slots : Nat} (s : State slots) : (collectBits s).1 = collect s := by
  simp only [collectBits,follow_value,allocateForwarding_value,registerBits_value,stackBits_value,
    completeBits_value,collect,startedCopy,Option.bind_some]
  rfl

def collectBitWork (space frames : Nat) : Nat :=
  BitIndexedRecords.scanBound space space.size + (4*addressBitWork space +
    ((4*addressBitWork space+3)*frames+1 + (space*completionStepWork space+completionCheckWork space+1)))

theorem collectBits_work {slots : Nat} (s : State slots)
    (roots : DispatchRelocation.RegisterRange (s.heap.size+1) s.registers)
    (stack : ∀ frame ∈ s.stack, DispatchRelocation.RegisterRange (s.heap.size+1) frame.saved)
    (fields : ∀ {index : Nat} {cell : Cell}, s.heap[index]? = some cell →
      DispatchRelocation.CellRange (s.heap.size+1) cell) :
    (collectBits s).2 ≤ collectBitWork s.heap.size s.stack.length := by
  unfold collectBits collectBitWork
  have initialized : (allocateForwarding s.heap.size).2 ≤
      BitIndexedRecords.scanBound s.heap.size s.heap.size.size :=
    (BitRecordAllocation.array_initialize (0 : Nat) s.heap.size).2
  apply follow_work initialized
  intro initial observed
  rw [allocateForwarding_value] at observed
  have initialEq := Option.some.inj observed
  subst initial
  have startFit := startedCopy_bounded s.heap.size
  have heapFit : CellsFit s.heap.size s.heap := fields
  apply follow_work (registerBits_work le_rfl heapFit roots startFit)
  rintro ⟨registers,first⟩ didRoots
  rw [registerBits_value] at didRoots
  have firstFit := (registers_bounds le_rfl heapFit startFit didRoots).2
  apply follow_work (show (stackBits s.heap s.stack [] first).2 ≤
    (4*addressBitWork s.heap.size+3)*s.stack.length+1 from stackBits_work le_rfl heapFit _ _ _ stack firstFit)
  rintro ⟨frames,second⟩ didStack
  rw [stackBits_value] at didStack
  have secondFit := (stack_bounds le_rfl heapFit firstFit (fun _ h => False.elim (List.not_mem_nil h)) didStack).2
  apply follow_work (completeBits_work le_rfl heapFit s.heap.size 0 second (Nat.zero_add _).le secondFit)
  intro last _
  exact Nat.le_refl 1


/-- An algebraic bound parameterized by maximum passed word width. -/
def collectWorkBound {R : Type*} [Semiring R] (space frames width : R) : R :=
  let scan := (space+1)*(12*(width+1)+4)
  let decoded := MeasuredBinaryValue.budget (width+1)
  let address := scan + (scan + (scan+2*(space+1)+12*(width+2)+decoded+1))
  let step := scan+1+(address+(address+(scan+(8*(width+1)+decoded))))
  scan+(4*address+((4*address+3)*frames+1+(space*step+(16*(width+1)+1)+1)))

theorem collectBitWork_eq (space frames : Nat) :
    collectBitWork space frames = collectWorkBound space frames space.size := rfl

theorem collectWorkBound_mono {space frames width heap stack wide : Nat}
    (heapBound : space ≤ heap) (stackBound : frames ≤ stack) (bitBound : width ≤ wide) :
    collectWorkBound space frames width ≤ collectWorkBound heap stack wide := by
  unfold collectWorkBound MeasuredBinaryValue.budget
  dsimp only
  gcongr

theorem collectWorkBound_eval (space frames width : Polynomial Nat) (size : Nat) :
    (collectWorkBound space frames width).eval size =
      collectWorkBound (space.eval size) (frames.eval size) (width.eval size) := by
  simp [collectWorkBound,MeasuredBinaryValue.budget]

theorem collectBitWork_le {space frames heap stack : Nat} (heapBound : space ≤ heap)
    (stackBound : frames ≤ stack) :
    collectBitWork space frames ≤ collectWorkBound heap stack heap := by
  rw [collectBitWork_eq]
  have sizeBound : space.size ≤ space := Nat.size_le.mpr space.lt_two_pow_self
  exact collectWorkBound_mono heapBound stackBound (sizeBound.trans heapBound)

/-- When collection produces a payload, its returned addresses, saved
registers, relocated pair fields and owner entries fit the input extent. -/
theorem collect_payload_widths {slots : Nat} {s : State slots} {payload : Payload slots}
    (heapFields : ∀ {index : Nat} {cell : Cell}, s.heap[index]? = some cell →
      DispatchRelocation.CellRange (s.heap.size+1) cell)
    (collected : collect s = some payload) :
    DispatchRelocation.RegisterRange (s.heap.size+1) payload.registers ∧
    (∀ f ∈ payload.stack, DispatchRelocation.RegisterRange (s.heap.size+1) f.saved) ∧
    (∀ {index : Nat} {cell : Cell}, payload.heap[index]? = some cell →
      DispatchRelocation.CellRange (s.heap.size+1) cell) ∧
    (∀ {index entry : Nat}, payload.owners[index]? = some entry → entry < s.heap.size) := by
  let width := s.heap.size
  let initial := startedCopy width
  unfold collect at collected
  change (do
    let (registers,first) ← copyRegisters s.heap s.registers initial
    let (frames,second) ← copyStack s.heap s.stack [] first
    let third ← complete s.heap width 0 second
    return ⟨third.relocated,registers,frames,third.owners⟩) = some payload at collected
  obtain ⟨⟨registers,first⟩,roots,rest⟩ := Option.bind_eq_some_iff.mp collected
  obtain ⟨⟨frames,second⟩,stack,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨third,visited,finished⟩ := Option.bind_eq_some_iff.mp rest
  have fields : CellsFit width s.heap := heapFields
  obtain ⟨rootWidth,rootState⟩ := registers_bounds le_rfl fields (startedCopy_bounded width) roots
  obtain ⟨stackWidth,stackState⟩ := stack_bounds le_rfl fields rootState
    (fun _ member => False.elim (List.not_mem_nil member)) stack
  have last := complete_bounds le_rfl fields stackState visited
  have same : (⟨third.relocated,registers,frames,third.owners⟩ : Payload slots) = payload :=
    Option.some.inj finished
  subst payload
  exact ⟨rootWidth,stackWidth,last.2.2.1,last.2.2.2⟩

/-! Copy all traversed data records through their charged binary representation. -/

private def scanCells (heap : Array Cell) (address : Nat) : Measured Cell :=
  BitRecordSequences.lookup BitRecordCopies.cell heap address

private def scanNumbers (table : Array Nat) (address : Nat) : Measured Nat :=
  BitRecordSequences.lookup BitRecordCopies.natural table address

private theorem scanCells_value (heap : Array Cell) (address : Nat) :
    (scanCells heap address).1 = heap[address]? :=
  BitRecordSequences.lookup_value _ _ _ BitRecordCopies.cell_value

private theorem scanNumbers_value (table : Array Nat) (address : Nat) :
    (scanNumbers table address).1 = table[address]? :=
  BitRecordSequences.lookup_value _ _ _ BitRecordCopies.natural_value

private def advanceNumber (number : Nat) : Nat × Nat :=
  let encoded := BinaryNaturalView.encode number
  let advanced := BinaryArithmetic.increment true encoded.1
  let decoded := BinaryNaturalView.decode advanced.1
  (decoded.1,encoded.2+advanced.2+decoded.2)

private theorem advanceNumber_value (number : Nat) : (advanceNumber number).1 = number+1 := by
  simp only [advanceNumber,BinaryNaturalView.decode_value,(BinaryArithmetic.increment_spec _ _).1,
    BinaryNaturalView.encode_value,Bool.toNat_true]

private def lowerNumber (word : BinaryArithmetic.Bits) : Nat × Nat :=
  let reduced := BinaryArithmetic.predCore word
  let decoded := BinaryNaturalView.decode reduced.1
  (decoded.1,reduced.2+decoded.2)

private theorem lowerNumber_value (word : BinaryArithmetic.Bits)
    (nonzero : 0 < BinaryArithmetic.value word) :
    (lowerNumber word).1 = BinaryArithmetic.value word-1 := by
  have borrow := (BinaryArithmetic.predCore_spec word).1 nonzero
  simp only [lowerNumber,BinaryNaturalView.decode_value]
  omega

private def storeCopied (old : Nat) (copy : Copy) (cell : Cell) : Measured (Nat × Copy) :=
  let next := copy.relocated.size
  let entry := advanceNumber next
  let forwarding := BitRecordSequences.replace BitRecordCopies.natural copy.forwarding old entry.1
  let cells := BitRecordSequences.append BitRecordCopies.cell copy.relocated cell
  let owners := BitRecordSequences.append BitRecordCopies.natural copy.owners old
  (some (next,⟨forwarding.1,cells.1,owners.1⟩),entry.2+forwarding.2+cells.2+owners.2)

private theorem storeCopied_value (old : Nat) (copy : Copy) (cell : Cell) :
    (storeCopied old copy cell).1 = some
      (copy.relocated.size,⟨copy.forwarding.setIfInBounds old (copy.relocated.size+1),
        copy.relocated.push cell,copy.owners.push old⟩) := by
  simp only [storeCopied,advanceNumber_value,
    BitRecordSequences.replace_value _ _ _ _ BitRecordCopies.natural_value,
    BitRecordSequences.append_value _ _ _ BitRecordCopies.cell_value,
    BitRecordSequences.append_value _ _ _ BitRecordCopies.natural_value]

private def useCopied (old : Nat) (copy : Copy) (cell : Cell) (entry : Nat) : Measured (Nat × Copy) :=
  let ready := BinaryNaturalView.encode entry
  let free := BinaryArithmetic.isZero ready.1
  charge (ready.2+free.2+1) <|
    if free.1 then storeCopied old copy cell else
      let previous := lowerNumber ready.1
      (some (previous.1,copy),previous.2)

private theorem useCopied_value (old : Nat) (copy : Copy) (cell : Cell) (entry : Nat) :
    (useCopied old copy cell entry).1 =
      if entry = 0 then
        some (copy.relocated.size,⟨copy.forwarding.setIfInBounds old (copy.relocated.size+1),
          copy.relocated.push cell,copy.owners.push old⟩)
      else some (entry-1,copy) := by
  have test : (BinaryArithmetic.isZero (BinaryNaturalView.encode entry).1).1 = true ↔ entry=0 := by
    simpa only [BinaryNaturalView.encode_value] using
      (BinaryArithmetic.isZero_spec (BinaryNaturalView.encode entry).1).1
  by_cases zero : entry = 0
  · rw [useCopied,charge_value,ite_eq_left (test.mpr zero),ite_eq_left zero]
    exact storeCopied_value old copy cell
  · have nonzero : 0 < BinaryArithmetic.value (BinaryNaturalView.encode entry).1 := by
      rw [BinaryNaturalView.encode_value]
      exact Nat.pos_of_ne_zero zero
    rw [useCopied,charge_value,ite_eq_right (fun yes => zero (test.mp yes)),ite_eq_right zero]
    simp only [lowerNumber_value _ nonzero,BinaryNaturalView.encode_value]

private def copyAddressCopied (heap : Array Cell) (old : Nat) (copy : Copy) :
    Measured (Nat × Copy) :=
  follow (scanCells heap old) fun cell =>
  follow (scanNumbers copy.forwarding old) fun entry =>
    useCopied old copy cell entry

private theorem copyAddressCopied_value (heap : Array Cell) (old : Nat) (copy : Copy) :
    (copyAddressCopied heap old copy).1 = copyAddress heap old copy := by
  simp only [copyAddressCopied,follow_value,scanCells_value,scanNumbers_value,useCopied_value,copyAddress]
  rfl

private def numberCopyBound (space : Nat) : Nat := BitRecordCopies.naturalBudget (space+1).size

private def cellCopyBound (space : Nat) : Nat := BitRecordCopies.cellBudget space.size

private theorem numberBank_fits (numbers : Array Nat) {space : Nat}
    (fits : ∀ {index item : Nat}, numbers[index]? = some item → item ≤ space+1) :
    ∀ item ∈ numbers.toList, (BitRecordCopies.natural item).2 ≤ numberCopyBound space := by
  intro item inList
  have member := Array.mem_toList_iff.mp inList
  obtain ⟨_,found⟩ := Array.mem_iff_getElem?.mp member
  exact BitRecordCopies.natural_work (Nat.size_le_size (fits found))

private theorem cellBank_fits (cells : Array Cell) {space : Nat} (fits : CellsFit space cells) :
    ∀ item ∈ cells.toList, (BitRecordCopies.cell item).2 ≤ cellCopyBound space := by
  intro item inList
  have member := Array.mem_toList_iff.mp inList
  obtain ⟨_,found⟩ := Array.mem_iff_getElem?.mp member
  exact BitRecordCopies.cell_work (fits found)

private def advanceWork (space : Nat) : Nat :=
  16*(space.size+1)^2+8*(space.size+1)+16*(space.size+1+1)^2

private theorem advanceNumber_work {number space : Nat} (fits : number ≤ space) :
    (advanceNumber number).2 ≤ advanceWork space := by
  let word := (BinaryNaturalView.encode number).1
  have width : word.length ≤ space.size := by
    simpa only [word,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using
      Nat.size_le_size fits
  have born := (BinaryNaturalView.encode_paid number).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size fits) 1) 2))
  have step := (BinaryArithmetic.increment_spec true word).2.2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right width 1))
  have newWidth := (BinaryArithmetic.increment_spec true word).2.1.trans
    (Nat.add_le_add_right width 1)
  have decoded := (BinaryNaturalView.decode_paid (BinaryArithmetic.increment true word).1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right newWidth 1) 2))
  change (BinaryNaturalView.encode number).2+(BinaryArithmetic.increment true word).2+
      (BinaryNaturalView.decode (BinaryArithmetic.increment true word).1).2 ≤ _
  unfold advanceWork
  omega

private def lowerWork (width : Nat) : Nat := 8*(width+1)+16*(width+1)^2

private theorem lowerNumber_work (word : BinaryArithmetic.Bits) {width : Nat} (fit : word.length ≤ width) :
    (lowerNumber word).2 ≤ lowerWork width := by
  have borrowed := (BinaryArithmetic.predCore_spec word).2.2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right fit 1))
  have shorter := (BinaryArithmetic.predCore_spec word).2.1.trans fit
  have decoded := (BinaryNaturalView.decode_paid (BinaryArithmetic.predCore word).1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right shorter 1) 2))
  exact Nat.add_le_add borrowed decoded

private def storeCopiedBudget (space : Nat) : Nat :=
  advanceWork space +
    (BitRecordSequences.snapshotBudget space (numberCopyBound space)+
      BitRecordSequences.indexBudget space+numberCopyBound space)+
    (BitRecordSequences.snapshotBudget space (cellCopyBound space)+cellCopyBound space+(space+1))+
    (BitRecordSequences.snapshotBudget space (numberCopyBound space)+numberCopyBound space+(space+1))

private theorem storeCopied_work {old space : Nat} (copy : Copy) {cell : Cell}
    (index : old ≤ space) (fit : copy.Bounded space) (cellFit : DispatchRelocation.CellRange (space+1) cell) :
    (storeCopied old copy cell).2 ≤ storeCopiedBudget space := by
  have reserve := fit.1.1
  have used : copy.relocated.size ≤ space := by omega
  have entryFit : (advanceNumber copy.relocated.size).1 ≤ space+1 := by
    rw [advanceNumber_value]
    omega
  have storage := numberBank_fits copy.forwarding
    (fun {i value} found => (fit.2.1 i value found).trans (Nat.le_succ space))
  have moved := cellBank_fits copy.relocated fit.2.2.1
  have kept := numberBank_fits copy.owners
    (fun found => (fit.2.2.2 found).le.trans (Nat.le_succ space))
  have forward := BitRecordSequences.replace_work BitRecordCopies.natural copy.forwarding
    (advanceNumber copy.relocated.size).1 BitRecordCopies.natural_value storage
    (BitRecordCopies.natural_work (Nat.size_le_size entryFit)) index fit.1.2.2.le
  have relocate := BitRecordSequences.append_work BitRecordCopies.cell copy.relocated cell
    BitRecordCopies.cell_value moved (BitRecordCopies.cell_work cellFit) used
  have owners := BitRecordSequences.append_work BitRecordCopies.natural copy.owners old
    BitRecordCopies.natural_value kept
    (BitRecordCopies.natural_work (Nat.size_le_size (index.trans (Nat.le_succ space))))
    (fit.1.2.1.le.trans used)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (advanceNumber_work used) forward) relocate) owners

private def useCopiedBudget (space : Nat) : Nat :=
  storeCopiedBudget space+lowerWork space.size+16*(space.size+1)^2+4*(space.size+1)+1

private theorem useCopied_work {old space entry : Nat} (copy : Copy) {cell : Cell}
    (index : old ≤ space) (fit : copy.Bounded space)
    (cellFit : DispatchRelocation.CellRange (space+1) cell) (entryFit : entry ≤ space) :
    (useCopied old copy cell entry).2 ≤ useCopiedBudget space := by
  let word := (BinaryNaturalView.encode entry).1
  have width : word.length ≤ space.size := by
    simpa only [word,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using
      Nat.size_le_size entryFit
  have encoding := (BinaryNaturalView.encode_paid entry).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size entryFit) 1) 2))
  have zero := (BinaryArithmetic.isZero_spec word).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right width 1))
  have lower := lowerNumber_work word width
  have fresh := storeCopied_work copy index fit cellFit
  change (charge ((BinaryNaturalView.encode entry).2+(BinaryArithmetic.isZero word).2+1)
    (if (BinaryArithmetic.isZero word).1 then storeCopied old copy cell else
      (some ((lowerNumber word).1,copy),(lowerNumber word).2))).2 ≤ _
  simp only [charge_work]
  split
  · unfold useCopiedBudget
    omega
  · unfold useCopiedBudget
    omega

private def scanCellBudget (space : Nat) : Nat :=
  BitRecordSequences.snapshotBudget space (cellCopyBound space)+BitRecordSequences.indexBudget space

private def scanNumberBudget (space : Nat) : Nat :=
  BitRecordSequences.snapshotBudget space (numberCopyBound space)+BitRecordSequences.indexBudget space

private def copiedAddressBudget (space : Nat) : Nat :=
  scanCellBudget space+(scanNumberBudget space+useCopiedBudget space)

private theorem copyAddressCopied_work {heap : Array Cell} {old space : Nat} {copy : Copy}
    (index : old ≤ space) (heapSize : heap.size ≤ space)
    (heapFit : CellsFit space heap) (fit : copy.Bounded space) :
    (copyAddressCopied heap old copy).2 ≤ copiedAddressBudget space := by
  unfold copyAddressCopied copiedAddressBudget
  have cellWork : (scanCells heap old).2 ≤ scanCellBudget space :=
    BitRecordSequences.lookup_work BitRecordCopies.cell heap BitRecordCopies.cell_value
      (cellBank_fits heap heapFit) index heapSize
  have numberWork : (scanNumbers copy.forwarding old).2 ≤ scanNumberBudget space :=
    BitRecordSequences.lookup_work BitRecordCopies.natural copy.forwarding BitRecordCopies.natural_value
      (numberBank_fits copy.forwarding (fun {i item} found =>
        (fit.2.1 i item found).trans (Nat.le_succ space))) index fit.1.2.2.le
  apply follow_work cellWork
  intro cell loaded
  apply follow_work numberWork
  intro entry resolved
  rw [scanCells_value] at loaded
  rw [scanNumbers_value] at resolved
  exact useCopied_work copy index fit (heapFit loaded) (fit.2.1 old entry resolved)

private def registerCopied (heap : Array Cell) (roots : Registers) (copy : Copy) :
    Measured (Registers × Copy) :=
  follow (copyAddressCopied heap roots.a copy) fun (a,first) =>
  follow (copyAddressCopied heap roots.b first) fun (b,second) =>
  follow (copyAddressCopied heap roots.c second) fun (c,third) =>
  follow (copyAddressCopied heap roots.d third) fun (d,last) =>
    (some (⟨a,b,c,d⟩,last),0)

private theorem registerCopied_value (heap : Array Cell) (roots : Registers) (copy : Copy) :
    (registerCopied heap roots copy).1 = copyRegisters heap roots copy := by
  simp only [registerCopied, follow_value, copyAddressCopied_value, copyRegisters]
  rfl

private theorem registerCopied_work {heap : Array Cell} {roots : Registers} {copy : Copy} {space : Nat}
    (heapSize : heap.size ≤ space) (heapFields : CellsFit space heap)
    (rootFit : DispatchRelocation.RegisterRange (space+1) roots) (copyFit : copy.Bounded space) :
    (registerCopied heap roots copy).2 ≤ 4*copiedAddressBudget space := by
  have aFit : roots.a ≤ space := Nat.le_of_lt_succ (rootFit .r0)
  have bFit : roots.b ≤ space := Nat.le_of_lt_succ (rootFit .r1)
  have cFit : roots.c ≤ space := Nat.le_of_lt_succ (rootFit .r2)
  have dFit : roots.d ≤ space := Nat.le_of_lt_succ (rootFit .r3)
  have pay (current : Copy) (fit : current.Bounded space) {old : Nat} (valid : old ≤ space) :=
    copyAddressCopied_work valid heapSize heapFields fit
  have keep {input output : Copy} {old new : Nat} (fit : input.Bounded space)
      (ok : (copyAddressCopied heap old input).1 = some (new,output)) :
      output.Bounded space :=
    (address_bounds heapSize heapFields fit ((copyAddressCopied_value heap old input) ▸ ok)).2
  rw [show 4*copiedAddressBudget space = copiedAddressBudget space+
    (copiedAddressBudget space+(copiedAddressBudget space+(copiedAddressBudget space+0))) by omega]
  unfold registerCopied
  apply follow_work (pay copy copyFit aFit)
  rintro ⟨a,first⟩ didA
  have firstFit := keep copyFit didA
  apply follow_work (pay first firstFit bFit)
  rintro ⟨b,second⟩ didB
  have secondFit := keep firstFit didB
  apply follow_work (pay second secondFit cFit)
  rintro ⟨c,third⟩ didC
  have thirdFit := keep secondFit didC
  apply follow_work (pay third thirdFit dFit)
  rintro ⟨d,last⟩ _
  exact Nat.le_refl 0

private def stackCopied {slots : Nat} (heap : Array Cell) :
    List (Frame slots) → List (Frame slots) → Copy → Measured (List (Frame slots) × Copy)
  | [], done, copy =>
    let reversed := BitRecordCopies.snapshot BitRecordCopies.frame done.reverse
    (some (reversed.1,copy),reversed.2+done.length)
  | frame::rest, done, copy => charge 1 <|
    follow (registerCopied heap frame.saved copy) fun updated =>
      let saved := BitRecordCopies.frame {frame with saved := updated.1}
      charge (saved.2+1) (stackCopied heap rest (saved.1::done) updated.2)

private theorem stackCopied_value {slots : Nat} (heap : Array Cell)
    (todo done : List (Frame slots)) (copy : Copy) :
    (stackCopied heap todo done copy).1 = copyStack heap todo done copy := by
  induction todo generalizing done copy with
  | nil =>
    simp only [stackCopied,copyStack,BitRecordCopies.snapshot_value _ _ BitRecordCopies.frame_value]
  | cons current rest ih =>
    simp only [stackCopied,charge_value,follow_value,registerCopied_value,copyStack,
      BitRecordCopies.frame_value]
    apply congrArg (Option.bind (copyRegisters heap current.saved copy))
    funext callback
    exact ih _ _

private def savedFrameBudget (space slots : Nat) : Nat :=
  BitRecordCopies.frameBudget (space+slots).size

private theorem savedFrame_work {slots space : Nat} (frame : Frame slots)
    (fits : DispatchRelocation.RegisterRange (space+1) frame.saved) :
    (BitRecordCopies.frame frame).2 ≤ savedFrameBudget space slots := by
  have wider : DispatchRelocation.RegisterRange (space+slots+1) frame.saved := by
    intro key
    exact (fits key).trans_le (by omega)
  exact BitRecordCopies.frame_work frame (Nat.le_add_left slots space) wider

private def savedStepBudget (space slots : Nat) : Nat :=
  4*copiedAddressBudget space+2*savedFrameBudget space slots+6

private theorem stackCopied_work {slots space : Nat} {heap : Array Cell}
    (heapSize : heap.size ≤ space) (heapFields : CellsFit space heap)
    (todo done : List (Frame slots)) (copy : Copy)
    (pending : ∀ f ∈ todo, DispatchRelocation.RegisterRange (space+1) f.saved)
    (copied : ∀ f ∈ done, DispatchRelocation.RegisterRange (space+1) f.saved)
    (copyFit : copy.Bounded space) :
    (stackCopied heap todo done copy).2 ≤
      savedStepBudget space slots*todo.length + (savedFrameBudget space slots+3)*done.length+1 := by
  induction todo generalizing done copy with
  | nil =>
    have charged := BitRecordCopies.snapshot_work (BitRecordCopies.frame (slots := slots)) done.reverse
      (fun frame member => savedFrame_work frame (copied frame (List.mem_reverse.mp member)))
    simp only [stackCopied,List.length_nil,Nat.mul_zero,Nat.zero_add]
    simp only [List.length_reverse] at charged
    rw [Nat.mul_comm done.length (savedFrameBudget space slots+2)] at charged
    simp only [Nat.add_mul] at charged ⊢
    omega
  | cons frame rest ih =>
    have current := pending frame List.mem_cons_self
    have remainder : ∀ f ∈ rest, DispatchRelocation.RegisterRange (space+1) f.saved :=
      fun f member => pending f (List.mem_cons_of_mem _ member)
    let remaining := savedStepBudget space slots*rest.length+
      (savedFrameBudget space slots+3)*(done.length+1)+1
    have followed : (follow (registerCopied heap frame.saved copy) fun updated =>
        let stored := BitRecordCopies.frame {frame with saved := updated.1}
        charge (stored.2+1) (stackCopied heap rest (stored.1::done) updated.2)).2 ≤
        4*copiedAddressBudget space+(remaining+savedFrameBudget space slots+1) := by
      apply follow_work (registerCopied_work heapSize heapFields current copyFit)
      rintro ⟨roots,next⟩ reached
      rw [registerCopied_value] at reached
      obtain ⟨fit,newState⟩ := registers_bounds heapSize heapFields copyFit reached
      let updated : Frame slots := {frame with saved := roots}
      have fee := savedFrame_work updated fit
      have members : ∀ f ∈ updated::done, DispatchRelocation.RegisterRange (space+1) f.saved := by
        intro f present
        rcases List.mem_cons.mp present with same | other
        · subst f
          exact fit
        · exact copied f other
      have tail : (stackCopied heap rest (updated::done) next).2 ≤ remaining :=
        ih (updated::done) next remainder members newState
      simp only [charge_work,BitRecordCopies.frame_value]
      change (stackCopied heap rest (updated::done) next).2+((BitRecordCopies.frame updated).2+1) ≤ _
      omega
    simp only [stackCopied,charge_work,List.length_cons]
    dsimp only [remaining] at followed
    rw [Nat.mul_add,Nat.mul_one] at followed ⊢
    unfold savedStepBudget at followed ⊢
    omega

private def closing (cursor count : Nat) : Bool × Nat :=
  let left := BinaryNaturalView.encode cursor
  let right := BinaryNaturalView.encode count
  let compared := BinaryArithmetic.compare left.1 right.1
  (compared.equal,left.2+right.2+compared.steps+1)

private theorem closing_value (cursor count : Nat) :
    (closing cursor count).1 = decide (cursor = count) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [closing,BinaryNaturalView.encode_value,decide_eq_true_eq] using
    (BinaryArithmetic.compare_spec (BinaryNaturalView.encode cursor).1 (BinaryNaturalView.encode count).1).2.1

private def closingWork (space : Nat) : Nat := 32*(space.size+1)^2+16*(space.size+1)+1

private theorem closing_work {cursor count space : Nat} (left : cursor ≤ space) (right : count ≤ space) :
    (closing cursor count).2 ≤ closingWork space := by
  have one := (BinaryNaturalView.encode_paid cursor).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size left) 1) 2))
  have two := (BinaryNaturalView.encode_paid count).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size right) 1) 2))
  have wordWidth :
      max (BinaryNaturalView.encode cursor).1.length (BinaryNaturalView.encode count).1.length ≤ space.size := by
    simp only [BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
    exact max_le (Nat.size_le_size left) (Nat.size_le_size right)
  have compared := (BinaryArithmetic.compare_spec
    (BinaryNaturalView.encode cursor).1 (BinaryNaturalView.encode count).1).2.2.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right wordWidth 1))
  unfold closing closingWork
  dsimp only
  omega

private def closePair (cursor a b : Nat) (copy : Copy) : Copy × Nat :=
  let written := BitRecordSequences.replace BitRecordCopies.cell copy.relocated cursor (.pair a b)
  ({copy with relocated := written.1},written.2)

private theorem closePair_value (cursor a b : Nat) (copy : Copy) :
    (closePair cursor a b copy).1 = writePair cursor a b copy := by
  simp only [closePair,writePair,BitRecordSequences.replace_value _ _ _ _ BitRecordCopies.cell_value]

private def closePairWork (space : Nat) : Nat := scanCellBudget space+cellCopyBound space

private theorem closePair_work {cursor a b space : Nat} (copy : Copy)
    (fits : copy.Bounded space) (index : cursor ≤ space) (left : a ≤ space) (right : b ≤ space) :
    (closePair cursor a b copy).2 ≤ closePairWork space := by
  have remaining := fits.1.1
  have extent : copy.relocated.size ≤ space := by omega
  have fieldFit : DispatchRelocation.CellRange (space+1) (.pair a b) :=
    ⟨Nat.lt_succ_of_le left,Nat.lt_succ_of_le right⟩
  exact BitRecordSequences.replace_work BitRecordCopies.cell copy.relocated (.pair a b)
    BitRecordCopies.cell_value (cellBank_fits copy.relocated fits.2.2.1) (BitRecordCopies.cell_work fieldFit)
    index extent

private def completeCopied (heap : Array Cell) : Nat → Nat → Copy → Measured Copy
  | 0, cursor, copy =>
    let checked := closing cursor copy.relocated.size
    (if checked.1 then some copy else none,checked.2)
  | fuel+1, cursor, copy =>
    let current := scanCells copy.relocated cursor
    charge (current.2+1) <|
      match current.1 with
      | none => (some copy,0)
      | some (.pair a b) =>
        follow (copyAddressCopied heap a copy) fun left =>
        follow (copyAddressCopied heap b left.2) fun right =>
          let written := closePair cursor left.1 right.1 right.2
          let next := advanceNumber cursor
          charge (written.2+next.2) (completeCopied heap fuel next.1 written.1)
      | some .nil | some (.flag _) =>
        let next := advanceNumber cursor
        charge next.2 (completeCopied heap fuel next.1 copy)

private theorem completeCopied_value (heap : Array Cell) (fuel cursor : Nat) (copy : Copy) :
    (completeCopied heap fuel cursor copy).1 = complete heap fuel cursor copy := by
  induction fuel generalizing cursor copy with
  | zero => simp only [completeCopied,complete,closing_value,decide_eq_true_eq]
  | succ fuel ih =>
    cases found : copy.relocated[cursor]? with
    | none => simp only [completeCopied,charge_value,scanCells_value,complete,found]; rfl
    | some item =>
      cases item with
      | nil | flag =>
        simp only [completeCopied,charge_value,scanCells_value,complete,found,advanceNumber_value,ih]
      | pair a b =>
        simp only [completeCopied,charge_value,scanCells_value,complete,found,
          follow_value,copyAddressCopied_value,advanceNumber_value,closePair_value]
        apply congrArg (Option.bind (copyAddress heap a copy))
        funext ⟨left,first⟩
        apply congrArg (Option.bind (copyAddress heap b first))
        funext ⟨right,second⟩
        exact ih _ _

private def copyCellStepWork (space : Nat) : Nat :=
  scanCellBudget space+1+(copiedAddressBudget space+(copiedAddressBudget space+
    (closePairWork space+advanceWork space)))

private theorem completeCopied_work {heap : Array Cell} {space : Nat}
    (heapSize : heap.size ≤ space) (heapFields : CellsFit space heap)
    (fuel cursor : Nat) (copy : Copy) (room : cursor+fuel ≤ space) (fits : copy.Bounded space) :
    (completeCopied heap fuel cursor copy).2 ≤ fuel*copyCellStepWork space+closingWork space := by
  have size (candidate : Copy) (bounds : candidate.Bounded space) : candidate.relocated.size ≤ space := by
    have reserve := bounds.1.1
    omega
  induction fuel generalizing cursor copy with
  | zero =>
    simp only [completeCopied,Nat.zero_mul,Nat.zero_add]
    exact closing_work (by omega : cursor ≤ space) (size copy fits)
  | succ fuel ih =>
    let later := fuel*copyCellStepWork space+closingWork space
    have index : cursor ≤ space := by omega
    have next : cursor+1+fuel ≤ space := by omega
    have read : (scanCells copy.relocated cursor).2 ≤ scanCellBudget space :=
      BitRecordSequences.lookup_work BitRecordCopies.cell copy.relocated BitRecordCopies.cell_value
        (cellBank_fits copy.relocated fits.2.2.1) index (size copy fits)
    have advanced := advanceNumber_work index
    have tail (rest : Copy) (valid : rest.Bounded space) :
        (completeCopied heap fuel (cursor+1) rest).2 ≤ later :=
      ih (cursor+1) rest next valid
    have keep {before after : Copy} {old new : Nat} (limits : before.Bounded space)
        (ok : (copyAddressCopied heap old before).1 = some (new,after)) :=
      address_bounds heapSize heapFields limits ((copyAddressCopied_value heap old before) ▸ ok)
    rw [Nat.succ_mul]
    cases found : copy.relocated[cursor]? with
    | none =>
      simp only [completeCopied,charge_work,scanCells_value,found,Nat.zero_add]
      unfold copyCellStepWork
      omega
    | some item =>
      cases item with
      | nil | flag =>
        have rest := tail copy fits
        simp only [completeCopied,charge_work,scanCells_value,found,advanceNumber_value]
        dsimp only [later] at rest
        unfold copyCellStepWork at rest ⊢
        omega
      | pair a b =>
        obtain ⟨leftBound,rightBound⟩ := fits.2.2.1 found
        have nested : (follow (copyAddressCopied heap a copy) fun left =>
          follow (copyAddressCopied heap b left.2) fun right =>
            let written := closePair cursor left.1 right.1 right.2
            let next := advanceNumber cursor
            charge (written.2+next.2) (completeCopied heap fuel next.1 written.1)).2 ≤
              copiedAddressBudget space+(copiedAddressBudget space+
                (closePairWork space+advanceWork space+later)) := by
          apply follow_work (copyAddressCopied_work (Nat.le_of_lt_succ leftBound) heapSize heapFields fits)
          rintro ⟨left,first⟩ foundA
          obtain ⟨leftFit,firstFit⟩ := keep fits foundA
          apply follow_work (copyAddressCopied_work (Nat.le_of_lt_succ rightBound) heapSize heapFields firstFit)
          rintro ⟨right,second⟩ foundB
          obtain ⟨rightFit,secondFit⟩ := keep firstFit foundB
          have written := closePair_work second secondFit index leftFit rightFit
          have paid := tail (writePair cursor left right second) (writePair_bounds secondFit leftFit rightFit)
          simp only [charge_work,advanceNumber_value,closePair_value]
          change (completeCopied heap fuel (cursor+1) (writePair cursor left right second)).2 +
            ((closePair cursor left right second).2+(advanceNumber cursor).2) ≤ _
          omega
        simp only [completeCopied,charge_work,scanCells_value,found]
        dsimp only [later] at nested
        unfold copyCellStepWork at nested ⊢
        omega

private def allocateCopied (capacity : Nat) : Measured Copy :=
  let count := BinaryNaturalView.encode capacity
  let initialized := BitRecordAllocation.fill (0 : Nat) capacity count.1
  (initialized.1.map (fun entries => ⟨entries.toArray,#[],#[]⟩),count.2+initialized.2)

private theorem allocateCopied_value (capacity : Nat) :
    (allocateCopied capacity).1 = some (startedCopy capacity) := by
  simp only [allocateCopied,BinaryNaturalView.encode_bits,
    (BitRecordAllocation.array_initialize (0 : Nat) capacity).1,Option.map_some,
    Array.toArray_toList,startedCopy]

private def initializationWork (space : Nat) : Nat :=
  16*(space.size+1)^2+BitIndexedRecords.scanBound space space.size

private theorem allocateCopied_work (capacity : Nat) :
    (allocateCopied capacity).2 ≤ initializationWork capacity := by
  simpa only [allocateCopied,initializationWork,BinaryNaturalView.encode_bits] using
    Nat.add_le_add (BinaryNaturalView.encode_paid capacity) (BitRecordAllocation.array_initialize (0 : Nat) capacity).2

def collectCopied {slots : Nat} (state : State slots) : Option (Payload slots) × Nat :=
  follow (allocateCopied state.heap.size) fun initial =>
  follow (registerCopied state.heap state.registers initial) fun (roots,first) =>
  follow (stackCopied state.heap state.stack [] first) fun (frames,second) =>
  follow (completeCopied state.heap state.heap.size 0 second) fun last =>
    (some ⟨last.relocated,roots,frames,last.owners⟩,1)

theorem collectCopied_value {slots : Nat} (state : State slots) :
    (collectCopied state).1 = collect state := by
  simp only [collectCopied,follow_value,allocateCopied_value,registerCopied_value,stackCopied_value,
    completeCopied_value,collect,startedCopy,Option.bind_some]
  rfl

def collectCopiedBudget (space frames slots : Nat) : Nat :=
  initializationWork space+(4*copiedAddressBudget space+
    (savedStepBudget space slots*frames+1+(space*copyCellStepWork space+closingWork space+1)))

theorem collectCopied_work {slots : Nat} (state : State slots)
    (roots : DispatchRelocation.RegisterRange (state.heap.size+1) state.registers)
    (stack : ∀ frame ∈ state.stack, DispatchRelocation.RegisterRange (state.heap.size+1) frame.saved)
    (fields : ∀ {index : Nat} {cell : Cell}, state.heap[index]? = some cell →
      DispatchRelocation.CellRange (state.heap.size+1) cell) :
    (collectCopied state).2 ≤ collectCopiedBudget state.heap.size state.stack.length slots := by
  unfold collectCopied collectCopiedBudget
  apply follow_work (allocateCopied_work state.heap.size)
  intro initial seen
  rw [allocateCopied_value] at seen
  have initialEq := Option.some.inj seen
  subst initial
  have startFit := startedCopy_bounded state.heap.size
  have heapFit : CellsFit state.heap.size state.heap := fields
  apply follow_work (registerCopied_work le_rfl heapFit roots startFit)
  rintro ⟨registers,first⟩ didRoots
  rw [registerCopied_value] at didRoots
  have firstFit := (registers_bounds le_rfl heapFit startFit didRoots).2
  have noFrames : ∀ frame ∈ ([] : List (Frame slots)),
      DispatchRelocation.RegisterRange (state.heap.size+1) frame.saved :=
    fun _ member => False.elim (List.not_mem_nil member)
  have stackFee : (stackCopied state.heap state.stack [] first).2 ≤
      savedStepBudget state.heap.size slots*state.stack.length+1 := by
    simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero] using
      stackCopied_work le_rfl heapFit state.stack [] first stack noFrames firstFit
  apply follow_work stackFee
  rintro ⟨frames,second⟩ didStack
  rw [stackCopied_value] at didStack
  have secondFit := (stack_bounds le_rfl heapFit firstFit noFrames didStack).2
  apply follow_work (completeCopied_work le_rfl heapFit state.heap.size 0 second (Nat.zero_add _).le secondFit)
  intro last _
  exact Nat.le_refl 1


/-- Polynomial bookkeeping for copied collector records, including the forwarding
entry's successor and the saved frame's control word. -/
def copiedCollectorBudget {R : Type*} [Semiring R] (space frames width forwardingWidth savedWidth : R) : R :=
  let natural := fun w : R => 32*(w+1)^2
  let snapshots := fun fee : R => space*(fee+2)+1
  let cell := 2*natural width+3
  let entry := natural forwardingWidth
  let frame := natural savedWidth+(4*natural savedWidth+4)+2
  let scan := (space+1)*(12*(width+1)+4)
  let indexed := 16*(width+1)^2+scan
  let cellRead := snapshots cell+indexed
  let entryRead := snapshots entry+indexed
  let forward := 16*(width+1)^2+8*(width+1)+16*(width+1+1)^2
  let stored := forward+(snapshots entry+indexed+entry)+
    (snapshots cell+cell+(space+1))+(snapshots entry+entry+(space+1))
  let pred := 8*(width+1)+16*(width+1)^2
  let address := cellRead+(entryRead+(stored+pred+16*(width+1)^2+4*(width+1)+1))
  let closing := 32*(width+1)^2+16*(width+1)+1
  let step := cellRead+1+(address+(address+((cellRead+cell)+forward)))
  let initialization := 16*(width+1)^2+scan
  initialization+(4*address+((4*address+2*frame+6)*frames+1+(space*step+closing+1)))

theorem collectCopiedBudget_eq (space frames slots : Nat) :
    collectCopiedBudget space frames slots =
      copiedCollectorBudget space frames space.size (space+1).size (space+slots).size := rfl

theorem copiedCollectorBudget_mono {space frames width forward saved large deep bits next control : Nat}
    (extent : space ≤ large) (stack : frames ≤ deep) (ordinary : width ≤ bits)
    (successor : forward ≤ next) (continuation : saved ≤ control) :
    copiedCollectorBudget space frames width forward saved ≤
      copiedCollectorBudget large deep bits next control := by
  unfold copiedCollectorBudget
  dsimp only
  gcongr

theorem copiedCollectorBudget_eval (space frames width forward saved : Polynomial Nat) (n : Nat) :
    (copiedCollectorBudget space frames width forward saved).eval n =
      copiedCollectorBudget (space.eval n) (frames.eval n) (width.eval n) (forward.eval n) (saved.eval n) := by
  simp [copiedCollectorBudget]

theorem collectCopiedBudget_le {space frames slots heap stack : Nat}
    (extent : space ≤ heap) (depth : frames ≤ stack) :
    collectCopiedBudget space frames slots ≤
      copiedCollectorBudget heap stack heap (heap+1) (heap+slots) := by
  have word (n : Nat) : n.size ≤ n := Nat.size_le.mpr n.lt_two_pow_self
  rw [collectCopiedBudget_eq]
  exact copiedCollectorBudget_mono extent depth ((word space).trans extent)
    ((word (space+1)).trans (Nat.add_le_add_right extent 1))
    ((word (space+slots)).trans (Nat.add_le_add_right extent slots))

end DirectedFlowCutGap.CheckedCompactDispatch
