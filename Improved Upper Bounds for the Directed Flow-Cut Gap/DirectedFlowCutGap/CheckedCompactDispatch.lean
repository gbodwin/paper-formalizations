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

end DirectedFlowCutGap.CheckedCompactDispatch
