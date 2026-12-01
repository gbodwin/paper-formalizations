import DirectedFlowCutGap.DispatchRelocation

/-! The collector proposes a heap and an address map. A linear scan checks
the proposal against the old heap. A failed proposal leaves that state intact. -/
namespace DirectedFlowCutGap.CheckedCompactionLayout

open DispatchCore DispatchRelocation

deriving instance DecidableEq for DispatchCore.Register
deriving instance DecidableEq for DispatchCore.Registers
deriving instance DecidableEq for DispatchCore.Cell
deriving instance DecidableEq for DispatchCore.Frame

structure Payload (slots : Nat) where
  heap : Array Cell
  registers : Registers
  stack : List (Frame slots)
  owners : Array Nat

def Payload.state {slots : Nat} (payload : Payload slots) (old : State slots) : State slots :=
  {old with heap := payload.heap, registers := payload.registers, stack := payload.stack}

def Payload.address {slots : Nat} (payload : Payload slots) (i : Nat) : Nat :=
  (payload.owners[i]?).getD 0

private def checkRegisters (limit : Nat) (r : Registers) : Bool :=
  decide (r.a < limit ∧ r.b < limit ∧ r.c < limit ∧ r.d < limit)

private theorem registerRange_of_check {limit : Nat} {r : Registers}
    (h : checkRegisters limit r = true) : RegisterRange limit r := by
  have fields := of_decide_eq_true h
  intro key
  cases key
  · exact fields.1
  · exact fields.2.1
  · exact fields.2.2.1
  · exact fields.2.2.2

private def checkFrames {slots : Nat} (limit : Nat) (address : Nat → Nat) :
    List (Frame slots) → List (Frame slots) → Bool
  | [], [] => true
  | frame :: rest, old :: remaining =>
    decide (mapFrame address frame = old) &&
      (checkRegisters limit frame.saved && checkFrames limit address rest remaining)
  | _, _ => false

private theorem mappedFrames_of_check {slots limit : Nat} {address : Nat → Nat}
    {reached original : List (Frame slots)} (h : checkFrames limit address reached original = true) :
    reached.map (mapFrame address) = original ∧
      ∀ frame ∈ reached, RegisterRange limit frame.saved := by
  induction reached generalizing original with
  | nil =>
    cases original
    · exact ⟨rfl, fun frame mem => False.elim (List.not_mem_nil mem)⟩
    · contradiction
  | cons frame rest ih =>
    cases original with
    | nil => contradiction
    | cons old remaining =>
      simp only [checkFrames, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨same, roots, tail⟩ := h
      obtain ⟨tailsEqual,tailsBounded⟩ := ih tail
      refine ⟨by simp only [List.map_cons, same, tailsEqual], ?_⟩
      intro observed member
      rcases List.mem_cons.mp member with equal | there
      · subst observed
        exact registerRange_of_check roots
      · exact tailsBounded observed there

private def checkCellRange (limit : Nat) : Cell → Bool
  | .pair a b => decide (a < limit ∧ b < limit)
  | _ => true

private theorem cellRange_of_check {limit : Nat} {cell : Cell}
    (h : checkCellRange limit cell = true) : CellRange limit cell := by
  cases cell with
  | nil | flag => trivial
  | pair a b =>
    change a < limit ∧ b < limit
    exact of_decide_eq_true h

private def checkBelow (accept : Nat → Bool) : Nat → Bool
  | 0 => true
  | next + 1 => accept next && checkBelow accept next

private theorem checkBelow_sound {accept : Nat → Bool} {count : Nat}
    (h : checkBelow accept count = true) {i : Nat} (inside : i < count) : accept i = true := by
  induction count with
  | zero => omega
  | succ count ih =>
    simp only [checkBelow, Bool.and_eq_true] at h
    by_cases last : i = count
    · subst i
      exact h.1
    · exact ih h.2 (by omega)

private def checkCell {slots : Nat} (proposal : Payload slots) (old : State slots) (i : Nat) : Bool :=
  match proposal.heap[i]? with
  | none => false
  | some cell =>
    checkCellRange proposal.heap.size cell &&
      decide (old.heap[proposal.address i]? = some (mapCell proposal.address cell))

def Payload.check {slots : Nat} (proposal : Payload slots) (old : State slots) : Bool :=
  checkRegisters proposal.heap.size proposal.registers &&
    (decide (mapRegisters proposal.address proposal.registers = old.registers) &&
      (checkFrames proposal.heap.size proposal.address proposal.stack old.stack &&
        checkBelow (checkCell proposal old) proposal.heap.size))

theorem Payload.check_sound {slots : Nat} {proposal : Payload slots} {old : State slots}
    (h : proposal.check old = true) : Renames proposal.address (proposal.state old) old := by
  simp only [Payload.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨bounded, registers, frames, heap⟩ := h
  obtain ⟨records, boundedRecords⟩ := mappedFrames_of_check frames
  have atCell {i : Nat} {item : Cell} (found : proposal.heap[i]? = some item) :
      CellRange proposal.heap.size item ∧
        old.heap[proposal.address i]? = some (mapCell proposal.address item) := by
    obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp found
    have checked := checkBelow_sound heap inside
    simp only [checkCell, found, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨cellRange_of_check checked.1,checked.2⟩
  exact ⟨registerRange_of_check bounded,boundedRecords,(atCell · |>.1),registers,records,rfl,rfl,
    (atCell · |>.2)⟩

def prepare {slots : Nat} (propose : State slots → Option (Payload slots)) (old : State slots) :
    State slots :=
  match propose old with
  | none => old
  | some payload => if payload.check old then payload.state old else old

theorem prepare_preserves {slots : Nat} (propose : State slots → Option (Payload slots))
    {address : Nat → Nat} {old original : State slots} (h : Renames address old original) :
    ∃ f, Renames f (prepare propose old) original := by
  cases found : propose old with
  | none =>
    rw [prepare, found]
    exact ⟨address,h⟩
  | some payload =>
    cases checked : payload.check old with
    | false =>
      simp only [prepare, found, checked, Bool.false_eq_true, ite_false]
      exact ⟨address,h⟩
    | true =>
      simp only [prepare, found, checked, ite_true]
      exact ⟨address ∘ payload.address, (payload.check_sound checked).trans h⟩

def drive {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots)) :
    Nat → State slots → List Event → Nat → Run slots
  | 0, state, previous, elapsed => ⟨state,.fuel,previous,elapsed⟩
  | fuel+1, state, previous, elapsed =>
    match step program (prepare (propose elapsed) state) with
    | .finished reason state => ⟨state,reason,previous,elapsed⟩
    | .advanced state event =>
      let previous := match event with | some item => item :: previous | none => previous
      drive program propose fuel state previous (elapsed+1)

theorem drive_matches {slots : Nat} (program : Fin slots → Instruction slots)
    (propose : Nat → State slots → Option (Payload slots)) (fuel : Nat)
    {address : Nat → Nat} {small large : State slots} (related : Renames address small large)
    (previous : List Event) (elapsed : Nat) :
    let a := drive program propose fuel small previous elapsed
    let b := DispatchCore.drive program fuel large previous elapsed
    a.reason = b.reason ∧ a.ticks = b.ticks ∧ a.eventsReversed = b.eventsReversed ∧
      ∃ f, Renames f a.state b.state := by
  induction fuel generalizing address small large previous elapsed with
  | zero => exact ⟨rfl,rfl,rfl,address,related⟩
  | succ fuel ih =>
    obtain ⟨_, ready⟩ := prepare_preserves (propose elapsed) related
    have action := step_matches program ready
    cases left : step program (prepare (propose elapsed) small) with
    | finished reason observed =>
      cases right : step program large with
      | finished reason' reference =>
        rw [left,right] at action
        obtain ⟨matched,f,result⟩ := action
        simp only [drive, DispatchCore.drive, left, right]
        exact ⟨matched,True.intro,True.intro,f,result⟩
      | advanced reference emitted =>
        rw [left,right] at action
        exact False.elim action
    | advanced observed emitted =>
      cases right : step program large with
      | finished reason reference =>
        rw [left,right] at action
        exact False.elim action
      | advanced reference emitted' =>
        rw [left,right] at action
        obtain ⟨matched,_,result⟩ := action
        simp only [drive, DispatchCore.drive, left, right]
        subst emitted'
        exact ih result _ _

/-! Count the register tests, saved-frame visits and cell visits in the
validator. Both scans stop at their first failing test. -/

private def measuredFrames {slots : Nat} (limit : Nat) (address : Nat → Nat) :
    List (Frame slots) → List (Frame slots) → Bool × Nat
  | [], [] => (true,1)
  | frame::rest, old::remaining =>
    if decide (mapFrame address frame = old) && checkRegisters limit frame.saved then
      let tail := measuredFrames limit address rest remaining
      (tail.1,tail.2+1)
    else (false,1)
  | _, _ => (false,1)

private theorem measuredFrames_value {slots : Nat} (limit : Nat) (address : Nat → Nat)
    (reached old : List (Frame slots)) :
    (measuredFrames limit address reached old).1 = checkFrames limit address reached old := by
  induction reached generalizing old with
  | nil => cases old <;> rfl
  | cons frame rest ih =>
    cases old with
    | nil => rfl
    | cons prior remaining =>
      cases saved : decide (mapFrame address frame = prior) <;>
        cases roots : checkRegisters limit frame.saved <;>
        simp [measuredFrames, checkFrames, saved, roots, ih]

private theorem measuredFrames_work {slots : Nat} (limit : Nat) (address : Nat → Nat)
    (reached old : List (Frame slots)) :
    (measuredFrames limit address reached old).2 ≤ reached.length+1 := by
  induction reached generalizing old with
  | nil => cases old <;> exact Nat.le_refl 1
  | cons frame rest ih =>
    cases old with
    | nil => exact Nat.le_add_left 1 _
    | cons prior remaining =>
      unfold measuredFrames
      split
      · exact Nat.succ_le_succ (ih remaining)
      · exact Nat.le_add_left 1 _

private def measuredBelow (accept : Nat → Bool) : Nat → Bool × Nat
  | 0 => (true,1)
  | next+1 =>
    if accept next then
      let tail := measuredBelow accept next
      (tail.1,tail.2+1)
    else (false,1)

private theorem measuredBelow_value (accept : Nat → Bool) (count : Nat) :
    (measuredBelow accept count).1 = checkBelow accept count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    cases accepted : accept count <;> simp [measuredBelow, checkBelow, accepted, ih]

private theorem measuredBelow_work (accept : Nat → Bool) (count : Nat) :
    (measuredBelow accept count).2 ≤ count+1 := by
  induction count with
  | zero => exact Nat.le_refl 1
  | succ count ih =>
    unfold measuredBelow
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_add_left 1 _

def Payload.measuredCheck {slots : Nat} (proposal : Payload slots) (old : State slots) :
    Bool × Nat :=
  if checkRegisters proposal.heap.size proposal.registers &&
      decide (mapRegisters proposal.address proposal.registers = old.registers) then
    let frames := measuredFrames proposal.heap.size proposal.address proposal.stack old.stack
    if frames.1 then
      let cells := measuredBelow (checkCell proposal old) proposal.heap.size
      (cells.1,2+frames.2+cells.2)
    else (false,2+frames.2)
  else (false,2)

theorem Payload.measuredCheck_value {slots : Nat} (proposal : Payload slots) (old : State slots) :
    (proposal.measuredCheck old).1 = proposal.check old := by
  have frames := measuredFrames_value proposal.heap.size proposal.address proposal.stack old.stack
  have cells := measuredBelow_value (checkCell proposal old) proposal.heap.size
  cases roots : checkRegisters proposal.heap.size proposal.registers <;>
    cases aligned : decide (mapRegisters proposal.address proposal.registers = old.registers) <;>
    simp only [Payload.measuredCheck, Payload.check, roots, aligned, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ite_false, ite_true, Bool.and_false]
  rw [frames]
  cases checked : checkFrames proposal.heap.size proposal.address proposal.stack old.stack <;>
    simp [cells]

theorem Payload.measuredCheck_work {slots : Nat} (proposal : Payload slots) (old : State slots) :
    (proposal.measuredCheck old).2 ≤ proposal.heap.size+proposal.stack.length+4 := by
  have frames := measuredFrames_work proposal.heap.size proposal.address proposal.stack old.stack
  have cells := measuredBelow_work (checkCell proposal old) proposal.heap.size
  unfold Payload.measuredCheck
  split
  · dsimp only
    split <;> dsimp only <;> omega
  · omega

end DirectedFlowCutGap.CheckedCompactionLayout
