import DirectedFlowCutGap.BitRecordSequences
import DirectedFlowCutGap.BitIndexedRecords
import DirectedFlowCutGap.BinaryNaturalView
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

/-! The same validator with binary natural comparisons and binary-indexed
owner and heap reads. Scans carry their charge when a guard rejects. -/

private def compareNatural (a b : Nat) : BinaryArithmetic.Comparison :=
  let left := BinaryNaturalView.encode a
  let right := BinaryNaturalView.encode b
  let compared := BinaryArithmetic.compare left.1 right.1
  {compared with steps := left.2+right.2+compared.steps}

def lessNatural (a b : Nat) : Bool × Nat :=
  let compared := compareNatural a b
  (compared.less,compared.steps)

private def equalNatural (a b : Nat) : Bool × Nat :=
  let compared := compareNatural a b
  (compared.equal,compared.steps)

theorem lessNatural_value (a b : Nat) :
    (lessNatural a b).1 = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [lessNatural,compareNatural,decide_eq_true_eq,BinaryNaturalView.encode_value] using
    (BinaryArithmetic.compare_spec (BinaryNaturalView.encode a).1 (BinaryNaturalView.encode b).1).1

private theorem equalNatural_value (a b : Nat) :
    (equalNatural a b).1 = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [equalNatural,compareNatural,decide_eq_true_eq,BinaryNaturalView.encode_value] using
    (BinaryArithmetic.compare_spec (BinaryNaturalView.encode a).1 (BinaryNaturalView.encode b).1).2.1

def comparisonWork (width : Nat) : Nat := 32*(width+1)^2+16*(width+1)

private theorem compareNatural_work {a b width : Nat} (left : a.size ≤ width) (right : b.size ≤ width) :
    (compareNatural a b).steps ≤ comparisonWork width := by
  have leftWork := (BinaryNaturalView.encode_paid a).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right left 1) 2))
  have rightWork := (BinaryNaturalView.encode_paid b).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right right 1) 2))
  have bits : max (BinaryNaturalView.encode a).1.length (BinaryNaturalView.encode b).1.length ≤ width := by
    simpa only [BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using max_le left right
  have comparison :=
    (BinaryArithmetic.compare_spec (BinaryNaturalView.encode a).1 (BinaryNaturalView.encode b).1).2.2.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right bits 1))
  unfold compareNatural comparisonWork
  dsimp only
  omega

private def addCharge (cost : Nat) (action : Bool × Nat) : Bool × Nat :=
  (action.1,cost+action.2)

private def thenCheck (guard : Bool × Nat) (next : Unit → Bool × Nat) : Bool × Nat :=
  if guard.1 then addCharge (guard.2+1) (next ()) else (false,guard.2+1)

private theorem thenCheck_value (guard : Bool × Nat) (next : Unit → Bool × Nat) :
    (thenCheck guard next).1 = (guard.1 && (next ()).1) := by
  cases seen : guard.1 <;> simp only [thenCheck, seen, Bool.false_eq_true, ite_false, ite_true,
    Bool.false_and, Bool.true_and,addCharge]

private theorem thenCheck_work (guard : Bool × Nat) (next : Unit → Bool × Nat)
    {first rest : Nat} (paid : guard.2 ≤ first) (later : (next ()).2 ≤ rest) :
    (thenCheck guard next).2 ≤ first+rest+1 := by
  cases seen : guard.1 <;> simp only [thenCheck,seen,Bool.false_eq_true,ite_false,ite_true,addCharge] <;> omega

private def reserveRoots (limit : Nat) (r : Registers) : Bool × Nat :=
  thenCheck (lessNatural r.a limit) fun _ =>
  thenCheck (lessNatural r.b limit) fun _ =>
  thenCheck (lessNatural r.c limit) fun _ =>
    lessNatural r.d limit

private theorem reserveRoots_value (limit : Nat) (r : Registers) :
    (reserveRoots limit r).1 = checkRegisters limit r := by
  simp only [reserveRoots, thenCheck_value, lessNatural_value, checkRegisters, Bool.decide_and]

private def sameRoots (left right : Registers) : Bool × Nat :=
  thenCheck (equalNatural left.a right.a) fun _ =>
  thenCheck (equalNatural left.b right.b) fun _ =>
  thenCheck (equalNatural left.c right.c) fun _ =>
    equalNatural left.d right.d

private theorem sameRoots_value (left right : Registers) :
    (sameRoots left right).1 = decide (left = right) := by
  cases left
  cases right
  simp only [sameRoots,thenCheck_value,equalNatural_value,Registers.mk.injEq,Bool.decide_and]

private def indexed {A : Type} (records : Array A) (i : Nat) : Option A × Nat :=
  let address := BinaryNaturalView.encode i
  let result := BitIndexedRecords.read records.toList address.1
  (result.1,address.2+result.2)

private theorem indexed_value {A : Type} (records : Array A) (i : Nat) :
    (indexed records i).1 = records[i]? := by
  simp only [indexed,BitIndexedRecords.array_read,BinaryNaturalView.encode_value]

private def ownerAt {slots : Nat} (proposal : Payload slots) (i : Nat) : Nat × Nat :=
  let selected := indexed proposal.owners i
  (selected.1.getD 0,selected.2+1)

private theorem ownerAt_value {slots : Nat} (proposal : Payload slots) (i : Nat) :
    (ownerAt proposal i).1 = proposal.address i := by
  simp only [ownerAt,indexed_value,Payload.address]

private def mapRoots {slots : Nat} (proposal : Payload slots) (r : Registers) : Registers × Nat :=
  let a := ownerAt proposal r.a
  let b := ownerAt proposal r.b
  let c := ownerAt proposal r.c
  let d := ownerAt proposal r.d
  (⟨a.1,b.1,c.1,d.1⟩,a.2+b.2+c.2+d.2+4)

private theorem mapRoots_value {slots : Nat} (proposal : Payload slots) (r : Registers) :
    (mapRoots proposal r).1 = mapRegisters proposal.address r := by
  simp only [mapRoots,ownerAt_value,mapRegisters]

private def matchingRoots {slots : Nat} (proposal : Payload slots) (r original : Registers) : Bool × Nat :=
  let translated := mapRoots proposal r
  addCharge translated.2 (sameRoots translated.1 original)

private theorem matchingRoots_value {slots : Nat} (proposal : Payload slots) (r original : Registers) :
    (matchingRoots proposal r original).1 = decide (mapRegisters proposal.address r = original) := by
  simp only [matchingRoots,addCharge,sameRoots_value,mapRoots_value]

private def matchingFrame {slots : Nat} (proposal : Payload slots)
    (r original : Frame slots) : Bool × Nat :=
  thenCheck (equalNatural r.continuation.val original.continuation.val) fun _ =>
  thenCheck (decide (r.destination = original.destination),1) fun _ =>
    matchingRoots proposal r.saved original.saved

private theorem matchingFrame_value {slots : Nat} (proposal : Payload slots) (r original : Frame slots) :
    (matchingFrame proposal r original).1 = decide (mapFrame proposal.address r = original) := by
  cases r
  cases original
  simp only [matchingFrame,thenCheck_value,equalNatural_value,matchingRoots_value,mapFrame,
    Frame.mk.injEq,Fin.val_inj,Bool.decide_and]

private def scanFrames {slots : Nat} (proposal : Payload slots) :
    List (Frame slots) → List (Frame slots) → Bool × Nat
  | [], [] => (true,1)
  | frame::rest, original::remaining =>
    thenCheck (matchingFrame proposal frame original) fun _ =>
    thenCheck (reserveRoots proposal.heap.size frame.saved) fun _ =>
      scanFrames proposal rest remaining
  | _, _ => (false,1)

private theorem scanFrames_value {slots : Nat} (proposal : Payload slots)
    (current old : List (Frame slots)) :
    (scanFrames proposal current old).1 = checkFrames proposal.heap.size proposal.address current old := by
  induction current generalizing old with
  | nil => cases old <;> rfl
  | cons frame rest ih =>
    cases old with
    | nil => rfl
    | cons previous remaining =>
      simp only [scanFrames,checkFrames,thenCheck_value,matchingFrame_value,reserveRoots_value,ih]

private def cellFits (limit : Nat) : Cell → Bool × Nat
  | .pair a b => thenCheck (lessNatural a limit) fun _ => lessNatural b limit
  | _ => (true,1)

private theorem cellFits_value (limit : Nat) (cell : Cell) :
    (cellFits limit cell).1 = checkCellRange limit cell := by
  cases cell with
  | nil | flag => rfl
  | pair a b => simp only [cellFits,thenCheck_value,lessNatural_value,checkCellRange,Bool.decide_and]

private def mapPairFields {slots : Nat} (proposal : Payload slots) : Cell → Cell × Nat
  | .pair a b =>
    let left := ownerAt proposal a
    let right := ownerAt proposal b
    (.pair left.1 right.1,left.2+right.2+1)
  | cell => (cell,1)

private theorem mapPairFields_value {slots : Nat} (proposal : Payload slots) (cell : Cell) :
    (mapPairFields proposal cell).1 = mapCell proposal.address cell := by
  cases cell with
  | nil | flag => rfl
  | pair a b => simp only [mapPairFields,mapCell,ownerAt_value]

private def sameCell : Cell → Cell → Bool × Nat
  | .nil, .nil => (true,1)
  | .flag a, .flag b => (decide (a=b),1)
  | .pair a b, .pair x y => thenCheck (equalNatural a x) fun _ => equalNatural b y
  | _, _ => (false,1)

private theorem sameCell_value (a b : Cell) : (sameCell a b).1 = decide (a=b) := by
  cases a <;> cases b <;>
    simp only [sameCell,thenCheck_value,equalNatural_value, Cell.flag.injEq, Cell.pair.injEq, Bool.decide_and,
      decide_true,decide_false,reduceCtorEq]

private def matchLocatedCell {slots : Nat} (proposal : Payload slots) (old : State slots)
    (index : Nat) (cell : Cell) : Bool × Nat :=
  let owner := ownerAt proposal index
  let previous := indexed old.heap owner.1
  addCharge (owner.2+previous.2+1) <|
    match previous.1 with
    | none => (false,0)
    | some actual =>
      let restored := mapPairFields proposal cell
      addCharge restored.2 (sameCell actual restored.1)

private theorem matchLocatedCell_value {slots : Nat} (proposal : Payload slots) (old : State slots)
    (index : Nat) (cell : Cell) :
    (matchLocatedCell proposal old index cell).1 =
      decide (old.heap[proposal.address index]? = some (mapCell proposal.address cell)) := by
  cases didRead : old.heap[proposal.address index]? with
  | none => simp only [matchLocatedCell,addCharge,indexed_value,ownerAt_value,didRead,reduceCtorEq,decide_false]
  | some previous =>
    simp only [matchLocatedCell,addCharge,indexed_value,ownerAt_value,didRead,mapPairFields_value,
      sameCell_value,Option.some.injEq]

private def checkCellBits {slots : Nat} (proposal : Payload slots) (old : State slots)
    (index : Nat) : Bool × Nat :=
  let current := indexed proposal.heap index
  addCharge (current.2+1) <|
    match current.1 with
    | none => (false,0)
    | some cell => thenCheck (cellFits proposal.heap.size cell) fun _ =>
      matchLocatedCell proposal old index cell

private theorem checkCellBits_value {slots : Nat} (proposal : Payload slots) (old : State slots) (index : Nat) :
    (checkCellBits proposal old index).1 = checkCell proposal old index := by
  cases found : proposal.heap[index]? with
  | none => simp only [checkCellBits,addCharge,indexed_value,found,checkCell]
  | some cell => simp only [checkCellBits,addCharge,indexed_value,found,checkCell,thenCheck_value,
      cellFits_value,matchLocatedCell_value]

private def previousIndex (count : Nat) : Nat × Nat :=
  let encoded := BinaryNaturalView.encode count
  let lowered := BinaryArithmetic.predCore encoded.1
  let decoded := BinaryNaturalView.decode lowered.1
  (decoded.1,encoded.2+lowered.2+decoded.2)

private theorem previousIndex_value (count : Nat) : (previousIndex (count+1)).1 = count := by
  let word := (BinaryNaturalView.encode (count+1)).1
  have positive : 0 < BinaryArithmetic.value word := by
    change 0 < BinaryArithmetic.value (BinaryNaturalView.encode (count+1)).1
    rw [BinaryNaturalView.encode_value]
    exact Nat.zero_lt_succ count
  have predecessor := (BinaryArithmetic.predCore_spec word).1 positive
  change BinaryArithmetic.value (BinaryArithmetic.predCore word).1+1 =
    BinaryArithmetic.value (BinaryNaturalView.encode (count+1)).1 at predecessor
  rw [BinaryNaturalView.encode_value] at predecessor
  change (BinaryNaturalView.decode (BinaryArithmetic.predCore word).1).1 = count
  rw [BinaryNaturalView.decode_value]
  omega

private def checkedCells (accept : Nat → Bool × Nat) : Nat → Bool × Nat
  | 0 => (true,1)
  | remaining+1 =>
    let index := previousIndex (remaining+1)
    addCharge index.2 (thenCheck (accept index.1) fun _ => checkedCells accept remaining)

private theorem checkedCells_value (accept : Nat → Bool × Nat) (count : Nat) :
    (checkedCells accept count).1 = checkBelow (fun i => (accept i).1) count := by
  induction count with
  | zero => rfl
  | succ remaining ih =>
    simp only [checkedCells,addCharge,previousIndex_value,thenCheck_value,checkBelow,ih]

def Payload.checkBits {slots : Nat} (proposal : Payload slots) (old : State slots) : Bool × Nat :=
  thenCheck (reserveRoots proposal.heap.size proposal.registers) fun _ =>
  thenCheck (matchingRoots proposal proposal.registers old.registers) fun _ =>
  thenCheck (scanFrames proposal proposal.stack old.stack) fun _ =>
    checkedCells (checkCellBits proposal old) proposal.heap.size

theorem Payload.checkBits_value {slots : Nat} (proposal : Payload slots) (old : State slots) :
    (proposal.checkBits old).1 = proposal.check old := by
  simp only [Payload.checkBits, Payload.check, thenCheck_value, reserveRoots_value, matchingRoots_value,
    scanFrames_value, checkedCells_value, checkCellBits_value]


private def indexWork (space : Nat) : Nat :=
  16*(space.size+1)^2+BitIndexedRecords.scanBound space space.size

private def rootTestWork (space : Nat) : Nat := 4*comparisonWork space.size+3

private def rootMatchWork (space : Nat) : Nat :=
  4*(indexWork space+1)+4+rootTestWork space

private def frameWork (space : Nat) : Nat :=
  comparisonWork space.size+rootMatchWork space+rootTestWork space+4

private def OwnerRange {slots : Nat} (space : Nat) (proposal : Payload slots) : Prop :=
  ∀ {i result : Nat}, proposal.owners[i]? = some result → result ≤ space

private def CellFields {slots : Nat} (space : Nat) (state : State slots) : Prop :=
  ∀ {i : Nat} {c : Cell}, state.heap[i]? = some c → CellRange (space+1) c

private theorem limitCompare {a b space : Nat} (left : a ≤ space) (right : b ≤ space) :
    (compareNatural a b).steps ≤ comparisonWork space.size :=
  compareNatural_work (Nat.size_le_size left) (Nat.size_le_size right)

theorem lessNatural_work {a b space : Nat} (left : a ≤ space) (right : b ≤ space) :
    (lessNatural a b).2 ≤ comparisonWork space.size :=
  limitCompare left right

private theorem indexed_work {A : Type} (records : Array A) {i space : Nat}
    (range : i ≤ space) (extent : records.size ≤ space) :
    (indexed records i).2 ≤ indexWork space := by
  have encoded := (BinaryNaturalView.encode_paid i).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size range) 1) 2))
  have found := (BitIndexedRecords.natural_read records range).2.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right extent 1))
  unfold indexed indexWork
  simpa only [BinaryNaturalView.encode_bits,BitIndexedRecords.scanBound] using Nat.add_le_add encoded found

private theorem reserveRoots_work {limit space : Nat} {r : Registers}
    (bound : limit ≤ space) (fits : RegisterRange (space+1) r) :
    (reserveRoots limit r).2 ≤ rootTestWork space := by
  have a := limitCompare (Nat.le_of_lt_succ (fits .r0)) bound
  have b := limitCompare (Nat.le_of_lt_succ (fits .r1)) bound
  have c := limitCompare (Nat.le_of_lt_succ (fits .r2)) bound
  have d := limitCompare (Nat.le_of_lt_succ (fits .r3)) bound
  unfold reserveRoots
  refine Nat.le_trans (thenCheck_work _ _ a (thenCheck_work _ _ b (thenCheck_work _ _ c d))) ?_
  unfold rootTestWork
  omega

private theorem sameRoots_work {space : Nat} {left right : Registers}
    (l : RegisterRange (space+1) left) (r : RegisterRange (space+1) right) :
    (sameRoots left right).2 ≤ rootTestWork space := by
  have a := limitCompare (Nat.le_of_lt_succ (l .r0)) (Nat.le_of_lt_succ (r .r0))
  have b := limitCompare (Nat.le_of_lt_succ (l .r1)) (Nat.le_of_lt_succ (r .r1))
  have c := limitCompare (Nat.le_of_lt_succ (l .r2)) (Nat.le_of_lt_succ (r .r2))
  have d := limitCompare (Nat.le_of_lt_succ (l .r3)) (Nat.le_of_lt_succ (r .r3))
  unfold sameRoots
  refine Nat.le_trans (thenCheck_work _ _ a (thenCheck_work _ _ b (thenCheck_work _ _ c d))) ?_
  unfold rootTestWork
  omega

private theorem ownerAt_work {slots space : Nat} (proposal : Payload slots) {i : Nat}
    (range : i ≤ space) (table : proposal.owners.size ≤ space) :
    (ownerAt proposal i).2 ≤ indexWork space+1 :=
  Nat.add_le_add_right (indexed_work proposal.owners range table) 1

private theorem ownerAt_bound {slots space : Nat} {proposal : Payload slots}
    (owners : OwnerRange space proposal) (i : Nat) : (ownerAt proposal i).1 ≤ space := by
  unfold ownerAt
  simp only [indexed_value]
  cases found : proposal.owners[i]? with
  | none => exact Nat.zero_le _
  | some result => exact owners found

private theorem mapRoots_work {slots space : Nat} (proposal : Payload slots) {r : Registers}
    (table : proposal.owners.size ≤ space) (fit : RegisterRange (space+1) r) :
    (mapRoots proposal r).2 ≤ 4*(indexWork space+1)+4 := by
  have a := ownerAt_work proposal (Nat.le_of_lt_succ (fit .r0)) table
  have b := ownerAt_work proposal (Nat.le_of_lt_succ (fit .r1)) table
  have c := ownerAt_work proposal (Nat.le_of_lt_succ (fit .r2)) table
  have d := ownerAt_work proposal (Nat.le_of_lt_succ (fit .r3)) table
  simp only [Registers.get] at a b c d
  unfold mapRoots
  dsimp only
  omega

private theorem mapRoots_bound {slots space : Nat} {proposal : Payload slots}
    (owners : OwnerRange space proposal) (r : Registers) :
    RegisterRange (space+1) (mapRoots proposal r).1 := by
  intro key
  cases key with
  | r0 => exact Nat.lt_succ_of_le (ownerAt_bound owners r.a)
  | r1 => exact Nat.lt_succ_of_le (ownerAt_bound owners r.b)
  | r2 => exact Nat.lt_succ_of_le (ownerAt_bound owners r.c)
  | r3 => exact Nat.lt_succ_of_le (ownerAt_bound owners r.d)

private theorem matchingRoots_work {slots space : Nat} (proposal : Payload slots)
    {r original : Registers} (table : proposal.owners.size ≤ space)
    (owners : OwnerRange space proposal)
    (reached : RegisterRange (space+1) r) (old : RegisterRange (space+1) original) :
    (matchingRoots proposal r original).2 ≤ rootMatchWork space :=
  Nat.add_le_add (mapRoots_work proposal table reached) (sameRoots_work (mapRoots_bound owners r) old)

private theorem matchingFrame_work {slots space : Nat} (proposal : Payload slots) {r old : Frame slots}
    (slotFit : slots ≤ space) (table : proposal.owners.size ≤ space) (owners : OwnerRange space proposal)
    (reached : RegisterRange (space+1) r.saved)
    (original : RegisterRange (space+1) old.saved) :
    (matchingFrame proposal r old).2 ≤ comparisonWork space.size+rootMatchWork space+3 := by
  have control := limitCompare (r.continuation.isLt.le.trans slotFit) (old.continuation.isLt.le.trans slotFit)
  have registers := matchingRoots_work proposal table owners reached original
  unfold matchingFrame
  exact (thenCheck_work _ _ control (thenCheck_work _ _ (Nat.le_refl 1) registers)).trans (by omega)

private theorem scanFrames_work {slots space : Nat} (proposal : Payload slots)
    (current old : List (Frame slots))
    (slotFit : slots ≤ space) (table : proposal.owners.size ≤ space)
    (owners : OwnerRange space proposal) (heap : proposal.heap.size ≤ space)
    (newFit : ∀ f ∈ current, RegisterRange (space+1) f.saved)
    (oldFit : ∀ f ∈ old, RegisterRange (space+1) f.saved) :
    (scanFrames proposal current old).2 ≤ current.length*(frameWork space+1)+1 := by
  induction current generalizing old with
  | nil => cases old <;> simp only [scanFrames,List.length_nil,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
  | cons frame rest ih =>
    cases old with
    | nil =>
      change 1 ≤ (rest.length+1)*(frameWork space+1)+1
      omega
    | cons previous remaining =>
      have currentFit := newFit frame List.mem_cons_self
      have priorFit := oldFit previous List.mem_cons_self
      have tail := ih remaining
        (fun f m => newFit f (List.mem_cons_of_mem _ m))
        (fun f m => oldFit f (List.mem_cons_of_mem _ m))
      have localTest := reserveRoots_work heap currentFit
      have matched := matchingFrame_work proposal slotFit table owners currentFit priorFit
      simp only [scanFrames,List.length_cons,Nat.succ_mul]
      have paid := thenCheck_work _
        (fun _ => thenCheck (reserveRoots proposal.heap.size frame.saved)
          (fun _ => scanFrames proposal rest remaining)) matched
        (thenCheck_work _ (fun _ => scanFrames proposal rest remaining) localTest tail)
      exact paid.trans (by unfold frameWork; omega)


private def checkPairWork (space : Nat) : Nat := 2*comparisonWork space.size+1

private def mapPairWork (space : Nat) : Nat := 2*(indexWork space+1)+1

private def locateCellWork (space : Nat) : Nat :=
  (indexWork space+1)+indexWork space+1+(mapPairWork space+checkPairWork space)

private def cellTestWork (space : Nat) : Nat :=
  indexWork space+1+(checkPairWork space+locateCellWork space+1)

private theorem cellFits_work {limit space : Nat} {cell : Cell}
    (limitFit : limit ≤ space) (fit : CellRange (space+1) cell) :
    (cellFits limit cell).2 ≤ checkPairWork space := by
  cases cell with
  | nil | flag => exact Nat.le_add_left _ _
  | pair a b =>
    have left := limitCompare (Nat.le_of_lt_succ fit.1) limitFit
    have right := limitCompare (Nat.le_of_lt_succ fit.2) limitFit
    have bill := thenCheck_work (lessNatural a limit) (fun _ => lessNatural b limit) left right
    exact bill.trans (by unfold checkPairWork; omega)

private theorem mapPairFields_work {slots space : Nat} (proposal : Payload slots)
    (table : proposal.owners.size ≤ space) {cell : Cell} (fit : CellRange (space+1) cell) :
    (mapPairFields proposal cell).2 ≤ mapPairWork space := by
  cases cell with
  | nil | flag => exact Nat.le_add_left _ _
  | pair a b =>
    have left := ownerAt_work proposal (Nat.le_of_lt_succ fit.1) table
    have right := ownerAt_work proposal (Nat.le_of_lt_succ fit.2) table
    simp only [mapPairFields,mapPairWork]
    omega

private theorem mapPairFields_bound {slots space : Nat} {proposal : Payload slots}
    (owners : OwnerRange space proposal) (cell : Cell) :
    CellRange (space+1) (mapPairFields proposal cell).1 := by
  cases cell with
  | nil | flag => trivial
  | pair a b => exact ⟨Nat.lt_succ_of_le (ownerAt_bound owners a),
      Nat.lt_succ_of_le (ownerAt_bound owners b)⟩

private theorem sameCell_work {space : Nat} {a b : Cell}
    (left : CellRange (space+1) a) (right : CellRange (space+1) b) :
    (sameCell a b).2 ≤ checkPairWork space := by
  cases a <;> cases b <;> try exact Nat.le_add_left _ _
  case pair.pair a b x y =>
    have first := limitCompare (Nat.le_of_lt_succ left.1) (Nat.le_of_lt_succ right.1)
    have second := limitCompare (Nat.le_of_lt_succ left.2) (Nat.le_of_lt_succ right.2)
    have paid := thenCheck_work (equalNatural a x) (fun _ => equalNatural b y) first second
    exact paid.trans (by unfold checkPairWork; omega)

private theorem matchLocatedCell_work {slots space : Nat} (proposal : Payload slots) (old : State slots)
    {i : Nat} {cell : Cell} (range : i ≤ space) (table : proposal.owners.size ≤ space)
    (owners : OwnerRange space proposal) (heap : old.heap.size ≤ space)
    (oldFields : CellFields space old) (newCell : CellRange (space+1) cell) :
    (matchLocatedCell proposal old i cell).2 ≤ locateCellWork space := by
  have addressed := ownerAt_bound owners i
  have ownerPaid := ownerAt_work proposal range table
  have readPaid := indexed_work old.heap addressed heap
  cases found : (indexed old.heap (ownerAt proposal i).1).1 with
  | none =>
    simp only [matchLocatedCell,found,addCharge,Nat.add_zero,locateCellWork]
    omega
  | some actual =>
    have fit : CellRange (space+1) actual := oldFields ((indexed_value old.heap (ownerAt proposal i).1) ▸ found)
    have mapped := mapPairFields_work proposal table newCell
    have compare := sameCell_work fit (mapPairFields_bound owners cell)
    simp only [matchLocatedCell,found,addCharge,locateCellWork]
    omega

private theorem checkCellBits_work {slots space : Nat} (proposal : Payload slots) (old : State slots)
    {i : Nat} (range : i ≤ space) (table : proposal.owners.size ≤ space)
    (owners : OwnerRange space proposal) (before : old.heap.size ≤ space)
    (after : proposal.heap.size ≤ space) (oldFields : CellFields space old)
    (newFields : CellFields space (proposal.state old)) :
    (checkCellBits proposal old i).2 ≤ cellTestWork space := by
  have searched := indexed_work proposal.heap range after
  cases found : (indexed proposal.heap i).1 with
  | none =>
    simp only [checkCellBits,found,addCharge,Nat.add_zero,cellTestWork]
    omega
  | some cell =>
    have present := (indexed_value proposal.heap i) ▸ found
    have fits : CellRange (space+1) cell := newFields present
    have assessed := cellFits_work after fits
    have linked := matchLocatedCell_work proposal old range table owners before oldFields fits
    have checked := thenCheck_work (cellFits proposal.heap.size cell)
      (fun _ => matchLocatedCell proposal old i cell) assessed linked
    simp only [checkCellBits,found,addCharge,cellTestWork]
    omega

private def previousIndexWork (space : Nat) : Nat :=
  32*(space.size+1)^2+8*(space.size+1)

private theorem previousIndex_work {count space : Nat} (fit : count ≤ space) :
    (previousIndex count).2 ≤ previousIndexWork space := by
  let word := (BinaryNaturalView.encode count).1
  have sizeFit := Nat.size_le_size fit
  have width : word.length ≤ space.size := by
    simpa only [word,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len] using sizeFit
  have shorter := (BinaryArithmetic.predCore_spec word).2.1.trans width
  have encode := (BinaryNaturalView.encode_paid count).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sizeFit 1) 2))
  have borrow := (BinaryArithmetic.predCore_spec word).2.2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right width 1))
  have decode := (BinaryNaturalView.decode_paid (BinaryArithmetic.predCore word).1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right shorter 1) 2))
  change (BinaryNaturalView.encode count).2+(BinaryArithmetic.predCore word).2+
    (BinaryNaturalView.decode (BinaryArithmetic.predCore word).1).2 ≤ _
  unfold previousIndexWork
  omega

private theorem checkedCells_work (accept : Nat → Bool × Nat) (count line space : Nat)
    (fits : count ≤ space) (row : ∀ i < count, (accept i).2 ≤ line) :
    (checkedCells accept count).2 ≤ count*(previousIndexWork space+line+1)+1 := by
  induction count with
  | zero => simp only [checkedCells,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
  | succ next ih =>
    have rest := ih ((Nat.le_succ next).trans fits)
      (fun i hi => row i (hi.trans (Nat.lt_succ_self next)))
    have paid := thenCheck_work (accept next) (fun _ => checkedCells accept next)
      (row next (Nat.lt_succ_self next)) rest
    have index := previousIndex_work fits
    simp only [checkedCells,addCharge,previousIndex_value,Nat.succ_mul]
    omega

/-- Explicit width and array extents for a validator call. -/
structure BitValidationFits {slots : Nat} (space : Nat) (proposal : Payload slots) (old : State slots) : Prop where
  slotsFit : slots ≤ space
  prior : old.heap.size ≤ space
  next : proposal.heap.size ≤ space
  table : proposal.owners.size ≤ space
  ownerEntries : ∀ {i output : Nat}, proposal.owners[i]? = some output → output ≤ space
  oldRegisters : RegisterRange (space+1) old.registers
  newRegisters : RegisterRange (space+1) proposal.registers
  oldFrames : ∀ frame ∈ old.stack, RegisterRange (space+1) frame.saved
  newFrames : ∀ frame ∈ proposal.stack, RegisterRange (space+1) frame.saved
  oldCells : ∀ {i : Nat} {c : Cell}, old.heap[i]? = some c → CellRange (space+1) c
  newCells : ∀ {i : Nat} {c : Cell}, proposal.heap[i]? = some c → CellRange (space+1) c

def payloadCheckBitWork (space frames : Nat) : Nat :=
  rootTestWork space+rootMatchWork space+(frames*(frameWork space+1)+1)+
    (space*(previousIndexWork space+cellTestWork space+1)+1)+3

theorem payloadCheckBitWork_frames_mono (space : Nat) {before after : Nat} (fit : before ≤ after) :
    payloadCheckBitWork space before ≤ payloadCheckBitWork space after := by
  unfold payloadCheckBitWork
  gcongr

theorem Payload.checkBits_work {slots space : Nat} {proposal : Payload slots}
    {old : State slots} (inputs : BitValidationFits space proposal old) :
    (proposal.checkBits old).2 ≤ payloadCheckBitWork space proposal.stack.length := by
  have keep := reserveRoots_work inputs.next inputs.newRegisters
  have same := matchingRoots_work proposal inputs.table inputs.ownerEntries
    inputs.newRegisters inputs.oldRegisters
  have frames := scanFrames_work proposal proposal.stack old.stack inputs.slotsFit inputs.table
    inputs.ownerEntries inputs.next inputs.newFrames inputs.oldFrames
  have budget (i : Nat) (range : i < proposal.heap.size) :
      (checkCellBits proposal old i).2 ≤ cellTestWork space :=
    checkCellBits_work proposal old (range.le.trans inputs.next)
      inputs.table inputs.ownerEntries inputs.prior inputs.next inputs.oldCells inputs.newCells
  have cells := (checkedCells_work (checkCellBits proposal old) proposal.heap.size
    (cellTestWork space) space inputs.next budget).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ inputs.next) 1)
  unfold Payload.checkBits
  refine (thenCheck_work _ _ keep (thenCheck_work _ _ same (thenCheck_work _ _ frames cells))).trans ?_
  unfold payloadCheckBitWork
  omega

def validationBudget {R : Type*} [Semiring R] (space frames width : R) : R :=
  let comparisons := 32*(width+1)^2+16*(width+1)
  let lookup := 16*(width+1)^2+(space+1)*(12*(width+1)+4)
  let testRoots := 4*comparisons+3
  let matchRoots := 4*(lookup+1)+4+testRoots
  let frame := comparisons+matchRoots+testRoots+4
  let pairCheck := 2*comparisons+1
  let pairMap := 2*(lookup+1)+1
  let locate := (lookup+1)+lookup+1+(pairMap+pairCheck)
  let testCell := lookup+1+(pairCheck+locate+1)
  let descend := 32*(width+1)^2+8*(width+1)
  testRoots+matchRoots+(frames*(frame+1)+1)+(space*(descend+testCell+1)+1)+3

theorem payloadCheckBitWork_eq (space frames : Nat) :
    payloadCheckBitWork space frames = validationBudget space frames space.size := rfl

theorem validationBudget_mono {a b frames other width wide : Nat}
    (extent : a ≤ b) (stack : frames ≤ other) (bits : width ≤ wide) :
    validationBudget a frames width ≤ validationBudget b other wide := by
  unfold validationBudget
  dsimp only
  gcongr

theorem validationBudget_eval (space frames width : Polynomial Nat) (n : Nat) :
    (validationBudget space frames width).eval n =
      validationBudget (space.eval n) (frames.eval n) (width.eval n) := by
  simp [validationBudget]

/-! Copy the encoded records used by each actual owner and heap read.
The comparison, cell order and short-circuit guards are shared with the
binary validator. -/

private def copiedOwnerRead (records : Array Nat) (index : Nat) : Option Nat × Nat :=
  BitRecordSequences.lookup BitRecordCopies.natural records index

private theorem copiedOwnerRead_value (records : Array Nat) (index : Nat) :
    (copiedOwnerRead records index).1 = records[index]? :=
  BitRecordSequences.lookup_value _ _ _ BitRecordCopies.natural_value

private def copiedCellRead (records : Array Cell) (index : Nat) : Option Cell × Nat :=
  BitRecordSequences.lookup BitRecordCopies.cell records index

private theorem copiedCellRead_value (records : Array Cell) (index : Nat) :
    (copiedCellRead records index).1 = records[index]? :=
  BitRecordSequences.lookup_value _ _ _ BitRecordCopies.cell_value

private def copiedOwnerAt {slots : Nat} (proposal : Payload slots) (i : Nat) : Nat × Nat :=
  let selected := copiedOwnerRead proposal.owners i
  (selected.1.getD 0,selected.2+1)

private theorem copiedOwnerAt_value {slots : Nat} (proposal : Payload slots) (i : Nat) :
    (copiedOwnerAt proposal i).1 = proposal.address i := by
  simp only [copiedOwnerAt,copiedOwnerRead_value,Payload.address]

private def copiedMapRoots {slots : Nat} (proposal : Payload slots) (r : Registers) : Registers × Nat :=
  let a := copiedOwnerAt proposal r.a
  let b := copiedOwnerAt proposal r.b
  let c := copiedOwnerAt proposal r.c
  let d := copiedOwnerAt proposal r.d
  (⟨a.1,b.1,c.1,d.1⟩,a.2+b.2+c.2+d.2+4)

private theorem copiedMapRoots_value {slots : Nat} (proposal : Payload slots) (r : Registers) :
    (copiedMapRoots proposal r).1 = mapRegisters proposal.address r := by
  simp only [copiedMapRoots,copiedOwnerAt_value,mapRegisters]

private def copiedMatchRoots {slots : Nat} (proposal : Payload slots) (r original : Registers) : Bool × Nat :=
  let translated := copiedMapRoots proposal r
  addCharge translated.2 (sameRoots translated.1 original)

private theorem copiedMatchRoots_value {slots : Nat} (proposal : Payload slots) (r original : Registers) :
    (copiedMatchRoots proposal r original).1 = decide (mapRegisters proposal.address r = original) := by
  simp only [copiedMatchRoots,addCharge,sameRoots_value,copiedMapRoots_value]

private def copiedMatchFrame {slots : Nat} (proposal : Payload slots)
    (r original : Frame slots) : Bool × Nat :=
  thenCheck (equalNatural r.continuation.val original.continuation.val) fun _ =>
  thenCheck (decide (r.destination = original.destination),1) fun _ =>
    copiedMatchRoots proposal r.saved original.saved

private theorem copiedMatchFrame_value {slots : Nat} (proposal : Payload slots) (r original : Frame slots) :
    (copiedMatchFrame proposal r original).1 = decide (mapFrame proposal.address r = original) := by
  cases r
  cases original
  simp only [copiedMatchFrame,thenCheck_value,equalNatural_value,copiedMatchRoots_value,mapFrame,
    Frame.mk.injEq,Fin.val_inj,Bool.decide_and]

private def scanCopiedFrames {slots : Nat} (proposal : Payload slots) :
    List (Frame slots) → List (Frame slots) → Bool × Nat
  | [], [] => (true,1)
  | frame::rest, previous::remaining =>
    let current := BitRecordCopies.frame frame
    let old := BitRecordCopies.frame previous
    addCharge (current.2+old.2) <|
      thenCheck (copiedMatchFrame proposal current.1 old.1) fun _ =>
      thenCheck (reserveRoots proposal.heap.size current.1.saved) fun _ =>
        scanCopiedFrames proposal rest remaining
  | _, _ => (false,1)

private theorem scanCopiedFrames_value {slots : Nat} (proposal : Payload slots)
    (current old : List (Frame slots)) :
    (scanCopiedFrames proposal current old).1 = checkFrames proposal.heap.size proposal.address current old := by
  induction current generalizing old with
  | nil => cases old <;> rfl
  | cons frame rest ih =>
    cases old with
    | nil => rfl
    | cons previous remaining =>
      simp only [scanCopiedFrames,checkFrames,addCharge,BitRecordCopies.frame_value,thenCheck_value,
        copiedMatchFrame_value,reserveRoots_value,ih]

private def copiedPairFields {slots : Nat} (proposal : Payload slots) : Cell → Cell × Nat
  | .pair a b =>
    let left := copiedOwnerAt proposal a
    let right := copiedOwnerAt proposal b
    (.pair left.1 right.1,left.2+right.2+1)
  | cell => (cell,1)

private theorem copiedPairFields_value {slots : Nat} (proposal : Payload slots) (cell : Cell) :
    (copiedPairFields proposal cell).1 = mapCell proposal.address cell := by
  cases cell with
  | nil | flag => rfl
  | pair a b => simp only [copiedPairFields,mapCell,copiedOwnerAt_value]

private def copiedLocateCell {slots : Nat} (proposal : Payload slots) (old : State slots)
    (index : Nat) (cell : Cell) : Bool × Nat :=
  let owner := copiedOwnerAt proposal index
  let previous := copiedCellRead old.heap owner.1
  addCharge (owner.2+previous.2+1) <|
    match previous.1 with
    | none => (false,0)
    | some actual =>
      let restored := copiedPairFields proposal cell
      addCharge restored.2 (sameCell actual restored.1)

private theorem copiedLocateCell_value {slots : Nat} (proposal : Payload slots) (old : State slots)
    (index : Nat) (cell : Cell) :
    (copiedLocateCell proposal old index cell).1 =
      decide (old.heap[proposal.address index]? = some (mapCell proposal.address cell)) := by
  cases didRead : old.heap[proposal.address index]? with
  | none => simp only [copiedLocateCell,addCharge,copiedCellRead_value,copiedOwnerAt_value,didRead,reduceCtorEq,decide_false]
  | some previous =>
    simp only [copiedLocateCell,addCharge,copiedCellRead_value,copiedOwnerAt_value,didRead,copiedPairFields_value,
      sameCell_value,Option.some.injEq]

private def copiedCheckCell {slots : Nat} (proposal : Payload slots) (old : State slots)
    (index : Nat) : Bool × Nat :=
  let current := copiedCellRead proposal.heap index
  addCharge (current.2+1) <|
    match current.1 with
    | none => (false,0)
    | some cell => thenCheck (cellFits proposal.heap.size cell) fun _ =>
      copiedLocateCell proposal old index cell

private theorem copiedCheckCell_value {slots : Nat} (proposal : Payload slots) (old : State slots) (index : Nat) :
    (copiedCheckCell proposal old index).1 = checkCell proposal old index := by
  cases found : proposal.heap[index]? with
  | none => simp only [copiedCheckCell,addCharge,copiedCellRead_value,found,checkCell]
  | some cell => simp only [copiedCheckCell,addCharge,copiedCellRead_value,found,checkCell,thenCheck_value,
      cellFits_value,copiedLocateCell_value]

def Payload.checkCopied {slots : Nat} (proposal : Payload slots) (old : State slots) : Bool × Nat :=
  let reached := BitRecordCopies.registers proposal.registers
  addCharge reached.2 <|
    thenCheck (reserveRoots proposal.heap.size reached.1) fun _ =>
    let original := BitRecordCopies.registers old.registers
    addCharge original.2 <|
      thenCheck (copiedMatchRoots proposal reached.1 original.1) fun _ =>
      thenCheck (scanCopiedFrames proposal proposal.stack old.stack) fun _ =>
        checkedCells (copiedCheckCell proposal old) proposal.heap.size

theorem Payload.checkCopied_value {slots : Nat} (proposal : Payload slots) (old : State slots) :
    (proposal.checkCopied old).1 = proposal.check old := by
  simp only [Payload.checkCopied,Payload.check,addCharge,BitRecordCopies.registers_value,thenCheck_value,
    reserveRoots_value,copiedMatchRoots_value,scanCopiedFrames_value,checkedCells_value,copiedCheckCell_value]

private def copiedOwnerReadWork (space : Nat) : Nat :=
  BitRecordSequences.snapshotBudget space (BitRecordCopies.naturalBudget space.size)+
    BitRecordSequences.indexBudget space

private def copiedCellReadWork (space : Nat) : Nat :=
  BitRecordSequences.snapshotBudget space (BitRecordCopies.cellBudget space.size)+
    BitRecordSequences.indexBudget space

private def copiedRootMatchWork (space : Nat) : Nat :=
  4*(copiedOwnerReadWork space+1)+4+rootTestWork space

private def copiedFrameTestWork (space : Nat) : Nat :=
  2*BitRecordCopies.frameBudget space.size+
    (comparisonWork space.size+copiedRootMatchWork space+rootTestWork space+4)

private theorem copiedOwnerAt_work {slots space : Nat} (proposal : Payload slots) {i : Nat}
    (range : i ≤ space) (table : proposal.owners.size ≤ space) (owners : OwnerRange space proposal) :
    (copiedOwnerAt proposal i).2 ≤ copiedOwnerReadWork space+1 := by
  have each : ∀ item ∈ proposal.owners.toList,
      (BitRecordCopies.natural item).2 ≤ BitRecordCopies.naturalBudget space.size := by
    intro item member
    obtain ⟨_,read⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp member)
    exact BitRecordCopies.natural_work (Nat.size_le_size (owners read))
  exact Nat.add_le_add_right
    (BitRecordSequences.lookup_work BitRecordCopies.natural proposal.owners
      BitRecordCopies.natural_value each range table) 1

private theorem copiedCellRead_work (records : Array Cell) {i space : Nat}
    (range : i ≤ space) (extent : records.size ≤ space)
    (fields : ∀ {index : Nat} {cell : Cell}, records[index]? = some cell → CellRange (space+1) cell) :
    (copiedCellRead records i).2 ≤ copiedCellReadWork space := by
  have each : ∀ item ∈ records.toList,
      (BitRecordCopies.cell item).2 ≤ BitRecordCopies.cellBudget space.size := by
    intro item member
    obtain ⟨_,read⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp member)
    exact BitRecordCopies.cell_work (fields read)
  exact BitRecordSequences.lookup_work BitRecordCopies.cell records
    BitRecordCopies.cell_value each range extent

private theorem copiedOwnerAt_bound {slots space : Nat} {proposal : Payload slots}
    (owners : OwnerRange space proposal) (i : Nat) : (copiedOwnerAt proposal i).1 ≤ space := by
  unfold copiedOwnerAt
  simp only [copiedOwnerRead_value]
  cases found : proposal.owners[i]? with
  | none => exact Nat.zero_le _
  | some result => exact owners found

private theorem copiedMapRoots_work {slots space : Nat} (proposal : Payload slots) {r : Registers}
    (table : proposal.owners.size ≤ space) (owners : OwnerRange space proposal) (fit : RegisterRange (space+1) r) :
    (copiedMapRoots proposal r).2 ≤ 4*(copiedOwnerReadWork space+1)+4 := by
  have a := copiedOwnerAt_work proposal (Nat.le_of_lt_succ (fit .r0)) table owners
  have b := copiedOwnerAt_work proposal (Nat.le_of_lt_succ (fit .r1)) table owners
  have c := copiedOwnerAt_work proposal (Nat.le_of_lt_succ (fit .r2)) table owners
  have d := copiedOwnerAt_work proposal (Nat.le_of_lt_succ (fit .r3)) table owners
  simp only [Registers.get] at a b c d
  unfold copiedMapRoots
  dsimp only
  omega

private theorem copiedMapRoots_bound {slots space : Nat} {proposal : Payload slots}
    (owners : OwnerRange space proposal) (r : Registers) :
    RegisterRange (space+1) (copiedMapRoots proposal r).1 := by
  intro key
  cases key with
  | r0 => exact Nat.lt_succ_of_le (copiedOwnerAt_bound owners r.a)
  | r1 => exact Nat.lt_succ_of_le (copiedOwnerAt_bound owners r.b)
  | r2 => exact Nat.lt_succ_of_le (copiedOwnerAt_bound owners r.c)
  | r3 => exact Nat.lt_succ_of_le (copiedOwnerAt_bound owners r.d)

private theorem copiedMatchRoots_work {slots space : Nat} (proposal : Payload slots)
    {r original : Registers} (table : proposal.owners.size ≤ space)
    (owners : OwnerRange space proposal)
    (reached : RegisterRange (space+1) r) (old : RegisterRange (space+1) original) :
    (copiedMatchRoots proposal r original).2 ≤ copiedRootMatchWork space :=
  Nat.add_le_add (copiedMapRoots_work proposal table owners reached) (sameRoots_work (copiedMapRoots_bound owners r) old)

private theorem copiedMatchFrame_work {slots space : Nat} (proposal : Payload slots) {r old : Frame slots}
    (slotFit : slots ≤ space) (table : proposal.owners.size ≤ space) (owners : OwnerRange space proposal)
    (reached : RegisterRange (space+1) r.saved)
    (original : RegisterRange (space+1) old.saved) :
    (copiedMatchFrame proposal r old).2 ≤ comparisonWork space.size+copiedRootMatchWork space+3 := by
  have control := limitCompare (r.continuation.isLt.le.trans slotFit) (old.continuation.isLt.le.trans slotFit)
  have registers := copiedMatchRoots_work proposal table owners reached original
  unfold copiedMatchFrame
  exact (thenCheck_work _ _ control (thenCheck_work _ _ (Nat.le_refl 1) registers)).trans (by omega)

private theorem scanCopiedFrames_work {slots space : Nat} (proposal : Payload slots)
    (current old : List (Frame slots)) (slotFit : slots ≤ space)
    (table : proposal.owners.size ≤ space) (owners : OwnerRange space proposal)
    (heap : proposal.heap.size ≤ space)
    (newFit : ∀ f ∈ current, RegisterRange (space+1) f.saved)
    (oldFit : ∀ f ∈ old, RegisterRange (space+1) f.saved) :
    (scanCopiedFrames proposal current old).2 ≤ current.length*(copiedFrameTestWork space+1)+1 := by
  induction current generalizing old with
  | nil =>
    cases old <;> simp only [scanCopiedFrames,List.length_nil,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
  | cons frame rest ih =>
    cases old with
    | nil =>
      change 1 ≤ (rest.length+1)*(copiedFrameTestWork space+1)+1
      omega
    | cons previous remaining =>
      have currentFit := newFit frame List.mem_cons_self
      have priorFit := oldFit previous List.mem_cons_self
      have headCopy := BitRecordCopies.frame_work frame slotFit currentFit
      have oldCopy := BitRecordCopies.frame_work previous slotFit priorFit
      have tail := ih remaining
        (fun f m => newFit f (List.mem_cons_of_mem _ m))
        (fun f m => oldFit f (List.mem_cons_of_mem _ m))
      have localTest := reserveRoots_work heap currentFit
      have matched := copiedMatchFrame_work proposal slotFit table owners currentFit priorFit
      have paid := thenCheck_work _
        (fun _ => thenCheck (reserveRoots proposal.heap.size frame.saved)
          (fun _ => scanCopiedFrames proposal rest remaining)) matched
        (thenCheck_work _ (fun _ => scanCopiedFrames proposal rest remaining) localTest tail)
      simp only [scanCopiedFrames,BitRecordCopies.frame_value,addCharge,List.length_cons,Nat.succ_mul]
      unfold copiedFrameTestWork at paid ⊢
      omega

private def copiedPairMapWork (space : Nat) : Nat := 2*(copiedOwnerReadWork space+1)+1

private def copiedLocationWork (space : Nat) : Nat :=
  (copiedOwnerReadWork space+1)+copiedCellReadWork space+1+(copiedPairMapWork space+checkPairWork space)

private def copiedCellTestWork (space : Nat) : Nat :=
  copiedCellReadWork space+1+(checkPairWork space+copiedLocationWork space+1)

private theorem copiedPairFields_work {slots space : Nat} (proposal : Payload slots)
    (table : proposal.owners.size ≤ space) (owners : OwnerRange space proposal) {cell : Cell} (fit : CellRange (space+1) cell) :
    (copiedPairFields proposal cell).2 ≤ copiedPairMapWork space := by
  cases cell with
  | nil | flag => exact Nat.le_add_left _ _
  | pair a b =>
    have left := copiedOwnerAt_work proposal (Nat.le_of_lt_succ fit.1) table owners
    have right := copiedOwnerAt_work proposal (Nat.le_of_lt_succ fit.2) table owners
    simp only [copiedPairFields,copiedPairMapWork]
    omega

private theorem copiedPairFields_bound {slots space : Nat} {proposal : Payload slots}
    (owners : OwnerRange space proposal) (cell : Cell) :
    CellRange (space+1) (copiedPairFields proposal cell).1 := by
  cases cell with
  | nil | flag => trivial
  | pair a b => exact ⟨Nat.lt_succ_of_le (copiedOwnerAt_bound owners a),
      Nat.lt_succ_of_le (copiedOwnerAt_bound owners b)⟩

private theorem copiedLocateCell_work {slots space : Nat} (proposal : Payload slots) (old : State slots)
    {i : Nat} {cell : Cell} (range : i ≤ space) (table : proposal.owners.size ≤ space)
    (owners : OwnerRange space proposal) (heap : old.heap.size ≤ space)
    (oldFields : CellFields space old) (newCell : CellRange (space+1) cell) :
    (copiedLocateCell proposal old i cell).2 ≤ copiedLocationWork space := by
  have addressed := copiedOwnerAt_bound owners i
  have ownerPaid := copiedOwnerAt_work proposal range table owners
  have readPaid := copiedCellRead_work old.heap addressed heap oldFields
  cases found : (copiedCellRead old.heap (copiedOwnerAt proposal i).1).1 with
  | none =>
    simp only [copiedLocateCell,found,addCharge,Nat.add_zero,copiedLocationWork]
    omega
  | some actual =>
    have fit : CellRange (space+1) actual := oldFields ((copiedCellRead_value old.heap (copiedOwnerAt proposal i).1) ▸ found)
    have mapped := copiedPairFields_work proposal table owners newCell
    have compare := sameCell_work fit (copiedPairFields_bound owners cell)
    simp only [copiedLocateCell,found,addCharge,copiedLocationWork]
    omega

private theorem copiedCheckCell_work {slots space : Nat} (proposal : Payload slots) (old : State slots)
    {i : Nat} (range : i ≤ space) (table : proposal.owners.size ≤ space)
    (owners : OwnerRange space proposal) (before : old.heap.size ≤ space)
    (after : proposal.heap.size ≤ space) (oldFields : CellFields space old)
    (newFields : CellFields space (proposal.state old)) :
    (copiedCheckCell proposal old i).2 ≤ copiedCellTestWork space := by
  have searched := copiedCellRead_work proposal.heap range after newFields
  cases found : (copiedCellRead proposal.heap i).1 with
  | none =>
    simp only [copiedCheckCell,found,addCharge,Nat.add_zero,copiedCellTestWork]
    omega
  | some cell =>
    have present := (copiedCellRead_value proposal.heap i) ▸ found
    have fits : CellRange (space+1) cell := newFields present
    have assessed := cellFits_work after fits
    have linked := copiedLocateCell_work proposal old range table owners before oldFields fits
    have checked := thenCheck_work (cellFits proposal.heap.size cell)
      (fun _ => copiedLocateCell proposal old i cell) assessed linked
    simp only [copiedCheckCell,found,addCharge,copiedCellTestWork]
    omega

def payloadCheckCopiedWork (space frames : Nat) : Nat :=
  2*BitRecordCopies.registersBudget space.size+
    (rootTestWork space+copiedRootMatchWork space+(frames*(copiedFrameTestWork space+1)+1)+
      (space*(previousIndexWork space+copiedCellTestWork space+1)+1)+3)

theorem Payload.checkCopied_work {slots space : Nat} {proposal : Payload slots}
    {old : State slots} (inputs : BitValidationFits space proposal old) :
    (proposal.checkCopied old).2 ≤ payloadCheckCopiedWork space proposal.stack.length := by
  have reached := BitRecordCopies.registers_work inputs.newRegisters
  have previous := BitRecordCopies.registers_work inputs.oldRegisters
  have keep := reserveRoots_work inputs.next inputs.newRegisters
  have same := copiedMatchRoots_work proposal inputs.table inputs.ownerEntries
    inputs.newRegisters inputs.oldRegisters
  have frames := scanCopiedFrames_work proposal proposal.stack old.stack inputs.slotsFit inputs.table
    inputs.ownerEntries inputs.next inputs.newFrames inputs.oldFrames
  have budget (i : Nat) (range : i < proposal.heap.size) :
      (copiedCheckCell proposal old i).2 ≤ copiedCellTestWork space :=
    copiedCheckCell_work proposal old (range.le.trans inputs.next)
      inputs.table inputs.ownerEntries inputs.prior inputs.next inputs.oldCells inputs.newCells
  have cells := (checkedCells_work (copiedCheckCell proposal old) proposal.heap.size
    (copiedCellTestWork space) space inputs.next budget).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ inputs.next) 1)
  let finish := fun (_ : Unit) => checkedCells (copiedCheckCell proposal old) proposal.heap.size
  let scan := fun (_ : Unit) => thenCheck (scanCopiedFrames proposal proposal.stack old.stack) finish
  have inspected := thenCheck_work (scanCopiedFrames proposal proposal.stack old.stack) finish frames cells
  have tails := thenCheck_work (copiedMatchRoots proposal proposal.registers old.registers) scan same inspected
  have translated : (addCharge (BitRecordCopies.registers old.registers).2 <|
      thenCheck (copiedMatchRoots proposal proposal.registers old.registers) fun _ =>
      thenCheck (scanCopiedFrames proposal proposal.stack old.stack) fun _ =>
        checkedCells (copiedCheckCell proposal old) proposal.heap.size).2 ≤
      BitRecordCopies.registersBudget space.size+
        (copiedRootMatchWork space+((proposal.stack.length*(copiedFrameTestWork space+1)+1)+
          (space*(previousIndexWork space+copiedCellTestWork space+1)+1)+1)+1) :=
    Nat.add_le_add previous tails
  simp only [Payload.checkCopied,BitRecordCopies.registers_value,addCharge]
  let checked := fun (_ : Unit) => addCharge (BitRecordCopies.registers old.registers).2
    (thenCheck (copiedMatchRoots proposal proposal.registers old.registers) scan)
  have paid := thenCheck_work (reserveRoots proposal.heap.size proposal.registers) checked keep translated
  simp only [checked,scan,finish,addCharge] at paid
  unfold payloadCheckCopiedWork
  omega

def copiedValidationBudget {R : Type*} [Semiring R] (space frames width : R) : R :=
  let words := 32*(width+1)^2
  let cells := 2*words+3
  let registers := 4*words+4
  let saved := words+registers+2
  let comparisons := words+16*(width+1)
  let lookup := 16*(width+1)^2+(space+1)*(12*(width+1)+4)
  let owners := space*(words+2)+1+lookup
  let records := space*(cells+2)+1+lookup
  let testRoots := 4*comparisons+3
  let matchRoots := 4*(owners+1)+4+testRoots
  let frame := 2*saved+(comparisons+matchRoots+testRoots+4)
  let pairCheck := 2*comparisons+1
  let pairMap := 2*(owners+1)+1
  let locate := (owners+1)+records+1+(pairMap+pairCheck)
  let testCell := records+1+(pairCheck+locate+1)
  let descend := 32*(width+1)^2+8*(width+1)
  2*registers+(testRoots+matchRoots+(frames*(frame+1)+1)+(space*(descend+testCell+1)+1)+3)

theorem payloadCheckCopiedWork_eq (space frames : Nat) :
    payloadCheckCopiedWork space frames = copiedValidationBudget space frames space.size := rfl

theorem copiedValidationBudget_mono {a b frames other width wide : Nat}
    (extent : a ≤ b) (stack : frames ≤ other) (bits : width ≤ wide) :
    copiedValidationBudget a frames width ≤ copiedValidationBudget b other wide := by
  unfold copiedValidationBudget
  dsimp only
  gcongr

theorem copiedValidationBudget_eval (space frames width : Polynomial Nat) (n : Nat) :
    (copiedValidationBudget space frames width).eval n =
      copiedValidationBudget (space.eval n) (frames.eval n) (width.eval n) := by
  simp [copiedValidationBudget]

end DirectedFlowCutGap.CheckedCompactionLayout
