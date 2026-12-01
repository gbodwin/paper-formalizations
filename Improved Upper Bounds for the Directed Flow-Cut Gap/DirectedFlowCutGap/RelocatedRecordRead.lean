import DirectedFlowCutGap.BitRecordSequences
import DirectedFlowCutGap.RelocatedListWork

/-! Read the terminal linked records through the charged copies of their
actual heap cells. Malformed addresses and flags retain the incurred charge. -/
namespace DirectedFlowCutGap.RelocatedRecordRead

open DispatchCore DispatchRelocation

structure Fits (heap : Array Cell) (space : Nat) : Prop where
  extent : heap.size ≤ space
  fields : ∀ {index : Nat} {cell : Cell}, heap[index]? = some cell → CellRange (space+1) cell

def recordBudget {R : Type*} [Semiring R] (space width : R) : R :=
  let cell := 2*(32*(width+1)^2)+3
  let snapshot := space*(cell+2)+1
  let scan := (space+1)*(12*(width+1)+4)
  snapshot+(16*(width+1)^2+scan)

theorem recordBudget_eval (space width : Polynomial Nat) (size : Nat) :
    (recordBudget space width).eval size = recordBudget (space.eval size) (width.eval size) := by
  simp [recordBudget]

theorem recordBudget_width (space : Nat) : recordBudget space space.size ≤ recordBudget space space := by
  have width : space.size ≤ space := Nat.size_le.mpr space.lt_two_pow_self
  unfold recordBudget
  dsimp only
  gcongr

def cell (heap : Array Cell) (address : Nat) : Option Cell × Nat :=
  BitRecordSequences.lookup BitRecordCopies.cell heap address

theorem cell_value (heap : Array Cell) (address : Nat) : (cell heap address).1 = heap[address]? :=
  BitRecordSequences.lookup_value _ _ _ BitRecordCopies.cell_value

theorem cell_work {heap : Array Cell} {address space : Nat} (fits : Fits heap space)
    (index : address ≤ space) : (cell heap address).2 ≤ recordBudget space space := by
  have words : ∀ item ∈ heap.toList, (BitRecordCopies.cell item).2 ≤ BitRecordCopies.cellBudget space.size := by
    intro item member
    obtain ⟨_,seen⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp member)
    exact BitRecordCopies.cell_work (fits.fields seen)
  have copied : (cell heap address).2 ≤ recordBudget space space.size :=
    BitRecordSequences.lookup_work BitRecordCopies.cell heap BitRecordCopies.cell_value words index fits.extent
  exact copied.trans (recordBudget_width space)

def listUsing {A : Type} (lookup : Nat → Option Cell × Nat) (read : Nat → Option A × Nat) :
    Nat → Nat → Option (List A) × Nat
  | 0,_ => (none,1)
  | fuel+1,address =>
    let scanned := lookup address
    let remaining := match scanned.1 with
      | some .nil => (some [],1)
      | some (.pair head tail) =>
        let item := read head
        match item.1 with
        | none => (none,item.2+1)
        | some value =>
          let rest := listUsing lookup read fuel tail
          (rest.1.map (List.cons value), item.2+rest.2+2)
      | _ => (none,1)
    (remaining.1,scanned.2+remaining.2)

def list {A : Type} (heap : Array Cell) (read : Nat → Option A × Nat) :
    Nat → Nat → Option (List A) × Nat :=
  listUsing (cell heap) read

theorem list_value {A : Type} (heap : Array Cell) (read : Nat → Option A × Nat)
    (fuel address : Nat) :
    (list heap read fuel address).1 =
      RelocatedReadList.readList heap (fun i => (read i).1) fuel address := by
  induction fuel generalizing address with
  | zero => rfl
  | succ fuel ih =>
    cases accessed : heap[address]? with
    | none => simp only [list,listUsing,cell_value,accessed,RelocatedReadList.readList]
    | some contents =>
      cases contents with
      | nil | flag => simp only [list,listUsing,cell_value,accessed,RelocatedReadList.readList]
      | pair head tail =>
        cases next : (read head).1 with
        | none => simp only [list,listUsing,cell_value,accessed,RelocatedReadList.readList,next]
        | some value =>
          have observed := ih tail
          change (listUsing (cell heap) read fuel tail).1 = _ at observed
          simp only [list,listUsing,cell_value,accessed,RelocatedReadList.readList,next,observed]

def listWork {R : Type*} [Semiring R] (space item fuel : R) : R :=
  fuel*(recordBudget space space+item+2)+1

theorem listWork_eval (space item fuel : Polynomial Nat) (size : Nat) :
    (listWork space item fuel).eval size = listWork (space.eval size) (item.eval size) (fuel.eval size) := by
  simp [listWork,recordBudget_eval]

theorem list_work {A : Type} {heap : Array Cell} {space item : Nat}
    (fits : Fits heap space) (read : Nat → Option A × Nat)
    (paid : ∀ address ≤ space, (read address).2 ≤ item) (fuel : Nat)
    {address : Nat} (index : address ≤ space) :
    (list heap read fuel address).2 ≤ listWork space item fuel := by
  induction fuel generalizing address with
  | zero => simp only [list,listUsing,listWork,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
  | succ fuel ih =>
    have scan := cell_work fits index
    cases accessed : heap[address]? with
    | none =>
      simp only [list,listUsing,cell_value,accessed,listWork,Nat.succ_mul]
      omega
    | some contents =>
      cases contents with
      | nil | flag =>
        simp only [list,listUsing,cell_value,accessed,listWork,Nat.succ_mul]
        omega
      | pair head tail =>
        obtain ⟨a,b⟩ := fits.fields accessed
        have first := paid head (Nat.le_of_lt_succ a)
        have last := ih (Nat.le_of_lt_succ b)
        change (listUsing (cell heap) read fuel tail).2 ≤ listWork space item fuel at last
        unfold listWork at last
        cases next : (read head).1 <;>
          simp only [list,listUsing,cell_value,accessed,next,listWork,Nat.succ_mul] <;> omega

private def flagUsing (lookup : Nat → Option Cell × Nat) (address : Nat) : Option Bool × Nat :=
  let scanned := lookup address
  let answer := match scanned.1 with
    | some (.flag value) => some value
    | _ => none
  (answer,scanned.2+1)

private def flag (heap : Array Cell) (address : Nat) : Option Bool × Nat :=
  flagUsing (cell heap) address

def wordUsing (lookup : Nat → Option Cell × Nat) (fuel address : Nat) : Option (List Bool) × Nat :=
  listUsing lookup (flagUsing lookup) fuel address

private theorem flag_value (heap : Array Cell) (address : Nat) :
    (flag heap address).1 = RelocatedReadList.readFlag heap address := by
  simp only [flag,flagUsing,cell_value,RelocatedReadList.readFlag]
  cases observed : heap[address]? with
  | none => rfl
  | some item => cases item <;> rfl

def word (heap : Array Cell) (fuel address : Nat) : Option (List Bool) × Nat :=
  list heap (flag heap) fuel address

theorem word_value (heap : Array Cell) (fuel address : Nat) :
    (word heap fuel address).1 = RelocatedReadList.readWord heap fuel address := by
  simp only [word,list_value,flag_value,RelocatedReadList.readWord]

theorem word_length {heap : Array Cell} {fuel address : Nat} {bits : List Bool}
    (found : (word heap fuel address).1 = some bits) : bits.length ≤ fuel := by
  rw [word_value] at found
  exact RelocatedListWork.readList_length found

def wordWork {R : Type*} [Semiring R] (space fuel : R) : R :=
  listWork space (recordBudget space space+1) fuel

theorem wordWork_eval (space fuel : Polynomial Nat) (size : Nat) :
    (wordWork space fuel).eval size = wordWork (space.eval size) (fuel.eval size) := by
  simp [wordWork,listWork_eval,recordBudget_eval]

theorem word_work {heap : Array Cell} {space address : Nat}
    (fits : Fits heap space) (fuel : Nat) (index : address ≤ space) :
    (word heap fuel address).2 ≤ wordWork space fuel :=
  list_work fits (flag heap) (fun _ bounded => Nat.add_le_add_right (cell_work fits bounded) 1) fuel index

end DirectedFlowCutGap.RelocatedRecordRead
