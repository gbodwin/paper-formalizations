import DirectedFlowCutGap.BitIndexedRecords
import DirectedFlowCutGap.CheckedDispatchWidths

/-! A binary-indexed interpretation of instruction selection and the heap
reads during one register instruction. Copying or appending a record has
its separate representation cost. -/
namespace DirectedFlowCutGap.CheckedBitInstructions

open DispatchCore

def fetch {slots : Nat} (table : Vector (Instruction slots) slots) (pc : Fin slots) :
    Instruction slots × Nat :=
  let indexed := BitIndexedRecords.read table.toArray.toList pc.val.bits
  (indexed.1.getD .halt,indexed.2)

theorem fetch_value {slots : Nat} (table : Vector (Instruction slots) slots) (pc : Fin slots) :
    (fetch table pc).1 = table.get pc := by
  have read := (BitIndexedRecords.natural_read table.toArray (index := pc.val) (limit := slots) pc.isLt.le).1
  have index : pc.val < table.toArray.size := by
    rw [Vector.size_toArray]
    exact pc.isLt
  change (BitIndexedRecords.read table.toArray.toList pc.val.bits).1.getD .halt = table.get pc
  rw [read,Array.getElem?_eq_getElem index]
  rfl

theorem fetch_work {slots : Nat} (table : Vector (Instruction slots) slots) (pc : Fin slots) :
    (fetch table pc).2 ≤ BitIndexedRecords.scanBound slots slots.size := by
  simpa only [fetch, Vector.size_toArray] using
    (BitIndexedRecords.natural_read table.toArray (index := pc.val) (limit := slots) pc.isLt.le).2

private def load {slots : Nat} (s : State slots) (r : Register) : Option Cell × Nat :=
  BitIndexedRecords.read s.heap.toList (s.registers.get r).bits

private theorem load_value {slots : Nat} (s : State slots) (r : Register) :
    (load s r).1 = s.heap[s.registers.get r]? := by
  unfold load
  rw [BitIndexedRecords.array_read,BinaryArithmetic.value_bits]

private theorem load_work {slots width : Nat} (s : State slots) (r : Register)
    (fit : CheckedDispatchWidths.Fits width s) (heap : s.heap.size ≤ width) :
    (load s r).2 ≤ BitIndexedRecords.scanBound width width.size := by
  have paid := (BitIndexedRecords.natural_read s.heap (Nat.le_of_lt_succ (fit.1 r))).2
  exact Nat.le_trans paid (Nat.mul_le_mul_right _ (Nat.add_le_add_right heap 1))

private def decoded {slots : Nat} (s : State slots) : Instruction slots → Step slots × Nat
  | .branch src nilCase falseCase trueCase pairCase =>
    let loaded := load s src
    let result := match loaded.1 with
      | none => .finished .invalid s
      | some cell =>
        let next := match cell with
          | .nil => nilCase
          | .flag false => falseCase
          | .flag true => trueCase
          | .pair _ _ => pairCase
        .advanced {s with pc := next} none
    (result,loaded.2+1)
  | .field dst src right next =>
    let loaded := load s src
    let result := match loaded.1 with
      | some (.pair a b) =>
        .advanced {s with registers := s.registers.set dst (if right then b else a),pc := next} none
      | _ => .finished .invalid s
    (result,loaded.2+1)
  | .emit src next =>
    let loaded := load s src
    let result := match loaded.1 with
      | some (.flag bit) => .advanced {s with pc := next} (some (.emit bit))
      | _ => .finished .invalid s
    (result,loaded.2+1)
  | instruction => (DispatchCore.step (fun _ => instruction) s,1)

private theorem decoded_value {slots : Nat} (s : State slots) (word : Instruction slots) :
    (decoded s word).1 = DispatchCore.step (fun _ => word) s := by
  cases word with
  | branch | field | emit =>
    simp only [decoded, DispatchCore.step, load_value]
    rfl
  | move | make | call | ret | request | halt => rfl

private theorem decoded_work {slots width : Nat} (s : State slots) (word : Instruction slots)
    (fit : CheckedDispatchWidths.Fits width s) (heap : s.heap.size ≤ width) :
    (decoded s word).2 ≤ BitIndexedRecords.scanBound width width.size+1 := by
  cases word with
  | branch src | field _ src | emit src =>
    exact Nat.add_le_add_right (load_work s src fit heap) 1
  | move | make | call | ret | request | halt =>
    exact Nat.le_add_left 1 _

def step {slots : Nat} (table : Vector (Instruction slots) slots) (s : State slots) : Step slots × Nat :=
  let selected := fetch table s.pc
  let observed := decoded s selected.1
  (observed.1,selected.2+observed.2)

theorem step_value {slots : Nat} (table : Vector (Instruction slots) slots) (s : State slots) :
    (step table s).1 = DispatchCore.step table.get s := by
  unfold step
  simp only [fetch_value, decoded_value]
  rfl

theorem step_work {slots width : Nat} (table : Vector (Instruction slots) slots) (s : State slots)
    (fit : CheckedDispatchWidths.Fits width s) (heap : s.heap.size ≤ width) :
    (step table s).2 ≤ BitIndexedRecords.scanBound slots slots.size+
      (BitIndexedRecords.scanBound width width.size+1) :=
  Nat.add_le_add (fetch_work table s.pc) (decoded_work s _ fit heap)

/-- The explicit binary scans can be used at any reached state of the
checked driver, including its initial empty-heap calls. -/
theorem reached_step {slots threshold : Nat} (table : Vector (Instruction slots) slots)
    (positive : 0 < threshold) (fuel : Nat) (pc : Fin slots) (source : BinaryArithmetic.Bits) :
    let reached := CheckedCompactDispatch.run table.get threshold fuel (initial pc source)
    (step table reached.state).1 = DispatchCore.step table.get reached.state ∧
      (step table reached.state).2 ≤ BitIndexedRecords.scanBound slots slots.size+
        (BitIndexedRecords.scanBound fuel fuel.size+1) := by
  let reached := CheckedCompactDispatch.run table.get threshold fuel (initial pc source)
  have limits := CheckedDispatchWidths.initial_addresses table.get positive fuel pc source
  have size := (CheckedCompactFootprint.initial_run_space table.get threshold fuel pc source).1
  exact ⟨step_value table reached.state,step_work table reached.state limits size⟩

end DirectedFlowCutGap.CheckedBitInstructions
