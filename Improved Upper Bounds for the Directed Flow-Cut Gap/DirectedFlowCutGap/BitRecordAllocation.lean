import DirectedFlowCutGap.BitIndexedRecords

/-! A list realization of append and initialization for addressed records.
Binary countdown controls initialization. Record writes are counted as units. -/
namespace DirectedFlowCutGap.BitRecordAllocation

open BinaryArithmetic

def append {A : Type} (item : A) : List A → List A × Nat
  | [] => ([item],1)
  | head::rest =>
    let next := append item rest
    (head::next.1,next.2+1)

theorem append_spec {A : Type} (item : A) (records : List A) :
    (append item records).1 = records++[item] ∧ (append item records).2 = records.length+1 := by
  induction records with
  | nil => exact ⟨rfl,rfl⟩
  | cons head rest ih =>
    simp only [append,ih.1,ih.2,List.cons_append,List.length_cons,and_self]

theorem array_append {A : Type} (item : A) (records : Array A) :
    (append item records.toList).1 = (records.push item).toList ∧
      (append item records.toList).2 = records.size+1 := by
  simpa only [Array.toList_push,Array.length_toList] using append_spec item records.toList

def fill {A : Type} (item : A) : Nat → Bits → Option (List A) × Nat
  | 0,count =>
    let zero := isZero count
    (if zero.1 then some [] else none,zero.2+1)
  | fuel+1,count =>
    let zero := isZero count
    if zero.1 then (some [],zero.2+1)
    else
      let lowered := predCore count
      let tail := fill item fuel lowered.1
      (tail.1.map (List.cons item),zero.2+lowered.2+tail.2+4)

theorem fill_value {A : Type} (item : A) {fuel : Nat} (count : Bits)
    (enough : value count ≤ fuel) :
    (fill item fuel count).1 = some (List.replicate (value count) item) := by
  induction fuel generalizing count with
  | zero =>
    have empty := Nat.le_zero.mp enough
    have zero := (isZero_spec count).1.mpr empty
    simp only [fill,zero,ite_true,empty,List.replicate_zero]
  | succ fuel ih =>
    by_cases zero : (isZero count).1 = true
    · have empty := (isZero_spec count).1.mp zero
      simp only [fill,zero,ite_true,empty,List.replicate_zero]
    · have nonempty : 0 < value count :=
        Nat.pos_of_ne_zero (fun none => zero ((isZero_spec count).1.mpr none))
      have next := (predCore_spec count).1 nonempty
      have allows : value (predCore count).1 ≤ fuel := by omega
      simp only [fill,ite_eq_right zero,ih _ allows,Option.map_some,← next,List.replicate_succ]

theorem fill_work {A : Type} (item : A) (fuel : Nat) (count : Bits) {width : Nat}
    (fits : count.length ≤ width) :
    (fill item fuel count).2 ≤ BitIndexedRecords.scanBound fuel width := by
  induction fuel generalizing count with
  | zero =>
    have paid := (isZero_spec count).2
    cases zero : (isZero count).1 <;>
      simp only [fill,zero,Bool.false_eq_true,ite_false,ite_true,BitIndexedRecords.scanBound]
    all_goals omega
  | succ fuel ih =>
    have paid := (isZero_spec count).2
    have borrows := (predCore_spec count).2.2
    have tail := ih (predCore count).1 ((predCore_spec count).2.1.trans fits)
    have floor := Nat.zero_le (BitIndexedRecords.scanBound fuel width)
    unfold fill
    dsimp only
    split
    · change (isZero count).2+1 ≤ BitIndexedRecords.scanBound (fuel+1) width
      unfold BitIndexedRecords.scanBound at floor ⊢
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · change (isZero count).2+(predCore count).2+(fill item fuel (predCore count).1).2+4 ≤
        BitIndexedRecords.scanBound (fuel+1) width
      unfold BitIndexedRecords.scanBound at tail ⊢
      rw [Nat.add_mul,Nat.one_mul]
      omega

theorem array_initialize {A : Type} (item : A) (capacity : Nat) :
    (fill item capacity capacity.bits).1 = some (Array.replicate capacity item).toList ∧
      (fill item capacity capacity.bits).2 ≤ BitIndexedRecords.scanBound capacity capacity.size := by
  constructor
  · simpa only [Array.toList_replicate,value_bits] using
      fill_value item capacity.bits (fuel := capacity) (by rw [value_bits])
  · exact fill_work item capacity capacity.bits (Nat.size_eq_bits_len capacity).le

end DirectedFlowCutGap.BitRecordAllocation
