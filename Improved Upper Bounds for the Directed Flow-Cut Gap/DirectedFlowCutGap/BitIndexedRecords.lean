import DirectedFlowCutGap.BinaryArithmetic

/-! A simple bit-addressed realization of two array operations. The address
stays in binary. A record lookup or copy is counted separately from the
bit operations on its index. -/
namespace DirectedFlowCutGap.BitIndexedRecords

open BinaryArithmetic

def read {A : Type} : List A → Bits → Option A × Nat
  | [], _ => (none,1)
  | cell::rest, address =>
    let first := isZero address
    if first.1 then (some cell,first.2+2) else
      let next := predCore address
      let found := read rest next.1
      (found.1,first.2+next.2+found.2+4)

def write {A : Type} : List A → Bits → A → List A × Nat
  | [], _, _ => ([],1)
  | cell::rest, address, updated =>
    let first := isZero address
    if first.1 then (updated::rest,first.2+3) else
      let next := predCore address
      let changed := write rest next.1 updated
      (cell::changed.1,first.2+next.2+changed.2+4)

private theorem address_succ (address : Bits) (nonzero : (isZero address).1 ≠ true) :
    value address = value (predCore address).1+1 := by
  apply ((predCore_spec address).1 _).symm
  exact Nat.pos_of_ne_zero fun empty => nonzero ((isZero_spec address).1.mpr empty)

theorem read_value {A : Type} (cells : List A) (address : Bits) :
    (read cells address).1 = cells[value address]? := by
  induction cells generalizing address with
  | nil => simp only [read,List.getElem?_nil]
  | cons cell rest ih =>
    by_cases zero : (isZero address).1 = true
    · have index := (isZero_spec address).1.mp zero
      simp only [read,zero,ite_true,index,List.getElem?_cons_zero]
    · simp only [read, ite_eq_right zero, ih, address_succ address zero, List.getElem?_cons_succ]

theorem write_value {A : Type} (cells : List A) (address : Bits) (updated : A) :
    (write cells address updated).1 = cells.set (value address) updated := by
  induction cells generalizing address with
  | nil => simp only [write,List.set_nil]
  | cons cell rest ih =>
    by_cases zero : (isZero address).1 = true
    · have index := (isZero_spec address).1.mp zero
      simp only [write,zero,ite_true,index,List.set]
    · simp only [write, ite_eq_right zero, ih, address_succ address zero, List.set]

def scanBound (count width : Nat) : Nat := (count+1)*(12*(width+1)+4)

theorem read_work {A : Type} (cells : List A) (address : Bits) {width : Nat}
    (fits : address.length ≤ width) : (read cells address).2 ≤ scanBound cells.length width := by
  induction cells generalizing address with
  | nil => simp only [read, scanBound, List.length_nil]; omega
  | cons cell rest ih =>
    have test := (isZero_spec address).2
    have pred := (predCore_spec address).2.2
    have tail := ih (predCore address).1 ((predCore_spec address).2.1.trans fits)
    have baseline := Nat.zero_le (scanBound rest.length width)
    unfold read
    dsimp only
    split
    · change (isZero address).2+2 ≤ scanBound (rest.length+1) width
      unfold scanBound at baseline ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · change (isZero address).2+(predCore address).2+(read rest (predCore address).1).2+4 ≤
        scanBound (rest.length+1) width
      unfold scanBound at tail ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem write_work {A : Type} (cells : List A) (address : Bits) (updated : A) {width : Nat}
    (fits : address.length ≤ width) : (write cells address updated).2 ≤ scanBound cells.length width := by
  induction cells generalizing address with
  | nil => simp only [write, scanBound, List.length_nil]; omega
  | cons cell rest ih =>
    have test := (isZero_spec address).2
    have pred := (predCore_spec address).2.2
    have tail := ih (predCore address).1 ((predCore_spec address).2.1.trans fits)
    have baseline := Nat.zero_le (scanBound rest.length width)
    unfold write
    dsimp only
    split
    · change (isZero address).2+3 ≤ scanBound (rest.length+1) width
      unfold scanBound at baseline ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · change (isZero address).2+(predCore address).2+(write rest (predCore address).1 updated).2+4 ≤
        scanBound (rest.length+1) width
      unfold scanBound at tail ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem array_read {A : Type} (cells : Array A) (address : Bits) :
    (read cells.toList address).1 = cells[value address]? := by
  rw [read_value, Array.getElem?_toList]

theorem array_write {A : Type} (cells : Array A) (address : Bits) (updated : A) :
    (write cells.toList address updated).1 = (cells.setIfInBounds (value address) updated).toList := by
  rw [write_value, Array.toList_setIfInBounds]

private theorem address_width {index limit : Nat} (fit : index ≤ limit) : index.bits.length ≤ limit.size := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le_size fit

theorem natural_read {A : Type} (cells : Array A) {index limit : Nat} (fit : index ≤ limit) :
    let observed := read cells.toList index.bits
    observed.1 = cells[index]? ∧ observed.2 ≤ scanBound cells.size limit.size := by
  refine ⟨?_,?_⟩
  · simpa only [value_bits] using array_read cells index.bits
  · simpa only [Array.length_toList] using read_work cells.toList index.bits (address_width fit)

theorem natural_write {A : Type} (cells : Array A) {index limit : Nat} (fit : index ≤ limit) (updated : A) :
    let observed := write cells.toList index.bits updated
    observed.1 = (cells.setIfInBounds index updated).toList ∧ observed.2 ≤ scanBound cells.size limit.size := by
  refine ⟨?_,?_⟩
  · simpa only [value_bits] using array_write cells index.bits updated
  · simpa only [Array.length_toList] using write_work cells.toList index.bits updated (address_width fit)

end DirectedFlowCutGap.BitIndexedRecords
