import DirectedFlowCutGap.BitIndexedRecords

/-! Read a prefix from sequential storage with a binary count. An
oversized count fails on the first lookup. Work is bounded by the
physical list length and counter width even for noncanonical words. -/
namespace DirectedFlowCutGap.SequentialResultScan
open BinaryArithmetic
open BitIndexedRecords (read read_value read_work)
variable {A : Type}

def step {R : Type*} [Semiring R] (count width : R) : R :=
  12*(width+1) + (count+1)*(12*(width+1)+4) + 12

def budget {R : Type*} [Semiring R] (count width : R) : R :=
  (count+1)*step count width

private def loop (cells : List A) (left : Bits) (acc : List A) (paid : ℕ) :
    Option (List A) × ℕ :=
  let stop := isZero left
  if done : stop.1 = true then
    (some acc,paid+stop.2+4)
  else
    let next := predCore left
    let result := read cells next.1
    let due := paid+stop.2+next.2+result.2+12
    match result.1 with
    | none => (none,due)
    | some x => loop cells next.1 (x::acc) due
termination_by value left
decreasing_by
  have nz : 0 < value left := Nat.pos_of_ne_zero (fun e => done ((isZero_spec left).1.mpr e))
  exact ((predCore_spec left).1 nz).le

def scan (cells : List A) (left : Bits) := loop cells left [] 0

private theorem next_paid (cells : List A) (left : Bits) {width : ℕ}
    (fits : left.length ≤ width) :
    (isZero left).2 + (predCore left).2 + (read cells (predCore left).1).2 + 12 ≤
      step cells.length width := by
  have stop := (isZero_spec left).2
  have sub := (predCore_spec left).2.2
  have visit := read_work cells (predCore left).1 ((predCore_spec left).2.1.trans fits)
  unfold BitIndexedRecords.scanBound at visit
  unfold step
  omega

private theorem at_most (cells : List A) (left : Bits) (k width : ℕ)
    (fits : left.length ≤ width) (eq : value left = k) (ok : k ≤ cells.length)
    (acc : List A) (paid : ℕ) :
    (loop cells left acc paid).1 = some (cells.take k ++ acc) ∧
    (loop cells left acc paid).2 ≤ paid + (k+1)*step cells.length width := by
  induction k generalizing left acc paid with
  | zero =>
    have done := (isZero_spec left).1.mpr eq
    rw [loop,dite_eq_left done]
    have stop := (isZero_spec left).2
    simp only [List.take_zero,List.nil_append,true_and,Nat.zero_add,Nat.one_mul,step]
    omega
  | succ k ih =>
    have nz : 0 < value left := by omega
    have more : (isZero left).1 ≠ true := fun e => (Nat.ne_of_gt nz) ((isZero_spec left).1.mp e)
    have next : value (predCore left).1 = k := by
      have sub := (predCore_spec left).1 nz
      omega
    have available : k < cells.length := ok
    have found : (read cells (predCore left).1).1 = some cells[k] := by
      rw [read_value,next,List.getElem?_eq_getElem available]
    rw [loop,dite_eq_right more]
    simp only [found]
    have recur := ih (predCore left).1 ((predCore_spec left).2.1.trans fits) next available.le
      (cells[k]::acc) (paid+(isZero left).2+(predCore left).2+(read cells (predCore left).1).2+12)
    refine ⟨recur.1.trans ?_,recur.2.trans ?_⟩
    · rw [List.take_succ_eq_append_getElem available,List.append_assoc,List.singleton_append]
    · have spent := next_paid cells left fits
      rw [Nat.succ_mul (k+1)]
      omega

theorem oversized (cells : List A) (left : Bits) (bad : cells.length < value left) :
    scan cells left = (none,(isZero left).2+(predCore left).2+
      (read cells (predCore left).1).2+12) := by
  have nz : 0 < value left := by omega
  have more : (isZero left).1 ≠ true := fun e => (Nat.ne_of_gt nz) ((isZero_spec left).1.mp e)
  have sub := (predCore_spec left).1 nz
  have found : (read cells (predCore left).1).1 = none := by
    rw [read_value,List.getElem?_eq_none (by omega)]
  rw [scan,loop,dite_eq_right more]
  simp only [found,Nat.zero_add]

theorem spec (cells : List A) (left : Bits) {width : ℕ} (fits : left.length ≤ width) :
    (scan cells left).1 =
      (if value left ≤ cells.length then some (cells.take (value left)) else none) ∧
    (scan cells left).2 ≤ budget cells.length width := by
  by_cases ok : value left ≤ cells.length
  · obtain ⟨out,fee⟩ := at_most cells left _ width fits rfl ok [] 0
    rw [List.append_nil] at out
    rw [Nat.zero_add] at fee
    rw [ite_eq_left ok]
    exact ⟨out,fee.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ok 1))⟩
  · rw [ite_eq_right ok,oversized cells left (by omega)]
    refine ⟨rfl,(next_paid cells left fits).trans ?_⟩
    rw [budget,Nat.add_mul,Nat.one_mul]
    exact Nat.le_add_left ..

end DirectedFlowCutGap.SequentialResultScan
