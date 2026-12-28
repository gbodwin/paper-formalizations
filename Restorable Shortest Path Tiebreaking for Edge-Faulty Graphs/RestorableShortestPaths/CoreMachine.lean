import Std

/-!
# Binary constructor for powers of three

The input is an ordered sequence of edge records. Each record is a finite
bit string. Vertex labels are opaque to the constructor: input position
determines the edge ID. The output has one binary numerator per record and
one common binary denominator. All integers are little-endian with leading
zeroes allowed. No multiplication of unbounded integers is executed.

`Pass` is a three-state transducer, reading one working bit while writing
the next working bit and copying the old bit to its output row. It ends
with two carry writes. `Run` counts these transitions, one per input bit,
two control transitions per record (record boundary and row boundary),
and two for initialization and the end marker. The counters are in the
operational semantics only. The executable function `build` has no counters.
-/

namespace RestorableShortestPaths.Binary

abbrev Bits := List Bool
abbrev Carry := Fin 3

def value : Bits → Nat
  | [] => 0
  | b :: xs => b.toNat + 2 * value xs

/-- The six entries of the finite multiplication table. -/
def cell (c : Carry) (b : Bool) : Bool × Carry :=
  if b then
    if c = 0 then (true,1) else if c = 1 then (false,2) else (true,2)
  else
    if c = 0 then (false,0) else if c = 1 then (true,0) else (false,1)

def finish (c : Carry) : Bits := [decide (c = 1),decide (c = 2)]

theorem cell_correct :
    ∀ (c : Carry) (b : Bool), (cell c b).1.toNat + 2 * (cell c b).2.val =
      3 * b.toNat + c.val := by decide

theorem finish_correct : ∀ c, value (finish c) = c.val := by decide

/-- First output is the new working register, second is the copied row. -/
def sweep : Carry → Bits → Bits × Bits
  | c, [] => (finish c,[])
  | c, b :: bs =>
    let z := cell c b
    let r := sweep z.2 bs
    (z.1 :: r.1,b :: r.2)

inductive Pass : Carry → Bits → Bits → Bits → Nat → Prop
  | done (c : Carry) : Pass c [] (finish c) [] 2
  | step {c : Carry} {b : Bool} {bs next row : Bits} {n : Nat} :
      Pass (cell c b).2 bs next row n →
      Pass c (b :: bs) ((cell c b).1 :: next) (b :: row) (n + 1)

theorem sweep_pass (c : Carry) (bs : Bits) :
    Pass c bs (sweep c bs).1 (sweep c bs).2 (bs.length + 2) := by
  induction bs generalizing c with
  | nil => exact .done c
  | cons b bs ih => exact .step (ih _)

theorem Pass.exact {c : Carry} {bs next row : Bits} {n : Nat}
    (h : Pass c bs next row n) : sweep c bs = (next,row) ∧ n = bs.length + 2 := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | step _ ih =>
    rw [sweep,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem sweep_copy (c : Carry) (bs : Bits) : (sweep c bs).2 = bs := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [sweep,ih]

theorem sweep_width (c : Carry) (bs : Bits) : (sweep c bs).1.length = bs.length + 2 := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [sweep,List.length_cons,ih]

theorem sweep_value (c : Carry) (bs : Bits) :
    value (sweep c bs).1 = 3 * value bs + c.val := by
  induction bs generalizing c with
  | nil => simpa [sweep,value] using finish_correct c
  | cons b bs ih =>
    simp only [sweep,value,ih]
    have := cell_correct c b
    omega

structure Table where
  den : Bits
  nums : List Bits
  deriving Repr, DecidableEq

/-- Each record generates exactly one output row. The final working
register is reused as the shared denominator. -/
def build : List Bits → Table
  | [] => ⟨[true],[]⟩
  | _ :: rs =>
    let t := build rs
    let z := sweep 0 t.den
    ⟨z.1,z.2 :: t.nums⟩

def payload : List Bits → Nat
  | [] => 0
  | r :: rs => payload rs + r.length

inductive Run : List Bits → Table → Nat → Prop
  | empty : Run [] ⟨[true],[]⟩ 2
  | row {r : Bits} {rs : List Bits} {t : Table} {n k : Nat} {next copy : Bits} :
      Run rs t n → Pass 0 t.den next copy k →
      Run (r :: rs) ⟨next,copy :: t.nums⟩ (n + k + r.length + 2)

variable {r : Bits} {rs : List Bits}

@[simp] theorem build_den_cons : (build (r :: rs)).den = (sweep 0 (build rs).den).1 := rfl

@[simp] theorem build_nums_cons : (build (r :: rs)).nums = (build rs).den :: (build rs).nums := by
  simp only [build,sweep_copy]

@[simp] theorem count (rs : List Bits) : (build rs).nums.length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [build_nums_cons,List.length_cons,ih]

theorem width (rs : List Bits) : (build rs).den.length = 2 * rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [build_den_cons,sweep_width,ih,List.length_cons]; omega

theorem row_width (hb : r ∈ (build rs).nums) :
    r.length + 2 ≤ (build rs).den.length := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil hb)
  | cons b rs ih =>
    rw [build_nums_cons] at hb
    rw [build_den_cons,sweep_width]
    rcases List.mem_cons.mp hb with rfl | hh
    · exact Nat.le_refl _
    · have := ih hh
      omega

/-- One sign bit, the numerator and even a duplicated denominator fit in
5m bits for every actual row. The empty input has no rows. -/
theorem row_space (hb : r ∈ (build rs).nums) :
    1 + r.length + (build rs).den.length ≤ 5 * rs.length := by
  have hh := row_width hb
  rw [width] at hh ⊢
  omega

theorem den_value (rs : List Bits) : value (build rs).den = 3 ^ rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [build_den_cons,sweep_value,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    rfl

/-- Total operational cost, including all output bits, is linear in the
input payload plus a quadratic in the number of records. -/
def ticks (rs : List Bits) : Nat := payload rs + rs.length * rs.length + 4 * rs.length + 2

theorem ticks_cons : ticks (r :: rs) = ticks rs + ((build rs).den.length + 2) + r.length + 2 := by
  rw [width]
  unfold ticks
  rw [payload,List.length_cons,Nat.succ_mul,Nat.mul_succ]
  omega

theorem run (rs : List Bits) : Run rs (build rs) (ticks rs) := by
  induction rs with
  | nil => exact .empty
  | cons r rs ih =>
    rw [ticks_cons]
    exact .row ih (sweep_pass 0 (build rs).den)

theorem Run.exact {t : Table} {n : Nat} (h : Run rs t n) :
    t = build rs ∧ n = ticks rs := by
  induction h with
  | empty => exact ⟨rfl,rfl⟩
  | row _ hpass ih =>
    obtain ⟨rfl,rfl⟩ := ih
    rw [ticks_cons,hpass.exact.2,build,hpass.exact.1]
    exact ⟨rfl,rfl⟩

end RestorableShortestPaths.Binary
