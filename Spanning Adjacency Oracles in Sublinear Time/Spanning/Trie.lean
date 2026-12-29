import Spanning.Oracle
import Mathlib.Data.Nat.Log

/-! Sparse representation of recorded edges. Addresses are binary and
memory consists of optional nodes. A missing subtree means all zeros.
One visit reads a tag and selects one child. Insertions allocate one
node per visited level. -/
namespace Spanning

inductive Bits
| zero
| set
| fork (left right : Bits)

namespace Bits

def left : Bits → Bits
| fork a _ => a
| _ => zero

def right : Bits → Bits
| fork _ b => b
| _ => zero

def read : ℕ → Bits → ℕ → Bool × ℕ
| 0, set, _ => (true,1)
| 0, _, _ => (false,1)
| h+1, t, x =>
  let sub := if x % 2 = 0 then t.left else t.right
  let a := read h sub (x/2)
  (a.1,a.2+1)

def insertAt : ℕ → Bits → ℕ → Bits × ℕ
| 0, _, _ => (set,1)
| h+1, t, x =>
  if x % 2 = 0 then
    let a := insertAt h t.left (x/2)
    (.fork a.1 t.right,a.2+1)
  else
    let a := insertAt h t.right (x/2)
    (.fork t.left a.1,a.2+1)

theorem read_cost (h : ℕ) (t : Bits) (x : ℕ) : (read h t x).2 = h+1 := by
  induction h generalizing t x with
  | zero => cases t <;> rfl
  | succ h ih => simp [read,ih]

theorem insert_cost (h : ℕ) (t : Bits) (x : ℕ) : (insertAt h t x).2 = h+1 := by
  induction h generalizing t x with
  | zero => rfl
  | succ h ih => rw [insertAt]; split <;> simp [ih]

theorem empty_read (h x : ℕ) : (read h zero x).1 = false := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => simp [read,left,right,ih]

theorem read_insert {h x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) (t : Bits) :
    (read h (insertAt h t x).1 y).1 = true ↔ x = y ∨ (read h t y).1 = true := by
  induction h generalizing x y t with
  | zero =>
    simp only [pow_zero] at hx hy
    simp [read,insertAt,show x = y by omega]
  | succ h ih =>
    rw [pow_succ] at hx hy
    have a : x/2 < 2^h := by omega
    have b : y/2 < 2^h := by omega
    by_cases i : x%2 = 0 <;> by_cases j : y%2 = 0
    · have eq : x/2 = y/2 ↔ x=y := by omega
      simp only [insertAt,read,ite_eq_left i,ite_eq_left j,left,ih a b,eq]
    · have ne : x ≠ y := by omega
      simp [insertAt,read,i,j,right,ne]
    · have ne : x ≠ y := by omega
      simp [insertAt,read,i,j,left,ne]
    · have eq : x/2 = y/2 ↔ x=y := by omega
      simp only [insertAt,read,ite_eq_right i,ite_eq_right j,right,ih a b,eq]

end Bits
end Spanning
