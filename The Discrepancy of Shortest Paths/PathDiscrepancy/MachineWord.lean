import PathDiscrepancy.IntegerRows
import PathDiscrepancy.BitRange

/-! Signed two's-complement addition and comparison. A bill counts one
charge per visited vertex and one per candidate. We evaluate both scores,
including the absent incumbent, and allow the comparison to short-circuit. -/
namespace PathDiscrepancy.Search.Word
open Ordered
variable {V : Type*} {d b : ℕ}

def width (n b : ℕ) := n+1+b+1

def encode (d : ℕ) (z : V → V → ℤ) (x y : V) := BitVec.ofInt d (z x y)

def score (w : V → V → BitVec d) : List V → BitVec d
  | x::y::t => w x y + score w (y::t)
  | _ => 0

def choose (w : V → V → BitVec d) : List (List V) → List V × ℕ
  | [] => ([],0)
  | p::ps =>
    let (q,bill) := choose w ps
    let x := score w p
    let y := score w q
    (if p = [] then q else if q = [] then p else if x.sle y then p else q,
     1 + p.length + q.length + bill)

theorem modular (d : ℕ) (z : V → V → ℤ) (p : List V) :
    score (encode d z) p = BitVec.ofInt d (cost z p) := by
  induction p using List.twoStepInduction with
  | nil => simp [score,cost]
  | singleton => simp [score,cost]
  | cons_cons x y t _ ih => rw [score,cost,ih y,BitVec.ofInt_add]; rfl

theorem exact_score (z : V → V → ℤ) {n : ℕ} {p : List V}
    (h : (cost z p).natAbs < 2^(n+1+b)) :
    (score (encode (width n b) z) p).toInt = cost z p := by
  rw [modular]
  have le : ((cost z p).natAbs : ℤ) < (2:ℤ)^(n+1+b) := by exact_mod_cast h
  apply BitVec.toInt_ofInt_eq_self (by unfold width; omega)
  · simp only [width,Nat.add_sub_cancel]; omega
  simp only [width,Nat.add_sub_cancel]; omega

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {w : V → V → R} {r : R} {z : V → V → ℤ}

theorem select {T : List (List V)} {n : ℕ} (pos : 0 < r)
    (repr : ∀ x y, (z x y : R) = r*w x y)
    (lim : ∀ p ∈ T, (cost z p).natAbs < 2^(n+1+b)) :
    choose (encode (width n b) z) T = (pick w T,tests w T) := by
  induction T with
  | nil => rfl
  | cons p t ih =>
    have small : ∀ q ∈ t, (cost z q).natAbs < 2^(n+1+b) :=
      fun _ h => lim _ (List.mem_cons_of_mem _ h)
    have incumbent : (cost z (pick w t)).natAbs < 2^(n+1+b) := by
      by_cases e : pick w t = []
      · rw [e]; exact Nat.two_pow_pos _
      exact small _ (picked e)
    have cmp : cost z p ≤ cost z (pick w t) ↔ cost w p ≤ cost w (pick w t) := by
      rw [← Int.cast_le (R := R),scaled_walk repr,scaled_walk repr,mul_le_mul_iff_right₀ pos]
    rw [choose,ih small,tests]
    simp only [BitVec.sle_iff_toInt_le,exact_score z (lim p (by simp)),exact_score z incumbent,cmp]
    rfl

end PathDiscrepancy.Search.Word
