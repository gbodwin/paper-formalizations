import SearchBits
/-! Unit-cost rational arithmetic for eager dense tables.
Comparisons and bookkeeping are counted separately from scalar arithmetic. -/
namespace Arithmetic
open Sketch Notes
variable {m n : ℕ}

/-- Multiply each entry and add it to its row accumulator. Sum the rows.
Both kinds of accumulator start at zero. -/
def dotCost (m n : ℕ) := m * (2*n+1)
def lineCost (m n : ℕ) := 2 * dotCost m n + 1 + m*n
def unitCost (m n : ℕ) := lineCost m n + m*n

/-- Eager evaluation convention. Charge a line for the head and each
remaining direction, a subtraction per swept direction and one final add. -/
def meter (A : Q m n) : ℕ → List (Q m n) → Q m n × ℕ
  | 0,_ => (0,0)
  | _+1,[] => (0,0)
  | k+1,D::L =>
    let t := meter A k (sweep D L)
    (line A D + t.1, lineCost m n + L.length * (lineCost m n + m*n) + t.2 + m*n)

def perFit (m n k : ℕ) := k * (k+1) * unitCost m n / 2

theorem meter_spec (A : Q m n) (k : ℕ) (L : List (Q m n)) (h : L.length = k) :
    (meter A k L).1 = fit A k L ∧ 2 * (meter A k L).2 = k * (k+1) * unitCost m n := by
  induction k generalizing L with
  | zero => simp [meter,fit]
  | succ k ih =>
    cases L with
    | nil => simp at h
    | cons D L =>
      have hl : L.length = k := by simpa using h
      obtain ⟨he,hc⟩ := ih (sweep D L) (by simp [sweep,hl])
      simp only [meter,fit,he,hl,true_and]
      unfold unitCost at hc ⊢
      linear_combination hc

theorem measured (A : Q m n) {k : ℕ} {L : List (Q m n)} (hl : L ∈ tuples m n k) :
    (meter A k L).2 = perFit m n k := by
  have h := (meter_spec A k L (mem_tuples.mp hl).1).2
  unfold perFit
  omega

/-- Scan charges both squared norms for every candidate, including ties. -/
def scanCost (A : Q m n) (k : ℕ) (Ls : List (List (Q m n))) :=
  (Ls.map fun L => (meter A k L).2 + 2 * dotCost m n).sum

def searchCost (m n k : ℕ) := price m n k * (perFit m n k + 2 * dotCost m n)

theorem search_cost (A : Q m n) (k : ℕ) :
    scanCost A k (tuples m n k) = searchCost m n k := by
  have aux (Ls : List (List (Q m n))) (h : ∀ L ∈ Ls, L ∈ tuples m n k) :
      scanCost A k Ls = Ls.length * (perFit m n k + 2 * dotCost m n) := by
    induction Ls with
    | nil => simp [scanCost]
    | cons L Ls ih =>
      obtain ⟨hl,hs⟩ := List.forall_mem_cons.mp h
      simp only [scanCost,List.map_cons,List.sum_cons,List.length_cons,measured A hl]
      unfold scanCost at ih
      rw [ih hs,Nat.succ_mul Ls.length,Nat.add_comm]
  rw [aux _ (fun _ h => h),count]
  rfl

/-- Sum of search charges across every accepted stage plus the final test.
This recurrence excludes residual subtraction, threshold arithmetic and updates. -/
def charges (m n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => charges m n f i + searchCost m n (f (steps f i))

theorem constant_charges (m n k i : ℕ) :
    charges m n (fun _ => k) i = i * searchCost m n k := by
  induction i with
  | zero => simp [charges]
  | succ i ih => rw [charges,ih,Nat.succ_mul]
end Arithmetic
