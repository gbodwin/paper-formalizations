import Spanning.LevelReady
import Spanning.LevelSample
import Spanning.DictPrep

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

/-- Each past row is an array of n optional cluster identifiers.
The first row in which a vertex disappears determines its limit. -/
structure Trace (n : ℕ) where
  rows : ℕ → Labels n
  limit : Vertex n → ℕ

def widthAt (t : ℕ) := ∑ v, (p.sample t v).length
def reads (t : ℕ) := ∑ i ∈ range t, widthAt p i

/-- One full sampled-list scan per active vertex determines the first
marked neighbor using the old labels. The charge includes storing the
new row, finalization times and the mark bits. -/
def trace : ℕ → Memory.CPU.Task (Trace n)
| 0 => ⟨⟨fun _ => some,fun _ => 0⟩,8*n+4⟩
| t+1 =>
  let h := trace t
  let a := h.val.rows t
  let b := advance p t a
  let d := fun v => if a v ≠ none ∧ b v = none then t else h.val.limit v
  ⟨⟨Function.update h.val.rows (t+1) b,d⟩,h.steps+48*n+16*widthAt p t+9⟩

theorem trace_rows (t : ℕ) :
    ∀ i ≤ t, (trace p t).val.rows i = start p i := by
  induction t with
  | zero =>
    intro i le
    obtain rfl := Nat.eq_zero_of_le_zero le
    rfl
  | succ t ih =>
    intro i hi
    rw [trace]
    dsimp only
    by_cases eq : i = t+1
    · subst i
      rw [Function.update_self,ih t le_rfl,start]
    · rw [Function.update_of_ne eq,ih i (by omega)]

theorem trace_limit (t : ℕ) (v : Vertex n) :
    stop p v < t → (trace p t).val.limit v = stop p v := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro h
    rw [trace]
    dsimp only
    rw [trace_rows p t t le_rfl,← start]
    split
    · exact ((finalized_iff p).mpr (by assumption)).symm
    · rename_i hno
      have ne := (finalized_iff p (t := t) (v := v)).not.mpr hno
      exact ih (by omega)

theorem trace_steps (t : ℕ) :
    (trace p t).steps = 8*n+4+t*(48*n+9)+16*reads p t := by
  induction t with
  | zero => simp [trace,reads]
  | succ t ih =>
    rw [trace]
    dsimp only
    rw [ih,reads,reads,sum_range_succ]
    ring

theorem reads_total {k : ℕ} (I : Input n) (a : Tape n k) :
    reads (plan I a) (k+1) = sampled I a := by
  rw [reads,← Fin.sum_univ_eq_sum_range]
  rfl

end Spanning.Levels
