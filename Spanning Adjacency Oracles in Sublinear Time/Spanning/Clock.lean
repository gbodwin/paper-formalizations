import Spanning.ScalarOracle

namespace Spanning.Memory.CPU
variable {A : Type}

/-- One transition per charged operation, with suspended continuations.
The monitor can stop mid-block. A completed failure is distinct from
a time limit when the result type is itself optional. -/
inductive Steps (A : Type)
| done (value : A)
| step (rest : Unit → Steps A)

namespace Steps

def delay : ℕ → (Unit → Steps A) → Steps A
| 0, next => next ()
| k+1, next => .step (fun _ => delay k next)

def finish : Steps A → A × ℕ
| done a => (a,0)
| step rest => let y := finish (rest ()); (y.1,y.2+1)

def run : ℕ → Steps A → Option A × ℕ
| _, done a => (some a,0)
| 0, step _ => (none,0)
| k+1, step rest => let y := run k (rest ()); (y.1,y.2+1)

theorem within (k : ℕ) (p : Steps A) : (run k p).2 ≤ k := by
  induction k generalizing p with
  | zero => cases p <;> exact le_rfl
  | succ k ih =>
    cases p with
    | done => exact Nat.zero_le _
    | step rest => exact Nat.succ_le_succ (ih (rest ()))

theorem enough (p : Steps A) (k : ℕ) (ok : (finish p).2 ≤ k) :
    run k p = (some (finish p).1,(finish p).2) := by
  induction p generalizing k with
  | done a => cases k <;> rfl
  | step rest ih =>
    rw [finish] at ok ⊢
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ok)
    | succ k =>
      rw [run,ih () k (Nat.le_of_succ_le_succ ok)]

theorem delay_finish (k : ℕ) (next : Unit → Steps A) :
    finish (delay k next) = ((finish (next ())).1,(finish (next ())).2+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [delay,finish,ih]; rfl

end Steps
end Spanning.Memory.CPU
