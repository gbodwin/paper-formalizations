import Spanning.StageBase
import Spanning.Cache

namespace Spanning.Stage.Start
open Memory.CPU Multi Color Finset
variable {n : ℕ}

def powerCost (m : Mode) (x : ℕ) : Memory.CPU.Task ℕ := do
  let sq ← (⟨x*x,1⟩ : Memory.CPU.Task ℕ)
  let useCube ← test (match m with | .three => false | .five => true)
  (⟨if useCube then sq*x else sq,1⟩ : Memory.CPU.Task ℕ)

theorem power_eval (m : Mode) (x : ℕ) :
    (powerCost m x).val = x^degreePower m ∧ (powerCost m x).steps = 3 := by
  cases m <;> simp [powerCost,test,degreePower,pow_succ]

def count (n : ℕ) (m : Mode) : ℕ → Memory.CPU.Task ℕ
| 0 => do jump; pure 0
| k+1 => do
  let a ← count n m k
  let p ← powerCost m k
  let b ← lt p n
  let mark ← test b
  let z ← add a (if mark then 1 else 0)
  iterate
  pure z

theorem count_prefix (n : ℕ) (m : Mode) (k : ℕ) :
    (count n m k).val = ((range k).filter fun a => a^degreePower m < n).card ∧
    (count n m k).steps = 9*k+1 := by
  induction k with
  | zero => simp [count,jump]
  | succ k ih =>
    simp only [count,seq_val,seq_steps,ret_val,ret_steps,lt,test,add,iterate,
      (power_eval m k).1,(power_eval m k).2,decide_eq_true_eq,ih.1,ih.2]
    refine ⟨?_,by omega⟩
    rw [range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
    · rw [Nat.add_zero]

theorem count_run (hn : 2 ≤ n) (m : Mode) :
    (count n m n).val = base m n ∧ (count n m n).steps ≤ (findBase n m).steps := by
  obtain ⟨e,t⟩ := count_prefix n m n
  exact ⟨e.trans (find_base hn m),by change _ ≤ 10*n+3; omega⟩

end Spanning.Stage.Start
