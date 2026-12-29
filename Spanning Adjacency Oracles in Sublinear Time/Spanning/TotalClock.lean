import Spanning.TotalReader

namespace Spanning.Total
open Memory Memory.CPU Memory.Register Memory.Bounds Random
variable {n L R : ℕ}

theorem finished {A : Type} (t : Steps A) (k : ℕ) {a : A}
    (e : (t.run k).1 = some a) : t.finish.1 = a := by
  induction t generalizing k with
  | done b => cases k <;> exact Option.some.inj e
  | step next ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih () k e

def run (hn : 2 ≤ n) (R : ℕ) (init : Initial n L) (old : Banks n L)
    (z : Port.Tape n L R) (I : Input n) : CPU.Task (Store n) :=
  let t := Steps.run (CPU.allowance n L R) (physicalStart hn R init old z I)
  ⟨t.1.join,4*t.2+3⟩

theorem finish_eq (hn : 2 ≤ n) (h : Limits n L R) (init : Initial n L)
    (old : Banks n L) (z : Port.Tape n L R) (I : Input n) :
    (physicalStart hn R init old z I).finish = physicalRun hn R init old z I := by
  rw [physical_start hn h,banks_start hn h,CPU.full,physical_eq hn h,banksRun_eq hn h]

theorem exact_hit (hn : 2 ≤ n) (h : Limits n L R) (init : Initial n L) (old : Banks n L)
    (z : Port.Tape n L R) (I : Input n) {x : Random.Result n}
    (hit : (run hn R init old z I).val = some x) :
    (physicalRun hn R init old z I).1 = some x := by
  let t := physicalStart hn R init old z I
  let k := CPU.allowance n L R
  change (Steps.run k t).1.join = some x at hit
  rw [← finish_eq hn h]
  cases e : (Steps.run k t).1 with
  | none => simp [e] at hit
  | some o =>
    rw [e] at hit
    exact (finished t k e).trans hit

theorem faithful (hn : 2 ≤ n) (h : Limits n L R) (init : Initial n L) (old : Banks n L)
    (z : Port.Tape n L R) (I : Input n)
    (ok : (physicalRun hn R init old z I).2 ≤ CPU.allowance n L R) :
    (run hn R init old z I).val = (physicalRun hn R init old z I).1 := by
  rw [← finish_eq hn h] at ok ⊢
  simp only [run,Steps.enough _ _ ok]
  rfl

theorem clock_cost (hn : 2 ≤ n) (R : ℕ) (init : Initial n L)
    (old : Banks n L) (z : Port.Tape n L R) (I : Input n) :
    (run hn R init old z I).steps ≤ 4*CPU.allowance n L R+3 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Steps.within ..)) _

end Spanning.Total
