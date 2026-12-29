import Spanning.RowProgram
import Spanning.Batch

namespace Spanning.Random
open Finset Sampling Sampling.Machine
variable {A : Type} {n b L : ℕ} {I : Input n} {M : Machine n} {s : State (Vertex n)}

def runAt (I : Input n) (M : Machine n) (b L : ℕ) (next : Edge n → ℕ → Code A) :
    ℕ → ℕ → Code A
| 0, _ => .stop none
| t+1, i =>
  let retry := runAt I M b L next t
  row I M b i (fun e => next e t) (retry i) (newBin M L retry)

def draw (I : Input n) (M : Machine n) (b L : ℕ) (next : Edge n → ℕ → Code A) (t : ℕ) :=
  newBin M L (runAt I M b L next t)

def batch (I : Input n) (M : Machine n) (b L : ℕ) :
    (k : ℕ) → ((Fin k → Edge n) → ℕ → Code A) → ℕ → Code A
| 0, next, t => next Fin.elim0 t
| k+1, next, t =>
  draw I M b L (fun e => batch I M b L k (fun w => next (Lottery.push e w))) t

theorem one_law (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty)
    (loss : Option A → ℚ) (exhaust : loss none = 1)
    (next : Edge n → ℕ → Code A) (f : Edge n → ℕ → ℚ)
    (step : ∀ e ∈ State.pool I.graph s b, ∀ t, Program.ideal loss (next e t) = f e t)
    (t : ℕ) :
    Program.ideal loss (draw I M b L next t) = (actual v.data.group large live).run f t := by
  let a := actual v.data.group large live
  let trial := runAt I M b L next
  have helper : ∀ k, ∀ i ∈ a.bins, Program.ideal loss (trial k i) = a.runAt f k i := by
    intro k
    induction k with
    | zero =>
      intro i _
      exact exhaust
    | succ k ih =>
      intro i hi
      have start : Program.ideal loss (newBin M L (trial k)) = a.mean (a.runAt f k) := by
        rw [bin_eq v large live]
        exact sum_congr rfl fun j hj => congrArg (fun p => a.w j*p) (ih j hj)
      change Program.ideal loss (runAt I M b L next (k+1) i) = _
      rw [runAt,Lottery.runAt]
      rw [eval_row v large live hi]
      change Lottery.mix _ (Program.ideal loss (trial k i)) _ = _
      rw [ih i hi]
      apply congrArg (fun z => Lottery.mix z (a.runAt f k i) (a.accept i))
      apply sum_congr rfl
      intro e he
      rw [step e he k,start]
  rw [draw,bin_eq v large live]
  exact sum_congr rfl fun i hi => congrArg (fun p => a.w i*p) (helper t i hi)

theorem batch_law (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty)
    (loss : Option A → ℚ) (exhaust : loss none = 1)
    (k : ℕ) (next : (Fin k → Edge n) → ℕ → Code A) (f : (Fin k → Edge n) → ℕ → ℚ)
    (step : ∀ w ∈ tapes (State.pool I.graph s b) k, ∀ t, Program.ideal loss (next w t) = f w t)
    (t : ℕ) :
    Program.ideal loss (batch I M b L k next t) =
      (actual v.data.group large live).batch k f t := by
  induction k generalizing t with
  | zero => exact step Fin.elim0 (Fintype.mem_piFinset.mpr fun i => Fin.elim0 i) t
  | succ k ih =>
    rw [batch,Lottery.batch]
    apply one_law v large live loss exhaust
    intro e he t'
    exact ih _ _ (fun w hw => step _ (Lottery.in_tape.mpr ⟨he,hw⟩)) t'

end Spanning.Random
