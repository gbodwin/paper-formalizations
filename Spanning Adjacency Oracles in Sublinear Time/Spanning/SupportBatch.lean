import Spanning.FixedSupport
import Spanning.IntegerMachine

namespace Spanning.Random
open Sampling Sampling.Machine State Finset
variable {A : Type} {n L b : ℕ} {I : Input n} {s : State (Vertex n)} {M : Machine n}

theorem ideal_plus (f g : A → ℚ) (p : Program A) :
    Program.ideal (fun x => f x + g x) p = Program.ideal f p + Program.ideal g p := by
  induction p with
  | stop x => rfl
  | ask m pos next ih => simp only [Program.ideal,mean,ih,sum_add_distrib,add_div]

/-- A successful return must satisfy a property that holds after every
legal batch. The reference and test pay the same unit cost on exhaustion. -/
theorem zero_on_batch (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty)
    (loss : Option A → ℚ) (base : loss none = 0)
    (k : ℕ) (next : (Fin k → Edge n) → ℕ → Code A)
    (step : ∀ w ∈ tapes (State.pool I.graph s b) k, ∀ t, Program.ideal loss (next w t) = 0)
    (t : ℕ) : Program.ideal loss (batch I M b L k next t) = 0 := by
  let unit : Option A → ℚ := fun _ => 1
  let f := fun w t => Program.ideal unit (next w t)
  have a := batch_law v large live unit rfl k next f (fun _ _ _ => rfl) t
  have u : (fun x => loss x + unit x) none = 1 := by simp only [base,zero_add,unit]
  have c := batch_law v large live (fun x => loss x + unit x) u k next f (fun w h j => by
    simp only [ideal_plus loss unit,step w h j,zero_add,f]) t
  rw [ideal_plus loss unit,a] at c
  exact add_right_cancel (c.trans (zero_add _).symm)

end Spanning.Random
