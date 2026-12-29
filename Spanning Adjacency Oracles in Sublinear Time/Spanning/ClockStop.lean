import Spanning.ClockRun

namespace Spanning.Memory.CPU
open Sampling Sampling.Machine Random
variable {n L R : ℕ}

def boot (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  Steps.delay (15*n+12+first.steps) fun _ =>
    stream I (execute I.degree o L R (L*99) (n+L) 0 first.val RAM.nilHeap
      0 (2*n) (verticesTried n L R)) a

theorem full (hn : 2 ≤ n) (a : Port.Tape n L R) (I : Input n) :
    (boot hn L R a I).finish = preprocess hn L R a I := by
  simp only [boot,Steps.delay_finish,preprocess,stream_spec]

/-- Replay the same execution for each pair, with three operations
per transition for the timer and one for the instruction. The terminal
test and result case cost three. -/
def limited (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let t := Steps.run (allowance n L R) (boot hn L R a I)
  (t.1.join,4*t.2+3)

theorem limited_cost (hn : 2 ≤ n) (a : Port.Tape n L R) (I : Input n) :
    (limited hn L R a I).2 ≤ 4*allowance n L R+3 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Steps.within _ _)) _

theorem no_timeout (hn : 2 ≤ n) (a : Port.Tape n L R) (I : Input n)
    (h : (preprocess hn L R a I).2 ≤ allowance n L R) :
    (limited hn L R a I).1 = (preprocess hn L R a I).1 := by
  have b : (boot hn L R a I).finish.2 ≤ allowance n L R := by rwa [full]
  simp only [limited,Steps.enough _ _ b,full]
  rfl

end Spanning.Memory.CPU
