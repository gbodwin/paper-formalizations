import Spanning.MeterLoop
import Spanning.MeterRun

namespace Spanning.Memory.Meter
open Sampling Sampling.Machine Random
variable {n L R : ℕ}

def counted (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  let o := Port.canonical hn
  run I (loop I.degree o L R (L*99) (n+L) 0 (startLive o I.degree)
    RAM.nilHeap 0 (2*n) (verticesTried n L R)) (2*n) a

theorem counted_eq (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :
    (counted hn L R a I).1 = ((fast hn L R a).run I).1 := by
  simp only [counted,output,erase_loop,fast,Port.degrees_eq]

theorem count_le (hn : 2 ≤ n) (a : Port.Tape n L R) (I : Input n)
    {x : Result n} (ok : (counted hn L R a I).1 = some x) :
    (counted hn L R a I).2 ≤ (n+L+5*verticesTried n L R+1)+x.changes := by
  unfold counted at ok ⊢
  apply run_bound _ _ _ _ (cap := fun y : Result n => n+L+5*verticesTried n L R+1+y.changes)
    _ ok
  apply track_loop
  omega

theorem visit_cap (hn : 2 ≤ n) (lp : 0 < L) (a : Port.Tape n L R) (I : Input n)
    {x : Result n} (ok : (counted hn L R a I).1 = some x)
    (u : x.changes ≤ changesBound n L) :
    (counted hn L R a I).2 ≤ 2*envelope n L R := by
  have h := count_le hn a I ok
  have l : n+L ≤ (n+L)*L := Nat.le_mul_of_pos_right _ lp
  have q : 5*verticesTried n L R ≤ verticesTried n L R*(2*L+5) := by
    rw [Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold envelope
  omega

end Spanning.Memory.Meter
