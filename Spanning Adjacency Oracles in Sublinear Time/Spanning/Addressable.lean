import Spanning.Only

namespace Spanning.Random
open Sampling Sampling.Machine State RAM
variable {n : ℕ}

def Addressable (B : ℕ) (x : Result n) :=
  x.code.mem.top ≤ B ∧ ∃ t, denotes x.code.mem x.code.mem.top t (height n)

theorem safe_execute (I : Input n) (o : Order n) (L R j fuel b : ℕ)
    (m : Machine n) (H : Heap) (d u t B : ℕ)
    (a : denotes H H.top m.bits (height n)) (cap : H.top+fuel*(height n+1) ≤ B) :
    Only (Addressable B) (Random.execute I o L R j fuel b m H d u t) := by
  induction fuel generalizing b m H d u t with
  | zero => exact ⟨by simpa using cap,m.bits,a⟩
  | succ k ih =>
    rw [Nat.succ_mul] at cap
    rw [Random.execute]
    split
    · split
      · apply only_batch
        intro w t'
        let e := scanTape m b w
        have cost := RAM.update_cost H (scanTape m b w)
        exact ih _ _ _ _ _ _ (RAM.update_ok a I o b e) (by omega)
      · exact ih (b+1) (m.reindex I o b) H _ _ _ a (by omega)
    · exact ⟨by change H.top ≤ B; omega,m.bits,a⟩

theorem protocol_safe (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n)
    {x : Result n} (out : ((Port.protocol hn L R a).run I).1 = some x) :
    Addressable ((n+L)*(height n+1)) x := by
  rw [Port.protocol_eq] at out
  apply fixed_only a _ out
  exact safe_execute I _ _ _ _ _ _ _ _ _ _ _ _ (nil_ok _) (by simp [nilHeap])

end Spanning.Random
