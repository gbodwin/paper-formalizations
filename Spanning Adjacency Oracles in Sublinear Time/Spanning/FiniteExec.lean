import Spanning.FiniteBatch

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU
variable {n L R : ℕ}

theorem legal_execute (I : Input n) (h : Limits n L R) (o : Order n)
    (j fuel b : ℕ) (a : Live (Vertex n)) (H : RAM.Heap) (d u t : ℕ) (z : Safe a H b L fuel) :
    Legal I L (CPU.execute I.degree o L R j fuel b a H d u t) := by
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  induction fuel generalizing b a H d u t with
  | zero => rw [CPU.execute,Legal,Meter.endRun,Legal]; trivial
  | succ fuel ih =>
    rw [CPU.execute,Legal]
    by_cases yes : b < L
    · simp only [ite_eq_left yes,Legal]
      by_cases mass : 0 < (header a.index 0 L).val.mass
      · rw [ite_eq_left mass]
        refine legal_batch h z ?_ _ _ (by trivial) _
        intro e q r
        rw [Legal,(maintain_spec a I.degree o b H e small h.nLarge).1]
        obtain ⟨ok,link⟩ := update_cells z.live h.nLarge I o yes r
        apply ih
        exact next_cells z ok (tree_cells z.heap e)
          (by split <;> omega) link (RAM.update_cost H e)
      · rw [ite_eq_right mass,Legal,(rebuild_spec a I.degree o (b+1) small h.nLarge).1]
        apply ih
        exact next_cells z (refill_cells z.live h.nLarge I _ o) z.heap yes
          (Nat.le_add_right ..) (Nat.le_add_right ..)
    · rw [ite_eq_right yes,Legal,Meter.endRun,Legal]
      trivial

def program (hn : 2 ≤ n) (L R : ℕ) (I : Input n) :=
  let o := Port.canonical hn
  let first := rebuild L (blank o.base) I.degree o 0
  CPU.execute I.degree o L R (L*99) (n+L) 0 first.val RAM.nilHeap
    0 (2*n) (verticesTried n L R)

theorem legal_program (I : Input n) (hn : 2 ≤ n) (h : Limits n L R) :
    Legal I L (program hn L R I) := by
  have small : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  let o := Port.canonical hn
  have eq := (rebuild_spec (blank o.base) I.degree o 0 small hn).1
  change (rebuild L (blank (Port.canonical hn).base) I.degree (Port.canonical hn) 0).val =
    startLive (Port.canonical hn) I.degree at eq
  simp only [program,eq]
  exact legal_execute I h _ _ _ _ _ _ _ _ _ (first_cells hn I (Port.canonical hn) L)

end Spanning.Memory.Register
