import Spanning.EvenMap
import Spanning.ShuffleScan

namespace Spanning.Shuffle
open Finset
variable {n : ℕ}

def factor (d k : ℕ) := (min k d).factorial * (d-min k d).factorial

theorem balanced (I : Input n) (k : ℕ) (v : Vertex n) :
    EvenMap (tapes I v) (draw (nb I.graph v) k)
      (fun t => (sample I v k t).out.toFinset) (factor (I.degree v) k) :=
  ⟨Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun _ h => (sample_ok h k).2.2.2,fun _ h => sample_count h⟩

def allTapes (I : Input n) := Fintype.piFinset (tapes I)

def batch (I : Input n) (k : ℕ) (t : Vertex n → List ℕ) :=
  fun v => (sample I v k (t v)).out.toFinset

theorem uniform_batch (I : Input n) (k : ℕ) :
    EvenMap (allTapes I) (pool I.graph k) (batch I k) (∏ v, factor (I.degree v) k) :=
  EvenMap.parallel (balanced I k)

theorem batch_live (I : Input n) : (allTapes I).Nonempty := by
  apply card_pos.mp
  rw [(uniform_batch I 0).count]
  exact Nat.mul_pos (card_pos.mpr (pool_live ..)) (uniform_batch I 0).pos

theorem batch_reads (I : Input n) (k : ℕ) {t : Vertex n → List ℕ} (ht : t ∈ allTapes I) :
    (∑ v, (sample I v k (t v)).queries) ≤ n*k := by
  apply le_trans (sum_le_sum (g := fun _ => k) ?_)
  · simp [Vertex]
  intro v _
  rw [(sample_ok (Fintype.mem_piFinset.mp ht v) k).2.2.1]
  exact min_le_left _ _

end Spanning.Shuffle
