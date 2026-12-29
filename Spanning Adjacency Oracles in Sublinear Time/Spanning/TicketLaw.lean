import Spanning.GroupMean
import Spanning.Vacant

namespace Spanning.Random
open Sampling Sampling.Machine Finset
variable {n L b : ℕ} {m : Machine n} {I : Input n} {s : State (Vertex n)}

def readBin (m : Machine n) (L z : ℕ) :=
  (scan (weightsAt m.store.index) z L).bucket.getD 0

theorem bin_inside (v : Machine.Valid m I s b) (large : n ≤ 2^L)
    {z : ℕ} (hz : z < m.massAt L) :
    let i := readBin m L z
    i ∈ indices (vertices s b) I.degree ∧
      locate (weightsAt m.store.index) z L = some i := by
  obtain ⟨_,_,i,_,eq,band,_⟩ := v.reads large hz
  obtain ⟨x,h⟩ := band.live
  unfold readBin
  rw [eq]
  simp only [Option.getD_some]
  rw [scan_eq] at eq
  exact ⟨mem_image.mpr ⟨x,(mem_filter.mp h).1,(mem_filter.mp h).2⟩,eq⟩

theorem bins_law (v : Machine.Valid m I s b) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) (f : ℕ → ℚ) :
    mean (m.massAt L) (fun z => f (readBin m L z)) =
      (actual v.data.group large live).mean f := by
  rw [mean_fibers _ _ _ (fun _ h => (bin_inside v large h).1)]
  unfold Lottery.mean
  apply sum_congr rfl
  intro i _
  let w := weightsAt m.store.index
  have eq : ((range (m.massAt L)).filter fun z => readBin m L z = i) =
      ((range (m.massAt L)).filter fun z => locate w z L = some i) := by
    ext z
    by_cases h : z < m.massAt L
    · have a : locate w z L = some (readBin m L z) := (bin_inside v large h).2
      simp only [mem_filter,a,Option.some.injEq]
    · simp [h]
  rw [eq,show m.massAt L = cumulative w L by simp [massAt,scan_eq,w]]
  rfl

end Spanning.Random
