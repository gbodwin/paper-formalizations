import Spanning.GroupMean

namespace Spanning.Random
open Finset Sampling
variable {V : Type} [DecidableEq V] {S : Finset V} {p : Packed V} {d : V → ℕ}

theorem slot_mean (ok : p.Valid S d) (pos : 0 < p.count) {B : ℕ} (bp : 0 < B)
    (f : V → ℚ) (retry : ℚ) :
    mean p.count (fun i => mean B (fun t => if t < d (p.slot i) then f (p.slot i) else retry)) =
      (∑ x ∈ S, oneSlot p B d x * f x) + (1-∑ x ∈ S, oneSlot p B d x)*retry := by
  let w := fun x => ((slots p x).card : ℚ)/p.count
  have inside := fun i (h : i < p.count) => (ok.read i h).1
  have norm : ∑ x ∈ S, w x = 1 := by
    have eq := mean_fibers S p.slot (fun _ => 1) inside
    have a : (p.count : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    simpa [mean,div_self a,w,slots] using eq.symm
  rw [mean_fibers S p.slot (fun x => mean B (fun t => if t < d x then f x else retry)) inside]
  rw [← norm,← sum_sub_distrib,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [threshold_mean bp]
  unfold Lottery.mix oneSlot w slots
  ring

end Spanning.Random
