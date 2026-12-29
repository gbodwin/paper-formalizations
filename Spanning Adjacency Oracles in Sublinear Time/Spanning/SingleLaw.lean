import Spanning.SinglePrice

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)}
  {H : RAM.Heap} {B : Banks n L} {s : State (Vertex n)}

/-- Finite fair-bit implementation at a valid live bucket. The error
includes exhaustion of either the sampler or a bounded integer draw. -/
theorem one_sample (h : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (r : Register.Represents a.index B) (m : Models a M.store) (v : Machine.Valid M I s b)
    (live : (State.pool I.graph s b).Nonempty) :
    let j := 128*L
    let E := State.pool I.graph s b
    Legal I L (physical B a I.degree b (budget j)) ∧
    (∀ x : Coins j L, (run B a I b j x).2 ≤ 19000000*L^3) ∧
    ∀ g : Option (Edge n) → ℚ, (∀ x, 0 ≤ g x) → g none = 1 →
      average (fun x : Coins j L => g (run B a I b j x).1) ≤
        (∑ e ∈ E, g (some e)) / E.card + 1/(n:ℚ)^100 := by
  intro j E
  refine ⟨(physical_twin h z stage r I _).preserves (charged_legal h z I _),
    fun x => (run_work h z stage r I j x).trans (work_limit h),?_⟩
  intro g nn bad
  simp only [run_eq h z stage r,outcome m]
  exact (source_law v h.basic.2.2.1 live j g nn bad).trans (add_le_add le_rfl (slack h))

end Spanning.Memory.Single
