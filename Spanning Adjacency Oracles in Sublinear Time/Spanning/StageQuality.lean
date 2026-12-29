import Spanning.StageTime
import Spanning.StageBound
import Spanning.GeneralLaw

namespace Spanning.Stage
open Multi Scan GeneralRead Finset
variable {n : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d s t : K}

def Joint (I : Input n) (hn : 2 ≤ n) (m : Mode) (k : ℕ) (d s t : K)
    (Q : Graph (Vertex n) → Prop) (z : Seeds I m k) :=
  let q := loop I hn m k z
  (q.steps:K) ≤ runtime n d (cutoff I hn m) s t ∧ ∃ H, Checks m I q.val H ∧ Q H

theorem consequence (I : Input n) (hn : 2 ≤ n) (m : Mode) (k : ℕ)
    (sp : 0 ≤ s) (root : s^2 = d) (avg : (volume I.graph:K) = n*d)
    (rt : (k:K) ≤ t) (Q : Graph (Vertex n) → Prop)
    (cert : ∀ H, property I.graph hn m k H → Q H) :
    rare (n^92) (Joint I hn m k d s t Q) := by
  apply (all_layers I hn m k).weaken
  intro z ok
  obtain ⟨H,h,g⟩ := loop_graph ok
  exact ⟨loop_time sp root avg rt ok,H,h,cert _ g⟩

end Spanning.Stage
