import Spanning.TrieReady
import Spanning.RootRun

namespace Spanning.Price
open Regular
variable {n D₀ : ℕ} {I : Input n} {K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [FloorSemiring K] {D C r : K}

theorem run_safe (I : Input n) (m : Mode) (p : 0 < D₀) (c t : ℕ)
    (x : Shuffle.Coins n c t) : ready (run I m p c t x).val := by
  unfold run
  dsimp only
  split
  · intro y e
    contradiction
  · rename_i w _
    exact Prepare.assemble_ready m (names I D₀ c w.1).val
      (collect I (Color.samples n c t) w.2 (List.finRange n)).val

theorem real_safe (m : Mode) (p : Parameters I.graph D C r) (x : Seed n C r) :
    ready (runReal m p x).val := by
  unfold runReal
  split
  · intro y e
    contradiction
  · exact run_safe I m (margins p).2.1 ⌈C⌉₊ ⌈r⌉₊ x

theorem real_answers (m : Mode) (p : Parameters I.graph D C r) (x : Seed n C r) :
    ∃ H ⊆ I.graph, Decodes m I (runReal m p x).val H :=
  decodes_any m I _ (real_safe m p x)

theorem root_answers (m : Mode) (p : Band I.graph D C) (rp : 1 ≤ r) (x : Seed n C r) :
    ∃ H ⊆ I.graph, Decodes m I (runRoot m p rp x).val H := by
  apply decodes_any
  unfold runRoot
  split
  · rename_i h
    exact real_safe m (applicable p rp h) x
  · intro y e
    contradiction

end Spanning.Price
