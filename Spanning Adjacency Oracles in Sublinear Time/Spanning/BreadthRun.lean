import Spanning.BreadthLoop

namespace Spanning.Breadth
open Finset
variable {n : ℕ}

def run (I : Input n) := loop I (n+n) ⟨∅,[],∅⟩ (List.finRange n)

theorem breadth_first (I : Input n) :
    Spans I.graph (run I).edges ∧ IsForest (run I).edges ∧
    (run I).edges.card ≤ n-1 ∧ (run I).events = 2*n+2*I.graph.card := by
  have h := loop_ok (n+n) (List.finRange n) (initial I)
    (fun v => .inr (List.mem_finRange v)) (by simp)
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  simpa [run,two_mul] using h.2.2.2

theorem solves (I : Input n) {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ε : K} (ep : 0 < ε) :
    Spans I.graph (run I).edges ∧ ((run I).edges.card:K) ≤ (1+ε)*n := by
  obtain ⟨s,_,c,_⟩ := breadth_first I
  exact ⟨s,(Nat.cast_le.mpr (c.trans (Nat.sub_le n 1))).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right ep.le))⟩

end Spanning.Breadth
