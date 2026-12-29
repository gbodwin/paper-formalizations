import Prices
import GreedyShortcuts.ChainCoverFlowResidual
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths
open LinearDistancePreservers.ConsistentTiebreaking
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {k r : ℕ}

theorem slack (ac : Acyclic G) (f : Flow G k r) (lt : r < k) (x y : Vertex V) :
    f.amount x y < k := by
  obtain ⟨P,path,total⟩ := f.encodesUnitPaths ac
  rw [total]
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    traverse_le_one (path i).1 x y)
  simpa using lt_of_le_of_lt le (by simpa using lt)

theorem mark_reverse (f : Flow G k r) (v : V)
    (pos : 0 < f.amount (Vertex.entry v) (Vertex.mark v)) :
    0 < f.amount (Vertex.mark v) (Vertex.exit v) := by
  have h := f.balance (Vertex.mark v)
  simp only [Vertex.mark,reduceCtorEq,ite_false,add_zero] at h
  change (∑ y, f.amount (Vertex.mark v) y) = ∑ y, f.amount y (Vertex.mark v) at h
  have lower := Finset.single_le_sum (f:=fun y => f.amount y (Vertex.mark v))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Vertex.entry v))
  rw [← h,Finset.sum_eq_single (Vertex.exit v)] at lower
  · exact pos.trans_le lower
  · exact fun y _ ne => f.amount_eq_zero (fun he => ne ((edge_out_of_mark G y v).mp he))
  · simp

/-- Before every requested augmentation all split vertices, including
saturated marks, are reachable. No potential convention for infinity is needed. -/
theorem connected (ac : Acyclic G) (f : Flow G k r) (lt : r < k) (x : Vertex V) :
    Reachable f.residual .source x := by
  have room (a b : Vertex V) (e : capacity G k a b = k) :
      Reachable f.residual a b :=
    reachable_edge (Or.inl (show f.amount a b < capacity G k a b by rw [e];exact slack ac f lt a b))
  cases x with
  | source => exact reachable_refl _ _
  | sink =>
    apply room
    simp [capacity,ChainCoverFlow.edge,markInput,markOutput,Vertex.entry,Vertex.mark]
  | part v p =>
    have a : Reachable f.residual .source (Vertex.entry v) := by
      apply room
      simp [capacity,ChainCoverFlow.edge,markInput,markOutput,Vertex.entry,Vertex.mark]
    have b : Reachable f.residual .source (Vertex.bypass v) := by
      apply reachable_trans a
      apply room
      simp [capacity,ChainCoverFlow.edge,markInput,markOutput,Vertex.entry,Vertex.bypass,Vertex.mark]
    have z : Reachable f.residual .source (Vertex.exit v) := by
      apply reachable_trans b
      apply room
      simp [capacity,ChainCoverFlow.edge,markInput,markOutput,Vertex.entry,Vertex.bypass,Vertex.exit,Vertex.mark]
    cases p with
    | entry => exact a
    | bypass => exact b
    | exit => exact z
    | mark =>
      change Reachable f.residual .source (Vertex.mark v)
      rcases Nat.eq_zero_or_pos (f.amount (Vertex.entry v) (Vertex.mark v)) with h|h
      · exact reachable_trans a (reachable_edge (Or.inl (by rw [capacity_into_mark,h];decide)))
      exact reachable_trans z (reachable_edge (Or.inr (mark_reverse f v h)))
end ShortcutRAM.Dense
