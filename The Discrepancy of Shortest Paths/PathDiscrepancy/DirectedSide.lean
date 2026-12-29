import PathDiscrepancy.Retained

/-! Table 2, p. 5. Ordinary edge coloring on **directed** bipartite graphs.
Each arc is colored by the side of its tail. Reverse arcs have opposite signs.
This construction gives no single well-defined sign to an undirected edge. -/
namespace PathDiscrepancy
variable {V : Type*}

theorem tail_alternates {a : V → V → Prop} (side : V → Bool)
    (bip : ∀ u v, a u v → side u ≠ side v) (p : List V) (hp : p.IsChain a) :
    alternating (fun e : V × V => side e.1) (pairs p) := by
  induction p with
  | nil => exact .nil
  | cons x t ih =>
    cases t with
    | nil => exact .nil
    | cons y t =>
      obtain ⟨xy,rest⟩ := List.isChain_cons_cons.mp hp
      cases t with
      | nil => exact .singleton _
      | cons z b =>
        rw [pairs,pairs]
        exact List.isChain_cons_cons.mpr ⟨bip x y xy, ih rest⟩

theorem directed_bipartite_edges [DecidableEq V] {a : V → V → Prop} (side : V → Bool)
    (bip : ∀ u v, a u v → side u ≠ side v) :
    ∃ c : V × V → Bool, ∀ p : List V, p.Nodup → p.IsChain a →
      |∑ e ∈ (pairs p).toFinset, sign (c e)| ≤ 1 := by
  refine ⟨fun e => side e.1, fun p nd hp => ?_⟩
  have h := (alternatingBound _ _ (tail_alternates side bip p hp)).1
  rw [score, ← List.sum_toFinset _ (pairs_nodup nd)] at h
  exact h

end PathDiscrepancy
