import Spanning.BreadthRun

namespace Spanning.Breadth
open Finset
variable {n : ℕ} {G H : Graph (Vertex n)}

/-- Minimal by inclusion among spanning subgraphs of G. -/
def Minimal (G H : Graph (Vertex n)) :=
  Spans G H ∧ ∀ J ⊆ H, Spans G J → J = H

theorem edge_cut (e : Edge n) (p : ¬Reach (H.erase e) e.1 e.2) :
    ∃ c : Vertex n → Bool, c e.1 ≠ c e.2 ∧
      ∀ f ∈ H, f ≠ e → c f.1 = c f.2 := by
  classical
  refine ⟨fun v => decide (Reach (H.erase e) e.1 v),by simp [Reach.refl,p],?_⟩
  intro f a b
  have r : Reach (H.erase e) f.1 f.2 := .edge (mem_erase.mpr ⟨b,a⟩)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.trans r,fun h => h.trans r.symm⟩

theorem minimal_iff (s : Spans G H) : Minimal G H ↔ IsForest H := by
  constructor
  · intro h e m
    apply edge_cut
    intro join
    have p : Spans G (H.erase e) := by
      refine ⟨Subset.trans (erase_subset _ _) s.1,fun u v => ⟨fun r => ?_,
        fun r => r.mono (Subset.trans (erase_subset _ _) s.1)⟩⟩
      apply ((s.2 u v).mp r).lift
      intro f hf
      by_cases a : f = e
      · subst f
        exact join
      exact .edge (mem_erase.mpr ⟨a,hf⟩)
    exact (notMem_erase e H) ((h.2 _ (erase_subset _ _) p).symm ▸ m)
  · intro f
    refine ⟨s,fun J sub spans => Subset.antisymm sub ?_⟩
    intro e m
    by_contra g
    have reach := (spans.2 _ _).mp (Reach.edge (s.1 m))
    apply indispensable f m
    exact reach.mono (fun i hi => mem_erase.mpr ⟨fun eq => g (eq ▸ hi),sub hi⟩)

theorem fifo_minimal (I : Input n) : Minimal I.graph (run I).edges :=
  (minimal_iff (breadth_first I).1).mpr (breadth_first I).2.1

end Spanning.Breadth
