import PathDiscrepancy.TreeColor
/-! Lemma 7.2. The lower bound needs a nonempty column on a path.
For an edge, take its two-vertex path. There is no such column in the
one-vertex tree. -/
namespace PathDiscrepancy.Tree
open Finset
variable {V : Type*} [DecidableEq V] {a : V → V → Prop}

theorem singleton {X : Type*} [DecidableEq X] (x : X) (A : Finset X)
    (m : x ∈ A) (c : X → Bool) : |linearAnswer {x} A c| = 1 := by
  cases e : c x <;> simp [linearAnswer,incidence,m,e,sign]

theorem vertex_lower (a : V → V → Prop) (x : V) :
    ∃ Y : Finset V, ∀ c : V → Bool, ∃ p : List V, p.Nodup ∧ p.IsChain a ∧
      |linearAnswer Y p.toFinset c| = 1 :=
  ⟨{x},fun c => ⟨[x],by simp,.singleton _,singleton x _ (by simp) c⟩⟩

theorem edge_lower {x y : V} (adj : a x y) (ne : x ≠ y) :
    ∃ Y : Finset (Sym2 V), ∀ c : Sym2 V → Bool, ∃ p : List V, p.Nodup ∧ p.IsChain a ∧
      |linearAnswer Y (Edges.row p) c| = 1 := by
  refine ⟨{s(x,y)},fun c => ⟨[x,y],by simp [ne],List.isChain_cons_cons.mpr ⟨adj,.singleton _⟩,
    singleton _ _ ?_ c⟩⟩
  exact List.mem_toFinset.mpr (List.mem_cons_self)

end PathDiscrepancy.Tree
