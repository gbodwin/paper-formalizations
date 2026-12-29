import VFTSpanners.EdgeLimitation
import Mathlib.Combinatorics.SimpleGraph.Prod

namespace VFTSpanners
open SimpleGraph
variable {V W : Type*}

/-- Literal page 3 candidate. Require the common projection to be a base
edge, which rules out the edges lying inside a single fibre. -/
def sameBasePairs (G : SimpleGraph V) (H : SimpleGraph (V × W)) :
    Set (Sym2 (V × W) × Sym2 (V × W)) :=
  {z | z.1 ∈ H.edgeSet ∧ z.2 ∈ H.edgeSet ∧ z.1 ≠ z.2 ∧
    (∃ x, x ∈ z.1 ∧ x ∈ z.2) ∧ Sym2.map Prod.fst z.1 ∈ G.edgeSet ∧
      Sym2.map Prod.fst z.1 = Sym2.map Prod.fst z.2}

theorem cartesian_pairs_empty (G : SimpleGraph V) (J : SimpleGraph W) :
    sameBasePairs G (G □ J) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨d,e⟩ ⟨hd,he,hn,⟨x,hx,hx'⟩,hg,heq⟩
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
  obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hx'
  have ha : G.Adj x.1 y.1 := G.mem_edgeSet.mp hg
  have hyz : y.1 = z.1 := by
    rcases Sym2.eq_iff.mp heq with ⟨_,h⟩ | ⟨_,h⟩
    · exact h
    · exact (ha.ne h.symm).elim
  have hxy := (boxProd_adj.mp ((G □ J).mem_edgeSet.mp hd)).resolve_right
    (fun h => ha.ne h.2)
  have hxz := (boxProd_adj.mp ((G □ J).mem_edgeSet.mp he)).resolve_right
    (fun h => ha.ne (h.2.trans hyz.symm))
  have hy : y = z := Prod.ext hyz (hxy.2.symm.trans hxz.2)
  exact hn (by simp [hy])

/-- Every pair of nonempty edge sets supplies an unblocked square,
including a one-edge base graph of arbitrarily high girth. -/
theorem cartesian_obstruction {G : SimpleGraph V} {J : SimpleGraph W}
    {a b : V} {i j : W} (hab : G.Adj a b) (hij : J.Adj i j) {g : ℕ} (hg : 4 ≤ g) :
    ¬ IsEdgeBlockingSet (G □ J) g (sameBasePairs G (G □ J)) := by
  let p : (G □ J).Walk (a,i) (a,i) :=
    .cons (boxProd_adj_left.mpr hab)
      (.cons (boxProd_adj_right.mpr hij)
        (.cons (boxProd_adj_left.mpr hab.symm) (.cons (boxProd_adj_right.mpr hij.symm) .nil)))
  have hp : p.IsCycle := by
    simp [p,Walk.isCycle_def,Walk.isTrail_def,hab.ne,hab.ne.symm,hij.ne,hij.ne.symm]
  intro h
  obtain ⟨d,e,hd,_⟩ := h.2 p hp (by simpa [p] using hg)
  rw [cartesian_pairs_empty] at hd
  exact hd

attribute [local instance] Classical.propDecidable

/-- All and only the indicated pairs occur in the blow-up construction. -/
theorem blowup_pairs_exact [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    (blowupBlockingPairs G t : Set _) = sameBasePairs G (independentBlowup G t) := by
  classical
  ext ⟨d,e⟩
  constructor
  · intro h
    obtain ⟨hd,he,hn⟩ := blowupBlockingPairs_valid G t h
    refine ⟨hd,he,hn,?_⟩
    unfold blowupBlockingPairs at h
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,_,heq⟩ := Finset.mem_image.mp hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact ⟨⟨z.fst,by simp [SimpleGraph.Dart.edge],by simp⟩,G.mem_edgeSet.mpr z.adj,rfl⟩
  · rintro ⟨hd,_,hn,⟨x,hx,hx'⟩,hg,heq⟩
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hx'
    have ha : G.Adj x.1 y.1 := G.mem_edgeSet.mp hg
    have hyz : y.1 = z.1 := by
      rcases Sym2.eq_iff.mp heq with ⟨_,h⟩ | ⟨_,h⟩
      · exact h
      · exact (ha.ne h.symm).elim
    have hne : y ≠ z := fun h => hn (by simp [h])
    have hadj := (independentBlowup G t).mem_edgeSet.mp hd
    exact (show (s(x,y),s(x,z)) ∈ blowupBlockingPairs G t by
      rw [Sym2.eq_swap (a := x) (b := y)]
      exact blowup_adjacent_mem G t hadj.symm hyz hne)

end VFTSpanners
