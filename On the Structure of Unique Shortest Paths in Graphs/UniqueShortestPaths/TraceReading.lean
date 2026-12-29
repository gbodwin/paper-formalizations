import UniqueShortestPaths.Traces

/-! Use actual closed source arcs, without assuming any relation
between the numbers of colorful and gray visits to an edge. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical unitInterval
variable {J V E X : Type*} [TopologicalSpace X]

def Skeleton.mark (s : Skeleton V E X) (e : E) := s.edge e (signed false 1)

namespace Traces
variable {s : Skeleton V E X} {P : J → Path V} {F : J → C(Disk,X)} (a : Traces s P F)
variable [TopologicalSpace J] [DiscreteTopology J]

def strip (d : Dart P) : Set (J × Disk) :=
  ⋃ t, range fun r => (visit P d,a.arm d t r)

omit [TopologicalSpace J] [DiscreteTopology J] in
theorem names_edge (d : Dart P) (t : Bool) (r : I) (e : E)
    (h : F (visit P d) (a.arm d t r) = s.mark e) : 0 < r ∧ a.name d = e := by
  have hm : signed false 1 ∈ innerSeg := (inner_signed _ _).mpr zero_lt_one
  rcases (unitInterval.nonneg' (t := r)).eq_or_lt with hr|hr
  · subst r
    exact (s.away e _ hm _ (h.symm.trans (a.corner d t))).elim
  obtain ⟨u,hu,he⟩ := a.interior d t r hr
  exact ⟨hr,s.distinct _ _ _ _ hu hm (he.trans h)⟩

def reading (off : ∀ e i z, insideOf F i z ≠ s.mark e) : Reading F s.mark a.name where
  piece := a.strip
  closed d := isClosed_iUnion_of_finite fun t =>
    (isCompact_range (continuous_const.prodMk (a.arm d t).continuous)).isClosed
  hits d := by
    have h : s.mark (a.name d) ∈ range (s.edge (a.name d)) := ⟨_,rfl⟩
    rw [a.whole] at h
    obtain ⟨t,r,hr⟩ := mem_iUnion.mp h
    exact ⟨_,mem_iUnion.mpr ⟨t,r,rfl⟩,hr⟩
  names e p h := by
    obtain ⟨i,z⟩ := p
    have hz : ‖z.val‖ = 1 := by
      have hl : ‖z.val‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
      exact hl.eq_or_lt.resolve_right fun k => off e i
        ⟨z.val,by rw [Metric.mem_ball,dist_zero_right];exact k⟩ h
    obtain ⟨d,t,r,rfl,rfl⟩ := a.cover i z hz
    refine ⟨d,mem_iUnion.mpr ⟨t,r,rfl⟩,?_⟩
    intro d' hd'
    obtain ⟨v,u,hu⟩ := mem_iUnion.mp hd'
    have h' : F (visit P d') (a.arm d' v u) = s.mark e :=
      (congrArg (fillAll F) hu).trans h
    exact a.separate d' v u d t r (a.names_edge _ _ _ _ h').1
      (a.names_edge _ _ _ _ h).1 (Prod.mk.inj hu).1 (Prod.mk.inj hu).2
  faithful e p d h hp := by
    obtain ⟨t,r,rfl⟩ := mem_iUnion.mp hp
    exact (a.names_edge d t r e h).2

end Traces
end UniqueShortestPaths.Surface
