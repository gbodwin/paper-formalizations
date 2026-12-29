import UniqueShortestPaths.Checkerboard
import UniqueShortestPaths.Oriented

/-! Polygon-to-surface milestone. This packages the realization of a
connected checkerboard pairing. Coherent orientation uses actual embedded
triangles and opposite induced signs. The cyclic attachment formulas
Pairing.attach, colorful_order and gray_order use the original side slots.
No converse for arbitrary topological cell decompositions is assumed. -/
noncomputable section
namespace UniqueShortestPaths.Gluing
open Set Topology Surface Pairing
variable {V : Type*} (g : Gluing V)

abbrev Space := g.pairing.scheme.Space

structure Realized : Prop where
  compact : CompactSpace g.Space
  hausdorff : T2Space g.Space
  secondCountable : SecondCountableTopology g.Space
  connected : ConnectedSpace g.Space
  plane : Nonempty (ChartedSpace ℂ g.Space)
  cells : ∀ z : g.Space, ∃! c, z ∈ g.pairing.cell c
  vertices : Function.Injective g.pairing.pointOf
  endpoints : ∀ d t, g.pairing.edge d (signed t 0) =
    g.pairing.pointOf (g.pairing.vertex (cornerAt (d,t)))
  intervals : ∀ d, IsEmbedding (fun z : innerSeg => g.pairing.edge d z.val)
  sides : ∀ d, g.pairing.edge (.inl d) = g.pairing.edge (.inr (g.pairing.glue d))
  disks : ∀ i, IsOpenEmbedding (g.pairing.face i).interior
  boundaries : ∀ i z, z ∈ frontier (range (g.pairing.face i).interior) ↔
    ∃ d, owner d = i ∧ z ∈ range (g.pairing.edge d)
  coloring : ∀ i j, i ≠ j → i.isRight = j.isRight →
    (frontier (range (g.pairing.face i).interior) ∩
     frontier (range (g.pairing.face j).interior)).Finite
  triangles : ∀ x, IsClosedEmbedding (g.pairing.scheme.put x)
  coherent : ∀ x i, g.pairing.scheme.boundarySign (g.pairing.scheme.cross i x) i =
    !(g.pairing.scheme.boundarySign x i)
  cyclic : ∀ i f, (∃! k, g.pairing.flag i k = f) ↔ owner f.1 = i
  attaching : ∀ i (k : g.pairing.Slot i) u,
    (g.pairing.face i).fill (Polar.loc k 1 u) =
    g.pairing.edge (g.pairing.flag i k).1
      (signed (g.pairing.flag i k).2 (fraction (g.pairing.flag i k) u))
  colorfulOrder : ∀ i (k : g.pairing.Slot i) d, g.pairing.flag i k = (.inl d,false) →
    g.pairing.flag i (Polar.advance k) = (.inl d,true) ∧
    g.pairing.flag i (Polar.advance (Polar.advance k)) =
      (.inl ((foot g.P).symm (tip g.P d)),false)
  grayOrder : ∀ i (k : g.pairing.Slot i) d, g.pairing.flag i k = (.inr d,true) →
    g.pairing.flag i (Polar.advance k) = (.inr d,false) ∧
    g.pairing.flag i (Polar.advance (Polar.advance k)) =
      (.inr ((tip g.Q).symm (foot g.Q d)),true)

theorem realization : g.Realized where
  compact := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  connected := g.pairing.connected g.connected
  plane := ⟨g.pairing.scheme.surface⟩
  cells := g.pairing.partition
  vertices := g.pairing.faithful
  endpoints d t := (g.pairing.edge_eq d t 0).trans (g.pairing.recover _)
  intervals := g.pairing.interval
  sides := g.pairing.opposite_edge
  disks := g.pairing.face_embed
  boundaries i z := by rw [g.pairing.face_frontier]; exact g.pairing.rim_iff i z
  coloring := g.pairing.checkerboard
  triangles := g.pairing.scheme.triangle
  coherent := g.pairing.scheme.opposite_sides
  cyclic i f := by
    rw [← g.pairing.slots]
    refine ⟨ExistsUnique.exists,?_⟩
    rintro ⟨k,rfl⟩
    exact ⟨k,rfl,fun _ h => g.pairing.once i h⟩
  attaching := g.pairing.attach
  colorfulOrder := g.pairing.colorful_order
  grayOrder := g.pairing.gray_order

end UniqueShortestPaths.Gluing
