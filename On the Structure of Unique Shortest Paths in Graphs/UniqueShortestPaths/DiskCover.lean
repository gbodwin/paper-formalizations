import UniqueShortestPaths.SurfaceTests

/-! Nonempty cell decompositions with no extra vertices, paths read
in cyclic order on the characteristic circles and colors on opposite
local sides. Finiteness and the weak topology are consequences. -/
noncomputable section
namespace UniqueShortestPaths
open Topology Set Surface Pairing
open scoped Classical
universe u v w
variable {J V E X : Type*} {P Q : J → Path V}

namespace Surface
variable [TopologicalSpace X]

def TwoSides (S T : Set X) (x : X) : Prop :=
  Disjoint S T ∧ ∀ U, IsOpen U → x ∈ U → ∃ W ∈ 𝓝 x, W ⊆ U ∧
    IsConnected (W ∩ S) ∧ IsConnected (W ∩ T)

theorem twoSides {S T : Set X} {x : X} (hd : Disjoint S T)
    (hs : OneSide S x) (ht : OneSide T x) : TwoSides S T x := by
  refine ⟨hd,?_⟩
  intro U ho hx
  obtain ⟨V,K,hv,hxv,hk,hvk,hku⟩ := hs.2 U ho hx
  obtain ⟨R,L,hr,hxr,hl,hrl,hlu⟩ := ht.2 U ho hx
  let W := (U ∩ V ∩ R) ∪ K ∪ L
  have hw : W ∈ 𝓝 x := Filter.mem_of_superset (((ho.inter hv).inter hr).mem_nhds
    ⟨⟨hx,hxv⟩,hxr⟩) (by unfold W; exact fun _ h => .inl (.inl h))
  have hst := disjoint_left.mp hd
  have h1 : W ∩ S = K := by
    ext y
    constructor
    · rintro ⟨(h|h)|h,hy⟩
      · exact hvk ⟨h.1.2,hy⟩
      · exact h
      exact (hst hy (hlu h).2).elim
    exact fun h => ⟨.inl (.inr h),(hku h).2⟩
  have h2 : W ∩ T = L := by
    ext y
    constructor
    · rintro ⟨(h|h)|h,hy⟩
      · exact hrl ⟨h.2,hy⟩
      · exact (hst (hku h).2 hy).elim
      exact h
    exact fun h => ⟨.inr h,(hlu h).2⟩
  refine ⟨W,hw,?_,h1.symm ▸ (show IsConnected K from
    ⟨(mem_closure_iff.mp hs.1 V hv hxv).mono hvk,hk⟩),h2.symm ▸ (show IsConnected L from
    ⟨(mem_closure_iff.mp ht.1 R hr hxr).mono hrl,hl⟩)⟩
  rintro y ((h|h)|h)
  · exact h.1.1
  · exact (hku h).1
  exact (hlu h).1

namespace Cellulation
variable (q : Cellulation P Q E X)

def CornersUsed (_q : Cellulation P Q E X) := Nonempty J ∧ ∀ v, ∃ d, (ends P d).1 = v

theorem local_sides (e : E) (z : Segment) (hz : z ∈ innerSeg) :
    TwoSides (patch q.F) (patch q.G) (q.graph.edge e z) := by
  refine twoSides ?_ (q.sides e z hz).1 (q.sides e z hz).2
  apply disjoint_left.mpr
  rintro x ⟨⟨i,u⟩,hu,rfl⟩ ⟨⟨j,v⟩,hv,he⟩
  have h := (q.cells (q.F i u)).unique (y₁ := .inl (.inl i)) (y₂ := .inl (.inr j))
    ⟨⟨u.val,hu⟩,rfl⟩ ⟨⟨v.val,hv⟩,he⟩
  cases h

theorem all_edges : Function.Surjective q.left.name := by
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let _ := q.hausdorff
  let _ := q.compact
  let _ := q.weak.finite
  exact (q.board.readF.bijective q.board.colorful q.board.front).2

theorem finite_cells (h : q.CornersUsed) : Finite J ∧ Finite E ∧ Finite V := by
  let _ := q.compact
  let _ := q.weak.finite
  exact ⟨inferInstance,Finite.of_surjective _ q.all_edges,
    Finite.of_surjective (fun d => (ends P d).1) h.2⟩

theorem cover (h : q.CornersUsed) (x : X) :
    (∃ i w, q.F i w = x) ∨ (∃ i w, q.G i w = x) := by
  obtain ⟨(i|j)|e|v,hx,_⟩ := q.cells x
  · obtain ⟨z,rfl⟩ := hx
    exact .inl ⟨i,includeDisk z,rfl⟩
  · obtain ⟨z,rfl⟩ := hx
    exact .inr ⟨j,includeDisk z,rfl⟩
  · obtain ⟨d,rfl⟩ := q.all_edges e
    obtain ⟨z,_,rfl⟩ := hx
    have he : q.graph.edge (q.left.name d) z ∈ range (q.graph.edge (q.left.name d)) :=
      ⟨_,rfl⟩
    rw [q.left.whole] at he
    obtain ⟨t,r,hr⟩ := mem_iUnion.mp he
    exact .inl ⟨_,_,hr⟩
  obtain rfl : x = q.graph.vertex v := hx
  obtain ⟨d,rfl⟩ := h.2 v
  exact .inl ⟨_,_,q.left.corner d false⟩

theorem weak_topology (h : q.CornersUsed) (C : Set X) :
    IsClosed C ↔ (∀ i, IsClosed (q.F i ⁻¹' C)) ∧ (∀ j, IsClosed (q.G j ⁻¹' C)) := by
  constructor
  · exact fun hc => ⟨fun i => hc.preimage (q.F i).continuous,
      fun j => hc.preimage (q.G j).continuous⟩
  rintro ⟨hf,hg⟩
  let _ := q.hausdorff
  let _ := (q.finite_cells h).1
  have eq : C = (⋃ i, q.F i '' (q.F i ⁻¹' C)) ∪ (⋃ j, q.G j '' (q.G j ⁻¹' C)) := by
    ext x
    constructor
    · intro hx
      rcases q.cover h x with ⟨i,w,rfl⟩|⟨j,w,rfl⟩
      · exact .inl (mem_iUnion.mpr ⟨i,w,hx,rfl⟩)
      exact .inr (mem_iUnion.mpr ⟨j,w,hx,rfl⟩)
    rintro (hx|hx) <;> obtain ⟨_,_,hw,rfl⟩ := mem_iUnion.mp hx <;> exact hw
  rw [eq]
  exact (isClosed_iUnion_of_finite fun i => (q.F i).continuous.isClosedMap _ (hf i)).union
    (isClosed_iUnion_of_finite fun j => (q.G j).continuous.isClosedMap _ (hg j))

end Cellulation
end Surface
end UniqueShortestPaths
