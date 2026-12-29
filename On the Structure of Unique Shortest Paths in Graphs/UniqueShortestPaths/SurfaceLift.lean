import UniqueShortestPaths.Geometry
import UniqueShortestPaths.Punctures
import UniqueShortestPaths.TwoSheets

/-! The path-system assertion in the sketch of Corollary 1.15. This proves
existence of an oriented surface and a vertex map, not a covering map between
spaces. Images are compared as undirected systems, per Definition 1.11. -/
noncomputable section
namespace UniqueShortestPaths.TwoSheets
open Set Topology Surface Pairing
open scoped Classical
universe u v
variable {I : Type u} {V : Type v} {E X : Type*} [TopologicalSpace X]
  {P Q : I → Path V} {s : Skeleton V E X} {F : I → C(Disk,X)}
  {c : I → E} {a b : I → Bool}

theorem hit (w : Words s F c a P) (x : Dart P) :
    ∃ z, F (visit P x) z ∈ s.edge (w.name x) '' innerSeg :=
  (w.positions x).2.property

def closedFaces (d : Decomposition I V E X) (A : Set I) : Set X :=
  ⋃ i : A, range (d.F i.val) ∪ range (d.G i.val)

theorem linked (d : Decomposition I V E X) (w : Words d.s d.F d.close a P)
    (z : Words d.s d.G d.close b Q) (m : Side P ≃ Side Q)
    (hm : ∀ t, w.name (.inr t) = z.name (.inr (m t))) : Linked m := by
  let _ := d.hausdorff
  let _ := d.connected
  let _ := d.plane.some
  let _ : Finite I := d.finite.1
  let _ : Finite V := d.finite.2.1
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  intro A hA hne i
  by_contra hi
  let S := (range d.s.vertex)ᶜ
  have hs : IsPreconnected S := punctures (finite_range _)
  have hc (B : Set I) : IsClosed (closedFaces d B) :=
    isClosed_iUnion_of_finite fun j =>
      (isCompact_range (d.F j.val).continuous).isClosed.union
        (isCompact_range (d.G j.val).continuous).isClosed
  have meets (B : Set I) (hb : B.Nonempty) : (S ∩ closedFaces d B).Nonempty := by
    obtain ⟨j,hj⟩ := hb
    let y : OpenDisk := ⟨0,Metric.mem_ball_self zero_lt_one⟩
    exact ⟨insideOf d.F j y,fun h => d.left.off j y (.inl h),
      mem_iUnion.mpr ⟨⟨j,hj⟩,.inl ⟨includeDisk y,rfl⟩⟩⟩
  have cover : S ⊆ closedFaces d A ∪ closedFaces d Aᶜ := by
    intro x hx
    have use (j) (h : x ∈ range (d.F j) ∪ range (d.G j)) :
        x ∈ closedFaces d A ∪ closedFaces d Aᶜ := by
      by_cases hj : j ∈ A
      · exact .inl (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
      exact .inr (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
    obtain ⟨(j|j)|e|v,h,_⟩ := d.cells x
    · obtain ⟨y,rfl⟩ := h
      exact use j (.inl ⟨includeDisk y,rfl⟩)
    · obtain ⟨y,rfl⟩ := h
      exact use j (.inr ⟨includeDisk y,rfl⟩)
    · obtain ⟨r,hr,rfl⟩ := h
      obtain ⟨⟨j,y⟩,hy⟩ := (d.colors.connected (d.left.side e r hr)).1
      exact use j (.inl ⟨y,hy⟩)
    exact (hx ⟨v,Eq.symm h⟩).elim
  obtain ⟨x,hx,h₁,h₂⟩ := isPreconnected_closed_iff.mp hs _ _ (hc A) (hc Aᶜ)
    cover (meets A hne) (meets Aᶜ ⟨i,hi⟩)
  obtain ⟨⟨j,hj⟩,hjx⟩ := mem_iUnion.mp h₁
  obtain ⟨⟨k,hk⟩,hkx⟩ := mem_iUnion.mp h₂
  change x ∈ range (d.F j) ∪ range (d.G j) at hjx
  change x ∈ range (d.F k) ∪ range (d.G k) at hkx
  by_cases he : x ∈ d.s.ordinary
  · obtain ⟨e,he⟩ := mem_iUnion.mp he
    obtain ⟨t,rfl⟩ := (w.bijective d.left).2 e
    have adj : ∃ u, z.name u = w.name t ∧ (visit P t ∈ A ↔ visit Q u ∈ A) := by
      cases t with
      | inl l => exact ⟨.inl l,(w.closing z l).symm,by simp [visit,foot_close]⟩
      | inr l => exact ⟨.inr (m l),(hm l).symm,by simpa only [visit,foot_ordinary] using hA l⟩
    obtain ⟨u,hu,hmem⟩ := adj
    have side (l) (hl : x ∈ range (d.F l) ∪ range (d.G l)) :
        l ∈ A ↔ visit P t ∈ A := by
      rcases hl with ⟨y,hy⟩|⟨y,hy⟩
      · have h := (d.colors.unique_face (s := d.s) _ (d.left.side (w.name t))).unique
          (hit w t) (y₂ := l) ⟨y,hy.symm ▸ he⟩
        rw [h]
      have h := (d.grays.unique_face (s := d.s) _ (d.right.side (z.name u))).unique
        (hit z u) (y₂ := l) ⟨y,by rw [hy,hu]; exact he⟩
      rw [← h]; exact hmem.symm
    exact hk ((side k hkx).mpr ((side j hjx).mp hj))
  have inside (H : I → C(Disk,X)) (hh : Attached d.s H) (l) (hl : x ∈ range (H l)) :
      x ∈ range (insideOf H l) := by
    obtain ⟨y,hy⟩ := hl
    rcases open_or_rim y with ⟨w,rfl⟩|hr
    · exact ⟨w,hy⟩
    have h := hh.rim l y hr
    rw [hy] at h
    exact (h.elim hx he).elim
  have cell (l) (hl : x ∈ range (d.F l) ∪ range (d.G l)) :
      ∃ y : I ⊕ I, Sum.elim id id y = l ∧ x ∈ region d.s d.F d.G (.inl y) :=
    hl.elim (fun h => ⟨.inl l,rfl,inside _ d.left l h⟩)
      (fun h => ⟨.inr l,rfl,inside _ d.right l h⟩)
  obtain ⟨y,hy,hy'⟩ := cell j hjx
  obtain ⟨t,ht,ht'⟩ := cell k hkx
  have eq : j = k := hy.symm.trans ((congrArg (Sum.elim id id)
    (Sum.inl.inj ((d.cells x).unique hy' ht'))).trans ht)
  exact hk (eq ▸ hj)

theorem oriented_lift (d : Decomposition I V E X) (h : d.Unoriented P Q)
    (hd : saturate (range P) ≠ saturate (range Q)) :
    ∃ (g : Gluing.{u,v} V) (f : g.Vertices → V)
      (D : Decomposition g.Faces g.Vertices (Dart g.P) g.Space),
      D.Directed g.colorful g.gray ∧ range g.colorful ≠ range g.gray ∧
      imagePaths g.colorful f ≠ imagePaths g.gray f ∧
      saturate (imagePaths g.colorful f) = saturate (range P) ∧
      saturate (imagePaths g.gray f) = saturate (range Q) := by
  let _ := d.hausdorff
  let _ : Finite I := d.finite.1
  have hI : Nonempty I := by
    by_contra! hempty
    exact hd (by simp [range_eq_empty])
  obtain ⟨_,_,⟨w⟩,⟨z⟩⟩ := h
  obtain ⟨m,hm⟩ := w.matchOrdinary z d.left d.right
  let b : UPairing P Q := ⟨fun i => by
    rcases w.unordered z _ _ (w.closing z i) with he|he
    · exact .inl (congrArg Prod.swap he)
    exact .inr (congrArg Prod.swap he),m,fun t => w.unordered z _ _ (hm t)⟩
  obtain ⟨g,hp,hq⟩ := sew b (linked d w z m hm)
  have ne : imagePaths g.colorful g.pairing.project ≠ imagePaths g.gray g.pairing.project :=
    fun he => hd (hp.symm.trans ((congrArg saturate he).trans hq))
  have ho := g.ordered_surface
  exact ⟨g,_,g.cells.asDecomposition ho.1,g.cells.recover ho,g.different _ ne,ne,hp,hq⟩

end UniqueShortestPaths.TwoSheets
end
