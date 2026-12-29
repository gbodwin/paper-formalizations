import UniqueShortestPaths.Rim

/-! The attaching circle maps onto the topological frontier. Distinct
faces of the same color have at most a finite set of common boundary points. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

variable (b : Pairing P Q) [Finite J]

theorem face_frontier (i : J ⊕ J) :
    frontier (range (b.face i).interior) = b.rim i := by
  have hd (z : Surface.Disk) : z ∈ closure (range includeDisk) := by
    rw [closure_subtype]
    have he : Subtype.val '' range includeDisk = Metric.ball (0 : ℂ) 1 := by
      ext w
      exact ⟨by rintro ⟨z,⟨v,rfl⟩,rfl⟩; exact v.property,
        fun h => ⟨includeDisk ⟨w,h⟩,⟨⟨w,h⟩,rfl⟩,rfl⟩⟩
    rw [he,closure_ball _ one_ne_zero]
    exact z.property
  have hcl : closure (range (b.face i).interior) = range (b.face i).fill := by
    apply Subset.antisymm
    · exact closure_minimal (by rintro _ ⟨z,rfl⟩; exact ⟨includeDisk z,rfl⟩)
        (isCompact_range (b.face i).fill.continuous).isClosed
    rintro _ ⟨z,rfl⟩
    have h := image_closure_subset_closure_image (s := range includeDisk)
      (b.face i).fill.continuous (mem_image_of_mem _ (hd z))
    rw [← range_comp] at h
    exact h
  rw [(b.face_embed i).isOpen_range.frontier_eq,hcl]
  ext z
  constructor
  · rintro ⟨⟨w,rfl⟩,hn⟩
    refine ⟨w,?_,rfl⟩
    have h := w.property
    rw [Metric.mem_closedBall,dist_zero_right] at h
    refine h.eq_or_lt.resolve_right ?_
    intro hw
    exact hn ⟨⟨w.val,by rw [Metric.mem_ball,dist_zero_right]; exact hw⟩,rfl⟩
  rintro ⟨w,hw,rfl⟩
  refine ⟨⟨w,rfl⟩,?_⟩
  rintro ⟨v,hv⟩
  have e := b.scheme.unique 1 (homeFlag i) v w hv
  exact (inside v).ne (by rw [e]; exact hw)

theorem rim_point {i : J ⊕ J} {z : b.scheme.Space} (h : z ∈ b.rim i)
    (hv : z ∉ range b.pointOf) :
    ∃ d : Both P Q, owner d = i ∧ ∃ w ∈ innerSeg, b.edge d w = z := by
  obtain ⟨d,hd,w,rfl⟩ := (b.rim_iff _ _).mp h
  refine ⟨d,hd,w,?_,rfl⟩
  obtain ⟨t,r,rfl⟩ := signed_full w
  rw [inner_signed]
  rcases r.property.1.eq_or_lt with hr|hr
  · obtain rfl : r = 0 := Subtype.ext hr.symm
    rw [edge_eq,recover] at hv
    exact (hv ⟨_,rfl⟩).elim
  exact hr

theorem checkerboard (i j : J ⊕ J) (h : i ≠ j) (hc : i.isRight = j.isRight) :
    (frontier (range (b.face i).interior) ∩ frontier (range (b.face j).interior)).Finite := by
  rw [face_frontier,face_frontier]
  apply (finite_range b.pointOf).subset
  rintro z ⟨hi,hj⟩
  by_contra hv
  obtain ⟨d,rfl,w,hw,rfl⟩ := b.rim_point hi hv
  obtain ⟨e,rfl,v,_,he⟩ := b.rim_point hj hv
  have hd := (b.edge_unique hw he.symm).1
  rcases d with d|d <;> rcases e with e|e <;>
    simp [edgeId] at hd <;> simp_all [owner,base]

end UniqueShortestPaths.Pairing
