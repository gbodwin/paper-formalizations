import UniqueShortestPaths.Vertices

/-! Closed edges as two line segments meeting at their midpoint. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

open scoped unitInterval
open Function
abbrev Segment := ↥(Icc (-1 : ℝ) 1)
def signed (t : Bool) (r : I) : Segment :=
  if t then ⟨1-r.val,by constructor <;> linarith [r.property.1,r.property.2]⟩
  else ⟨r.val-1,by constructor <;> linarith [r.property.1,r.property.2]⟩

def splitSeg : C(Bool × I,Segment) :=
  ⟨fun p => signed p.1 p.2,continuous_prod_of_discrete_left.mpr (by
    intro t
    cases t <;> simp [signed] <;> fun_prop)⟩

theorem signed_full (z : Segment) : ∃ t r, signed t r = z := by
  rcases le_total z.val 0 with h|h
  · exact ⟨false,⟨z.val+1,by constructor <;> linarith [z.property.1]⟩,
      Subtype.ext (by simp [signed])⟩
  exact ⟨true,⟨1-z.val,by constructor <;> linarith [z.property.2]⟩,
    Subtype.ext (by simp [signed])⟩

theorem quotient_seg : IsQuotientMap splitSeg := by
  apply IsQuotientMap.of_surjective_continuous _ splitSeg.continuous
  intro z
  obtain ⟨t,r,h⟩ := signed_full z
  exact ⟨(t,r),h⟩

def innerSeg : Set Segment := {z | -1 < z.val ∧ z.val < 1}
@[simp] theorem inner_signed (t : Bool) (r : I) :
    signed t r ∈ innerSeg ↔ 0 < r.val := by
  cases t <;> simp [signed,innerSeg] <;> intro h <;> linarith [r.property.2]

variable (b : Pairing P Q)

def half (d : Both P Q) : C(Bool × I,b.scheme.Space) :=
  ⟨fun p => b.scheme.put (d,p.1) (sidePt p.2),
    continuous_prod_of_discrete_left.mpr (fun t =>
      (b.scheme.put_cont (d,t)).comp ((Frame.tri_cont 1).comp
        (continuous_const.prodMk continuous_id)))⟩

theorem midpoint (d : Both P Q) (t v : Bool) : b.half d (t,1) = b.half d (v,1) := by
  by_cases h : t = v
  · rw [h]
  have e : t = !v := by cases t <;> cases v <;> simp_all
  rw [e]
  exact (b.scheme.seam 2 (d,v) (sidePt 1) (by simp)).symm

theorem edge_factor (d : Both P Q) : FactorsThrough (b.half d) splitSeg := by
    rintro ⟨t,r⟩ ⟨v,u⟩ (h : signed t r = signed v u)
    have he := congrArg Subtype.val h
    have hr : r = u := by
      apply Subtype.ext
      cases t <;> cases v <;> simp [signed] at he <;>
        linarith [r.property.2,u.property.2]
    subst u
    by_cases htv : t = v
    · rw [htv]
    have hr : r = 1 := by
      apply Subtype.ext
      change r.val = 1
      cases t <;> cases v <;> simp [signed] at he htv <;> linarith
    subst r
    exact b.midpoint d t v

def edge (d : Both P Q) : C(Segment,b.scheme.Space) :=
  quotient_seg.lift (b.half d) (b.edge_factor d)

theorem edge_eq (d : Both P Q) (t : Bool) (r : I) :
    b.edge d (signed t r) = b.scheme.put (d,t) (sidePt r) :=
  ContinuousMap.congr_fun (quotient_seg.lift_comp (b.half d) (b.edge_factor d)) (t,r)

theorem opposite_edge (d : Dart P) : b.edge (.inl d) = b.edge (.inr (b.glue d)) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,r,rfl⟩ := signed_full z
  rw [edge_eq,edge_eq]
  exact b.scheme.seam 0 (.inl d,t) _ (by simp)

end UniqueShortestPaths.Pairing
