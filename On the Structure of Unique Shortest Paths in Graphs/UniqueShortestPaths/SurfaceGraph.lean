import UniqueShortestPaths.RimArcs
import UniqueShortestPaths.Cellulation

/-! Equip the realized space with a geometric skeleton and read actual
boundary arcs over it, retaining the labels of the corner quotient. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Topology Set Surface
open scoped Classical unitInterval
variable {J V : Type*} {P Q : J → Path V} (b : Pairing P Q) [Finite J]

def skeleton : Skeleton b.Vertex (Dart P) b.scheme.Space where
  vertex := b.pointOf
  injective := b.faithful
  edge d := b.edge (.inl d)
  pole d t := if t then b.left (tip P d) else b.left (foot P d)
  bound d t := by rw [edge_eq,recover]; cases t <;> rfl
  interval d := b.interval (.inl d)
  distinct e d r s hr _ h :=
    (b.edge_unique (d := .inl e) (e := .inl d) (w := s) hr h).1
  away e r hr v h := by
    have he := (b.partition (b.pointOf v)).unique
      (y₁ := .inr (.inl e)) (y₂ := .inr (.inr v)) ⟨r,hr,h⟩ rfl
    cases he

def onSide (c : Bool) (d : Dart P) : Both P Q := if c then .inr (b.glue d) else .inl d

omit [Finite J] in
theorem on_id (c : Bool) (d : Dart P) : b.edgeId (b.onSide c d) = d := by
  cases c <;> simp [onSide,edgeId]

omit [Finite J] in
theorem on_full {c : Bool} {d : Both P Q} {i : J} (h : owner d = paintIndex c i) :
    b.onSide c (b.edgeId d) = d := by
  cases c <;> cases d <;> simp [onSide,edgeId,owner,paintIndex,base] at h ⊢

variable {A : J → Path b.Vertex} (c : Bool) (m : Dart A ≃ Dart P)
    (hi : ∀ d, owner (b.onSide c (m d)) = paintIndex c (visit A d))
    (hv : ∀ d, ends A d = (b.left (foot P (m d)), b.left (tip P (m d))))

include hi in
theorem evaluate_arm (d : Dart A) (t : Bool) (u : I) :
    b.family c (visit A d) (b.arm (b.onSide c (m d)) t u) =
      b.skeleton.edge (m d) (signed t u) := by
  refine (congrArg (fun i => (b.face i).fill (b.arm (b.onSide c (m d)) t u)) (hi d).symm).trans ?_
  rw [b.arm_attach,← b.choose_edge (b.onSide c (m d)),b.on_id]
  rfl

def traversal : Traces b.skeleton A (b.family c) where
  name := m
  arm d := b.arm (b.onSide c (m d))
  circle d := b.arm_rim _
  join d := b.arm_join _
  cover i z hz := by
    obtain ⟨d,t,r,hd,he⟩ := b.arm_cover (paintIndex c i) z hz
    refine ⟨m.symm (b.edgeId d),t,r,paint_inj c ?_,?_⟩
    · rw [← hi,Equiv.apply_symm_apply,b.on_full hd,hd]
    rwa [Equiv.apply_symm_apply,b.on_full hd]
  separate d t r d' t' r' hr _ hij h := by
    have e := b.evaluate_arm c m hi d t r
    rw [h,hij,b.evaluate_arm c m hi d' t' r'] at e
    exact m.injective (b.edge_unique (d := .inl (m d)) (e := .inl (m d'))
      (w := signed t' r') ((inner_signed t r).mpr hr) e.symm).1
  corner d t := by
    rw [b.evaluate_arm c m hi,b.skeleton.bound,endAt,hv]
    cases t <;> rfl
  interior d t r hr := ⟨signed t r,(inner_signed _ _).mpr hr,
    (b.evaluate_arm c m hi d t r).symm⟩
  whole d := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨t,r,rfl⟩ := signed_full z
      exact mem_iUnion.mpr ⟨t,r,b.evaluate_arm c m hi d t r⟩
    intro h
    obtain ⟨t,r,rfl⟩ := mem_iUnion.mp h
    exact ⟨_,(b.evaluate_arm c m hi d t r).symm⟩

theorem follows : (b.traversal c m hi hv).Follows (fun _ => false) := by
  intro d t r _ _
  refine ⟨r,?_⟩
  cases t <;> exact b.evaluate_arm c m hi _ _ _


omit [Finite J] in
theorem visit_read {W : Type*} (R : J → Path V) (L : Corner R → W) (d : Dart R) :
    visit (readFaces R L) (reread R L d) = visit R d := by
  cases d with
  | inl i =>
    change visit (readFaces R L) (.inl i) = _
    simp [visit,foot_close]
  | inr t =>
    change visit _ (.inr (readSides R L t)) = _
    simp [visit,foot_ordinary,readSides]

abbrev frontPaths := readFaces P b.left
abbrev backPaths := readFaces Q b.right
abbrev mFront := (reread P b.left).symm
abbrev mBack := (reread Q b.right).symm.trans b.glue.symm

omit [Finite J] in
theorem face_front (d : Dart b.frontPaths) :
    owner (b.onSide false (b.mFront d)) = paintIndex false (visit b.frontPaths d) := by
  obtain ⟨s,rfl⟩ := (reread P b.left).surjective d
  simp only [mFront,frontPaths,visit_read,Equiv.symm_apply_apply]
  rfl

omit [Finite J] in
theorem face_back (d : Dart b.backPaths) :
    owner (b.onSide true (b.mBack d)) = paintIndex true (visit b.backPaths d) := by
  obtain ⟨s,rfl⟩ := (reread Q b.right).surjective d
  simp only [mBack,backPaths,visit_read,Equiv.trans_apply,Equiv.symm_apply_apply]
  change owner (P := P) (.inr (b.glue (b.glue.symm s))) = _
  rw [Equiv.apply_symm_apply]
  rfl

omit [Finite J] in
theorem nodes_front (d : Dart b.frontPaths) :
    ends b.frontPaths d = (b.left (foot P (b.mFront d)), b.left (tip P (b.mFront d))) := by
  obtain ⟨s,rfl⟩ := (reread P b.left).surjective d
  simp only [mFront,frontPaths,read_ends,Equiv.symm_apply_apply]

omit [Finite J] in
theorem nodes_back (d : Dart b.backPaths) :
    ends b.backPaths d = (b.left (foot P (b.mBack d)), b.left (tip P (b.mBack d))) := by
  obtain ⟨s,rfl⟩ := (reread Q b.right).surjective d
  obtain ⟨e,rfl⟩ := b.glue.surjective s
  simp only [mBack,backPaths,read_ends,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact Prod.ext (b.endpoint_gluing e).1.symm (b.endpoint_gluing e).2.symm

end UniqueShortestPaths.Pairing
