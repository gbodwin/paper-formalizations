import UniqueShortestPaths.SurfaceGraph

/-! Cyclic order is witnessed on the source circles, before attachment.
Successive corners coincide there even for repeated vertex labels. -/
noncomputable section
namespace UniqueShortestPaths
open Topology Set Surface Surface.Polar
open scoped Classical unitInterval Real
variable {J V W : Type*} {P Q : J → Path V}

def readCorners (A : J → Path V) (L : Corner A → W) :
    Corner A ≃ Corner (readFaces A L) :=
  Equiv.sigmaCongrRight fun i =>
    finCongr (congrArg Nat.succ (Path.slots (fun j => L ⟨i,j⟩))).symm

namespace Pairing
theorem read_head (A : J → Path V) (L : Corner A → W) (d : Dart A) :
    tip (readFaces A L) (reread A L d) = readCorners A L (tip A d) := by
  cases d with
  | inl i => rfl
  | inr s => rfl

theorem read_tail (A : J → Path V) (L : Corner A → W) (d : Dart A) :
    foot (readFaces A L) (reread A L d) = readCorners A L (foot A d) := by
  cases d with
  | inl i =>
    change foot (readFaces A L) (.inl i) = _
    rw [foot_close,foot_close]
    apply congrArg (Sigma.mk i)
    exact Fin.ext (Path.slots (fun j => L ⟨i,j⟩))
  | inr s =>
    change foot (readFaces A L) (.inr (readSides A L s)) = _
    rw [foot_ordinary,foot_ordinary]
    rfl

variable (b : Pairing P Q) [Finite J]

theorem arm_corner (d e : Both P Q) (t v : Bool) (ho : orientation (d,t) = true)
    (hne : orientation (e,v) = false) (he : b.adjacent 1 (d,t) = (e,v)) :
    b.arm d t 0 = b.arm e v 0 := by
  have hk := b.successor (owner d) (b.position d t)
  simp only [position_eq,ho,↓reduceIte,he] at hk
  have h := b.arm_sector _ _ 0 e v hk
  simp only [fraction,hne,Bool.false_eq_true,↓reduceIte] at h
  rw [h,← loc_next]
  simp [arm,fraction,ho]

theorem left_corner (d e : Dart P) (h : tip P d = foot P e) :
    b.arm (.inl d) true 0 = b.arm (.inl e) false 0 := by
  apply b.arm_corner _ _ _ _ rfl rfl
  simp [adjacent,base,endPt,h]

theorem right_corner (d e : Dart Q) (h : tip Q d = foot Q e) :
    b.arm (.inr d) true 0 = b.arm (.inr e) false 0 := by
  symm
  apply b.arm_corner _ _ _ _ rfl rfl
  simp [adjacent,base,endPt,← h]

end Pairing
namespace Surface
def PositiveArc (a : C(I,Disk)) (rev : Bool) :=
  ∃ p : I → ℝ, Continuous p ∧ StrictMono p ∧
    ∀ u, (a (if rev then unitInterval.symm u else u)).val = (Circle.exp (p u) : ℂ)

def Traces.InOrder {E X : Type*} [TopologicalSpace X] {s : Skeleton V E X}
    {F : J → C(Disk,X)} (a : Traces s P F) (rev : J → Bool) : Prop :=
  (∀ d e, tip P d = foot P e → a.arm d true 0 = a.arm e false 0) ∧
  ∀ d t, PositiveArc (a.arm d t) (xor (rev (visit P d)) t)

end Surface

namespace Pairing
variable (b : Pairing P Q) [Finite J]

theorem positive_arc (d : Both P Q) (t : Bool) :
    PositiveArc (b.arm d t) (orientation (d,t)) := by
  let k := b.position d t
  let n := b.scheme.degree 1 (homeFlag (owner d))
  let p := fun u : I => 2*π / (n : ℝ) * ((k.val : ℝ) + u.val)
  refine ⟨p,by unfold p; fun_prop,?_,?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_left (add_lt_add_right (show i.val < j.val from hij) _)
      (div_pos (mul_pos (by norm_num) Real.pi_pos) (npos _))
  intro u
  have hf : fraction (d,t) (if orientation (d,t) then unitInterval.symm u else u) = u := by
    unfold fraction
    split <;> simp
  change (loc k 1 (fraction (d,t) _)).val = _
  rw [hf]
  change ((1 : I).val : ℂ) * (phase k u).val = _
  simp only [show (1 : I).val = 1 from rfl,Complex.ofReal_one,one_mul,phase]
  rw [AddCircle.homeomorphCircle_apply,← AddCircle.coe_add,AddCircle.toCircle_apply_mk]


theorem color_order :
    (b.traversal false b.mFront b.face_front b.nodes_front).InOrder (fun _ => false) := by
  constructor
  · intro d e h
    obtain ⟨a,rfl⟩ := (reread P b.left).surjective d
    obtain ⟨k,rfl⟩ := (reread P b.left).surjective e
    rw [read_head,read_tail] at h
    change b.arm (.inl (b.mFront (reread P b.left a))) true 0 = b.arm (.inl (b.mFront (reread P b.left k))) false 0
    simp only [mFront,Equiv.symm_apply_apply]
    exact b.left_corner a k ((readCorners _ _).injective h)
  intro d t
  exact b.positive_arc (.inl (b.mFront d)) t

theorem reverse_order :
    (b.traversal true b.mBack b.face_back b.nodes_back).InOrder (fun _ => true) := by
  constructor
  · intro d e h
    obtain ⟨a,rfl⟩ := (reread Q b.right).surjective d
    obtain ⟨k,rfl⟩ := (reread Q b.right).surjective e
    rw [read_head,read_tail] at h
    simp only [traversal,onSide,mBack,Equiv.trans_apply,Equiv.symm_apply_apply,
      Equiv.apply_symm_apply,↓reduceIte]
    exact b.right_corner a k ((readCorners _ _).injective h)
  intro d t
  exact b.positive_arc (.inr (b.glue (b.mBack d))) t

omit [Finite J] in
theorem covered_vertices (v : b.Vertex) : ∃ d, (ends b.frontPaths d).1 = v := by
  have ex : ∃ c, b.left c = v := by
    induction v using Quotient.inductionOn with
    | _ x =>
      rcases x with i|j
      · exact ⟨i,rfl⟩
      exact ⟨b.inMap.symm j,(b.vertex_turn (.inr j)).symm⟩
  obtain ⟨c,rfl⟩ := ex
  refine ⟨reread P b.left ((foot P).symm c),?_⟩
  simp only [frontPaths,read_ends,Equiv.apply_symm_apply]

end Pairing
end UniqueShortestPaths
