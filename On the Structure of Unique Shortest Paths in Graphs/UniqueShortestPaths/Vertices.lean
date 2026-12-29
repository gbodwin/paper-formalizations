import UniqueShortestPaths.Connected

/-! The vertices of the topological realization are precisely the
alternating corner orbits already used by the finite proof. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

open scoped unitInterval
def sidePt (r : I) : Tri := Frame.tri 1 1 r
@[simp] theorem side_zero (r : I) : (sidePt r).val 0 = 0 := by
  simpa [sidePt] using Frame.at0 1 1 r
@[simp] theorem side_one (r : I) : (sidePt r).val 1 = r.val := by
  simpa [sidePt] using Frame.at1 1 1 r
@[simp] theorem side_two (r : I) : (sidePt r).val 2 = 1-r.val := by
  simpa [sidePt] using Frame.at2 1 1 r

def cornerAt (f : Flag P Q) := if f.2 then endPt P Q f.1 else base P Q f.1
variable (b : Pairing P Q)

def node (c : AllCorners P Q) := b.scheme.put ((base P Q).symm c,false) (sidePt 0)

theorem at_node (f : Flag P Q) : b.scheme.put f (sidePt 0) = b.node (cornerAt f) := by
  rcases f with ⟨d,_|_⟩
  · simp [cornerAt,node]
  exact b.scheme.seam 1 (d,true) _ (by simp)

theorem paired_nodes (d : Dart P) (t : Bool) :
    b.node (cornerAt (.inl d,t)) = b.node (cornerAt (.inr (b.glue d),t)) := by
  rw [← at_node,← at_node]
  exact b.scheme.seam 0 (.inl d,t) _ (by simp)

theorem turn_node (c : AllCorners P Q) : b.node (b.turn c) = b.node c := by
  cases c with
  | inl c =>
    obtain ⟨d,rfl⟩ := (foot P).surjective c
    change b.node (.inr (b.outMap _)) = _
    rw [outMap,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (b.paired_nodes d false).symm
  | inr c =>
    obtain ⟨d,rfl⟩ := (b.glue.trans (tip Q)).surjective c
    change b.node (.inl (b.inMap.symm (tip Q (b.glue d)))) = _
    simp only [inMap,Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply,
      Equiv.symm_symm]
    exact b.paired_nodes d true

theorem label_stays (i : Axis) (hi : i ≠ 2) (f : Flag P Q) :
    b.vertex (cornerAt (b.adjacent i f)) = b.vertex (cornerAt f) := by
  fin_cases i
  · rcases f with ⟨d|e,t⟩
    · cases t
      · exact (b.endpoint_gluing d).1.symm
      exact (b.endpoint_gluing d).2.symm
    obtain ⟨d,rfl⟩ := b.glue.surjective e
    simp only [adjacent,mate,Sum.elim_inr,Function.comp_apply,Equiv.symm_apply_apply]
    cases t
    · exact (b.endpoint_gluing d).1
    exact (b.endpoint_gluing d).2
  · rcases f with ⟨d,_|_⟩ <;> simp [cornerAt,adjacent]
  exact (hi rfl).elim

variable [Finite J]
def pointOf : b.Vertex → b.scheme.Space :=
  Quotient.lift b.node (by
    intro c d h
    obtain ⟨n,rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
      (show b.turn.SameCycle c d from h)
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,b.turn_node]; exact ih)

theorem recover (f : Flag P Q) :
    b.scheme.put f (sidePt 0) = b.pointOf (b.vertex (cornerAt f)) := b.at_node f

theorem faithful : Function.Injective b.pointOf := by
  have h {x y : Flag P Q} (h : b.scheme.Reach (Scheme.zeroes (sidePt 0)) x y) :
      b.vertex (cornerAt x) = b.vertex (cornerAt y) := by
    induction h with
    | rel _ _ e =>
      obtain ⟨j,hj,rfl⟩ := e
      exact (b.label_stays j (by intro he; subst j; simp [Scheme.zeroes] at hj) _).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  intro x y
  induction x using Quotient.inductionOn with | _ c =>
  induction y using Quotient.inductionOn with | _ d =>
  intro he
  have hh := h ((b.scheme.put_eq ((base P Q).symm c,false) ((base P Q).symm d,false)
    (sidePt 0) (sidePt 0)).mp he).2
  simpa [cornerAt,vertex] using hh

end UniqueShortestPaths.Pairing
