import UniqueShortestPaths.Spin

/-! An interior point of a star has only the polar-coordinate identifications. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}
namespace Scheme
open Polar Equiv.Perm
variable (s : Scheme F) (a : Frame)

theorem only_wall {A : Finset Axis} {i : Axis} (ha : ∀ j ∈ A, j = i)
    {x y : F} (h : s.Reach A x y) : y = x ∨ (i ∈ A ∧ y = s.cross i x) := by
  induction h with
  | rel x y h =>
    obtain ⟨j,hj,rfl⟩ := h
    obtain rfl := ha j hj
    exact .inr ⟨hj,rfl⟩
  | refl => exact .inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl|⟨hi,rfl⟩
    · exact .inl rfl
    exact .inr ⟨hi,(s.twice _ _).symm⟩
  | trans _ _ _ _ _ ih ik =>
    rcases ih with rfl|⟨hi,rfl⟩
    · exact ik
    rw [s.twice] at ik
    exact ik.elim (fun e => .inr ⟨hi,e⟩) (fun e => .inl e.2)

theorem sector_unique {x y : F} {r u t v : I}
    (hr : r.val < 1) (hu : u.val < 1) (hv : v.val < 1)
    (h : s.sector a x r u = s.sector a y t v) :
    r = t ∧ (r = 0 ∨ (x = y ∧ u = v)) := by
  obtain ⟨e,hxy⟩ := (s.put_eq _ _ _ _).mp h
  have er := congrArg (fun w : Tri => w.val (a 0)) e
  change (Frame.tri _ _ _).val _ = (Frame.tri _ _ _).val _ at er
  rw [← s.pivot a x,Frame.at0,pivot,← s.pivot a y,Frame.at0] at er
  obtain rfl : r = t := Subtype.ext (by linarith)
  refine ⟨rfl,?_⟩
  rcases r.property.1.eq_or_lt with hz|hz
  · exact .inl (Subtype.ext hz.symm)
  right
  have hw : ∀ j ∈ zeroes (Frame.tri (s.order a x) r u), j = s.order a x 1 := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    rcases Frame.trinity (s.order a x) j with rfl|rfl|rfl
    · rw [Frame.at0] at hj'
      exact ((sub_pos.mpr hr).ne' hj').elim
    · rfl
    rw [Frame.at2] at hj'
    exact ((mul_pos hz (sub_pos.mpr hu)).ne' hj').elim
  rcases s.only_wall hw hxy with rfl|⟨hi,rfl⟩
  · have he := congrArg (fun w : Tri => w.val (s.order a y 1)) e
    simp only [Frame.at1] at he
    exact ⟨rfl,Subtype.ext (mul_left_cancel₀ hz.ne' he)⟩
  have hi' := (Finset.mem_filter.mp hi).2
  rw [e] at hi'
  have he := Frame.at2 (s.order a (s.cross (s.order a x 1) x)) r v
  rw [change2] at he
  rw [he] at hi'
  exact ((mul_pos hz (sub_pos.mpr hv)).ne' hi').elim

variable [Finite F] (x : F)

theorem unique (z : OpenDisk) (w : Disk)
    (h : (s.fan a x).interior z = (s.fan a x).fill w) : includeDisk z = w := by
  obtain ⟨k,r,u,hr,hu,hk,he⟩ := (s.fan a x).represent z
  obtain ⟨l,t,v,hv,rfl⟩ := full (n := s.degree a x) w
  rw [he,Fan.fill_sector] at h
  rw [← hk]
  obtain ⟨rfl,hz|⟨hkl,rfl⟩⟩ := s.sector_unique a hr hu hv
    (show s.sector a (s.chamber a x k) r u = s.sector a (s.chamber a x l) t v from h)
  · subst r
    apply Subtype.ext
    simp [loc]
  rw [s.distinct a x hkl]

end Scheme
end UniqueShortestPaths.Surface
