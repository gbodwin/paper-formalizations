import UniqueShortestPaths.Polar

/-! Barycentric coordinates in a sector of a vertex star. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}

abbrev Frame := Equiv.Perm Axis

namespace Frame
variable (a : Frame)

def coords (r u : I) (i : Axis) : ℝ :=
  if i = a 0 then 1 - r.val else if i = a 1 then r.val * u.val else r.val * (1 - u.val)

def tri (r u : I) : Tri :=
  ⟨coords a r u,by
    constructor
    · intro i
      simp only [coords]
      split
      · exact sub_nonneg.mpr r.property.2
      split
      · exact mul_nonneg r.property.1 u.property.1
      exact mul_nonneg r.property.1 (sub_nonneg.mpr u.property.2)
    rw [← Equiv.sum_comp a,Fin.sum_univ_three]
    simp [coords]
    ring⟩

@[simp] theorem at0 (r u : I) : (tri a r u).val (a 0) = 1 - r.val := by simp [tri,coords]
@[simp] theorem at1 (r u : I) : (tri a r u).val (a 1) = r.val * u.val := by simp [tri,coords]
@[simp] theorem at2 (r u : I) : (tri a r u).val (a 2) = r.val * (1-u.val) := by simp [tri,coords]

theorem trinity (i : Axis) : i = a 0 ∨ i = a 1 ∨ i = a 2 := by
  obtain ⟨j,rfl⟩ := a.surjective i
  fin_cases j <;> simp

theorem ext {t v : Tri} (h0 : t.val (a 0) = v.val (a 0))
    (h1 : t.val (a 1) = v.val (a 1)) (h2 : t.val (a 2) = v.val (a 2)) : t = v := by
  apply Subtype.ext
  funext i
  rcases trinity a i with rfl|rfl|rfl <;> assumption

theorem sum (t : Tri) : t.val (a 0) + t.val (a 1) + t.val (a 2) = 1 := by
  rw [← Fin.sum_univ_three (fun i => t.val (a i)), Equiv.sum_comp,total]

theorem surj (t : Tri) : ∃ r u, tri a r u = t := by
  let r : I := ⟨1 - t.val (a 0),sub_nonneg.mpr (bound t _),sub_le_self _ (nn t _)⟩
  have hr : r.val = t.val (a 1) + t.val (a 2) := by
    change 1 - t.val (a 0) = _
    linarith [sum a t]
  obtain ⟨u,hu⟩ : ∃ u : I, r.val * u.val = t.val (a 1) := by
    rcases r.property.1.eq_or_lt with h|h
    · exact ⟨0,by linarith [nn t (a 1),nn t (a 2), show r.val * (0 : I).val = 0 by simp]⟩
    exact ⟨⟨t.val (a 1) / r.val, div_nonneg (nn t _) h.le,
      (div_le_one h).mpr (by linarith [nn t (a 2)])⟩,mul_div_cancel₀ _ h.ne'⟩
  refine ⟨r,u,ext a ?_ ?_ ?_⟩
  · simp [r]
  · rw [at1,hu]
  rw [at2,mul_sub,mul_one,hu,hr,add_sub_cancel_left]

theorem tri_cont : Continuous (fun z : I × I => tri a z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  simp only [coords]
  split_ifs <;> fun_prop
end Frame

namespace Scheme
variable (s : Scheme F) (a : Frame)

def order (x : F) : Frame :=
  if s.sign x then (Equiv.swap (1 : Axis) 2).trans a else a

@[simp] theorem pivot (x : F) : s.order a x 0 = a 0 := by
  unfold order
  split <;> simp [Equiv.swap_apply_def]

theorem change1 (i : Axis) (x : F) : s.order a (s.cross i x) 1 = s.order a x 2 := by
  simp only [order,s.flip]
  cases s.sign x <;> simp
theorem change2 (i : Axis) (x : F) : s.order a (s.cross i x) 2 = s.order a x 1 := by
  simp only [order,s.flip]
  cases s.sign x <;> simp

def spin : Equiv.Perm F where
  toFun x := s.cross (s.order a x 2) x
  invFun x := s.cross (s.order a x 1) x
  left_inv x := by dsimp; rw [change1,s.twice]
  right_inv x := by dsimp; rw [change2,s.twice]

theorem sides (x : F) (i : Axis) (h : i ≠ a 0) :
    i = s.order a x 1 ∨ i = s.order a x 2 :=
  (Frame.trinity (s.order a x) i).resolve_left (by rwa [pivot])

def sector (x : F) (r u : I) := s.put x (Frame.tri (s.order a x) r u)

theorem step (x : F) (r : I) : s.sector a x r 1 = s.sector a (s.spin a x) r 0 := by
  have he : Frame.tri (s.order a x) r 1 = Frame.tri (s.order a (s.spin a x)) r 0 := by
    apply Frame.ext (s.order a x)
    · rw [Frame.at0,pivot,← s.pivot a (s.spin a x),Frame.at0]
    · rw [Frame.at1,show s.order a x 1 = s.order a (s.spin a x) 2 from (s.change2 _ _ _).symm]
      rw [Frame.at2]
      simp
    rw [Frame.at2,show s.order a x 2 = s.order a (s.spin a x) 1 from (s.change1 _ _ _).symm]
    rw [Frame.at1]
    simp
  unfold sector
  rw [← he]
  exact s.seam (s.order a x 2) x _ (by simp)

end Scheme
end UniqueShortestPaths.Surface
