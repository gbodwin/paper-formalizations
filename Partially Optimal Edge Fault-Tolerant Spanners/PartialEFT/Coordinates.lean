import PartialEFT.Orbit

namespace PartialEFT.Suzuki.Twist
open Classical

variable {K : Type} [Field K] [CharP K 2] (T : Twist K)

/-- Coolsaet §10, expressions immediately before (105), with
(w,x,y,z) = (k3,k6,k5,k4). The zero chart is his separate case (106). -/
def Equations (w x y z : K) : Prop :=
  if w=0 then x=0 ∧ y=0 ∧ z ≠ 0 else
    T.aut z*w^2 + T.aut x*w*z + T.aut x*y*x + T.aut w*y^2 = 0 ∧
    T.aut y*w^2 + T.aut x*x^2 + T.aut w*w*z + T.aut w*y*x = 0

theorem parameter (w x y z : K) (hw : w ≠ 0) :
    T.Equations w x y z ↔ z = w*T.norm (x/w) (y/w) := by
  have k : T.aut w ≠ 0 := by simpa using hw
  unfold Equations
  rw [ite_eq_right hw]
  have c : z = w*T.norm (x/w) (y/w) ↔
      T.aut w*w*z = T.aut y*w^2 + T.aut x*x^2 + T.aut w*y*x := by
    rw [norm,map_div₀,map_div₀]
    field_simp
    constructor <;> intro h <;> grind
  rw [c]
  constructor
  · rintro ⟨_,h⟩
    grind
  · intro h
    refine ⟨?_,by grind⟩
    have a := congrArg T.aut h
    simp only [map_mul,map_add,map_pow,T.twice] at a
    apply mul_left_cancel₀ k
    rw [mul_zero]
    grind

/-- A nonzero solution has one projective representative in the chart. -/
theorem decode (w x y z : K) :
    T.Equations w x y z ↔
      ∃ d, ∃ t : K, t ≠ 0 ∧ (w,x,y,z) = t • T.ray d := by
  constructor
  · intro h
    by_cases hw : w=0
    · rw [Equations,ite_eq_left hw] at h
      exact ⟨none,z,h.2.2,by simp [hw,h.1,h.2.1,ray]⟩
    · exact ⟨some (x/w,y/w),w,hw,by
        simp [ray,mul_div_cancel₀ _ hw,(T.parameter w x y z hw).mp h]⟩
  · rintro ⟨_|⟨a,b⟩,t,ht,eq⟩
    · simp [ray] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      simp [Equations,ht]
    · simp [ray] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      rw [T.parameter _ _ _ _ ht]
      simp [mul_div_cancel_left₀ _ ht]

omit [CharP K 2] in
theorem pair_unique {u v : Direction K} {a b : K} (ha : a ≠ 0)
    (eq : a • T.ray u = b • T.ray v) : u = v ∧ a = b := by
  have h : T.ray u = (a⁻¹*b) • T.ray v := by rw [mul_smul,← eq,inv_smul_smul₀ ha]
  obtain ⟨uv,e⟩ := T.unique_ray h
  exact ⟨uv,by rw [← mul_one a,← e,← mul_assoc,mul_inv_cancel₀ ha,one_mul]⟩

end PartialEFT.Suzuki.Twist
