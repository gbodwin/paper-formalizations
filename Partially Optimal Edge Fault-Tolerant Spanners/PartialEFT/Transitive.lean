import PartialEFT.Panel

namespace PartialEFT.Suzuki.Twist
variable {K : Type} [Field K] [CharP K 2] (T : Twist K)

omit [CharP K 2] in
theorem dilation (a : K) (ha : a ≠ 0) {x y : K} (h : T.Reach (T.ray (some (x,y)))) :
    T.Reach (T.ray (some (a*x,a*T.aut a*y))) := by
  have nz : T.aut a ≠ 0 := by simpa using ha
  have eq : T.aut (a*T.aut a)/(a*T.aut a) = a := by
    rw [map_mul,T.twice]
    field_simp
  have b := Reach.diag _ (mul_ne_zero ha nz) h
  rw [torus_ray _ _ _ _ (mul_ne_zero ha nz),eq] at b
  exact b

theorem translate (a : K) {x y : K} (h : T.Reach (T.ray (some (x,y)))) :
    T.Reach (T.ray (some (x+a,y+T.aut a*x))) := by
  by_cases ha : a=0
  · simpa [ha] using h
  have nz : T.aut a ≠ 0 := by simpa using ha
  have moved := Reach.move (T.dilation a⁻¹ (inv_ne_zero ha) h)
  have eq : ∀ u v, short (T.ray (some (u,v))) = T.ray (some (u+1,v+u)) := by
    intro u v
    simp [short,ray,T.shift_norm]
  rw [eq] at moved
  have b := T.dilation a ha moved
  rw [mul_add a, mul_inv_cancel_left₀ ha,mul_one,mul_add,map_inv₀,
      show a*T.aut a*(a⁻¹*(T.aut a)⁻¹*y) = y by field_simp,
      show a*T.aut a*(a⁻¹*x) = T.aut a*x by field_simp] at b
  exact b

theorem every_ray (d : Direction K) : T.Reach (T.ray d) := by
  rcases d with _|⟨x,y⟩
  · exact .base
  have origin : T.Reach (T.ray (some (0,0))) := by
    simpa [ray,norm,flip] using (Reach.turn (T := T) Reach.base)
  have vertical : T.Reach (T.ray (some (0,y))) := by
    by_cases hy : y=0
    · simpa [hy] using origin
    let a := T.aut y/y
    have p : T.aut a*a = y := (mul_comm _ _).trans (T.dial y hy).1
    simpa only [zero_add,mul_zero,CharTwo.add_self_eq_zero,p] using
      T.translate a (T.translate a origin)
  simpa using T.translate x vertical

theorem orbit_eq (w x y z : K) :
    T.Reach (w,x,y,z) ↔ T.Equations w x y z := by
  rw [T.decode]
  refine ⟨T.sound,?_⟩
  rintro ⟨p,t,ht,eq⟩
  rw [eq]
  exact Reach.scale _ ht (T.every_ray p)

end PartialEFT.Suzuki.Twist
