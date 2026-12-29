import PartialEFT.Coordinates

namespace PartialEFT.Suzuki.Twist
variable {K : Type} [Field K] [CharP K 2] (T : Twist K)
abbrev Four (K : Type) := K × K × K × K

/-- Restricted Wilson generators in the basis
(w''_{-3}, w'_{-3}, w'_{-4}, w''_{-4}). -/
def flip (v : Four K) : Four K := (v.2.2.2,v.2.2.1,v.2.1,v.1)
def short (v : Four K) : Four K :=
  (v.1,v.2.1+v.1,v.2.2.1+v.2.1,v.2.2.2+v.2.2.1+v.2.1+v.1)
def torus (u : K) (v : Four K) : Four K :=
  (v.1,T.aut u/u*v.2.1,u*v.2.2.1,T.aut u*v.2.2.2)

/-- Projective orbit expressed on all nonzero representatives. -/
inductive Reach : Four K → Prop
  | base : Reach (0,0,0,1)
  | turn {v} : Reach v → Reach (flip v)
  | move {v} : Reach v → Reach (short v)
  | diag {v} (u : K) : u ≠ 0 → Reach v → Reach (T.torus u v)
  | scale {v} (u : K) : u ≠ 0 → Reach v → Reach (u • v)

theorem shift_norm (x y : K) : T.norm (x+1) (y+x) = T.norm x y + y + x + 1 := by
  simp only [norm,map_add,map_one]
  grind

omit [CharP K 2] in
theorem scale_norm (a x y : K) :
    T.norm (a*x) (a*T.aut a*y) = a^2*T.aut a*T.norm x y := by
  simp only [norm,map_mul,T.twice]
  ring

omit [CharP K 2] in
theorem dial (u : K) (hu : u ≠ 0) :
    let a := T.aut u/u
    a*T.aut a = u ∧ a^2*T.aut a = T.aut u := by
  have ne : T.aut u ≠ 0 := by simpa using hu
  dsimp only
  rw [map_div₀,T.twice]
  constructor <;> field_simp

omit [CharP K 2] in
theorem torus_ray (u x y : K) (hu : u ≠ 0) :
    T.torus u (T.ray (some (x,y))) =
      T.ray (some (T.aut u/u*x,u*y)) := by
  have a := T.scale_norm (T.aut u/u) x y
  rw [(T.dial u hu).1,(T.dial u hu).2] at a
  simp [torus,ray,a]

theorem flip_ray (p : Direction K) :
    ∃ q, ∃ t : K, t ≠ 0 ∧ flip (T.ray p) = t • T.ray q := by
  rcases p with _|⟨x,y⟩
  · exact ⟨some (0,0),1,one_ne_zero,by simp [flip,ray,norm]⟩
  by_cases z : T.norm x y = 0
  · obtain ⟨rfl,rfl⟩ := (T.norm_zero x y).mp z
    exact ⟨none,1,one_ne_zero,by simp [ray,flip,z]⟩
  · exact ⟨some (y/T.norm x y,x/T.norm x y),T.norm x y,z,by
      simp [ray,flip,T.reverse_norm x y z,mul_div_cancel₀ _ z,mul_inv_cancel₀ z]⟩

theorem sound {v : Four K} (h : T.Reach v) :
    ∃ p, ∃ t : K, t ≠ 0 ∧ v = t • T.ray p := by
  induction h with
  | base => exact ⟨none,1,one_ne_zero,by simp [ray]⟩
  | turn _ ih =>
    obtain ⟨p,t,nt,rfl⟩ := ih
    obtain ⟨q,s,ns,b⟩ := T.flip_ray p
    exact ⟨q,t*s,mul_ne_zero nt ns,by rw [mul_smul,← b]; rfl⟩
  | move _ ih =>
    obtain ⟨_|⟨x,y⟩,t,nt,rfl⟩ := ih
    · exact ⟨none,t,nt,by simp [ray,short]⟩
    · exact ⟨some (x+1,y+x),t,nt,by simp [ray,short,T.shift_norm,mul_add]⟩
  | diag u nu _ ih =>
    obtain ⟨p,t,nt,rfl⟩ := ih
    have commute : T.torus u (t • T.ray p) = t • T.torus u (T.ray p) := by
      simp [torus,mul_left_comm]
    rw [commute]
    rcases p with _|⟨x,y⟩
    · exact ⟨none,t*T.aut u,mul_ne_zero nt (by simpa using nu),by simp [ray,torus]⟩
    · exact ⟨_,t,nt,congrArg (t • ·) (T.torus_ray u x y nu)⟩
  | scale u nu _ ih =>
    obtain ⟨p,t,nt,rfl⟩ := ih
    exact ⟨p,u*t,mul_ne_zero nu nt,(mul_smul _ _ _).symm⟩

end PartialEFT.Suzuki.Twist
