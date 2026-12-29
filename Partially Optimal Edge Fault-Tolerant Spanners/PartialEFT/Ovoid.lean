import PartialEFT.Twist

namespace PartialEFT.Suzuki
variable {K : Type} [Field K] [CharP K 2]
namespace Twist
variable (T : Twist K)

/-- The norm of a translated pair is its symplectic pairing with the origin
of translation, in the four-dimensional ovoid chart. -/
theorem difference (a b x y : K) :
    T.norm (x+a) (y+b+T.aut a*(x+a)) = T.norm x y + T.norm a b + a*y + b*x := by
  simp only [norm,map_add,map_mul,T.twice]
  grind

theorem separate {a b x y : K} (h : (a,b) ≠ (x,y)) :
    T.norm x y + T.norm a b + a*y + b*x ≠ 0 := by
  rw [← T.difference,Ne,T.norm_zero]
  intro z
  exact h (Prod.ext (by change a=x; grind) (by change b=y; grind))

theorem reverse_norm (a b : K) (h : T.norm a b ≠ 0) :
    T.norm (b/T.norm a b) (a/T.norm a b) = (T.norm a b)⁻¹ := by
  have h' : T.aut (T.norm a b) ≠ 0 := by simpa using h
  have p : ∀ x : K, T.aut (x/T.norm a b) = T.aut x / T.aut (T.norm a b) :=
    fun x => map_div₀ T.aut x _
  rw [norm,p,p]
  field_simp
  simp only [norm,map_add,map_mul,map_pow,T.twice]
  grind

theorem radial {a b t : K} (ne : T.norm a b ≠ 0)
    (h : T.norm (t*a) (t*b) = t*T.norm a b) : t = 0 ∨ t = 1 := by
  by_cases z : t = 0
  · exact .inl z
  right
  have ht : T.norm (t*a) (t*b) ≠ 0 := by rw [h]; exact mul_ne_zero z ne
  have r := T.reverse_norm _ _ ht
  rw [h,mul_div_mul_left _ _ z,mul_div_mul_left _ _ z,T.reverse_norm a b ne] at r
  exact mul_right_cancel₀ ne (by rw [one_mul]; exact (inv_injective r).symm)

theorem secant {a b x y u v t : K} (ne : (a,b) ≠ (x,y))
    (s : u = a+t*(x+a)) (r : v = b+t*(y+b))
    (norms : T.norm u v = T.norm a b + t*(T.norm x y+T.norm a b)) :
    t = 0 ∨ t = 1 := by
  have gap : T.norm (x+a) (y+b+T.aut a*(x+a)) ≠ 0 := by
    rw [T.difference]
    exact T.separate ne
  apply T.radial gap
  rw [show t*(x+a) = u+a by grind,
      show t*(y+b+T.aut a*(x+a)) = v+b+T.aut a*(u+a) by grind,
      T.difference,T.difference,norms]
  grind

/-- Normalized representatives in coordinate order (k3,k6,k5,k4)
from Coolsaet (105) and (106). -/
def ray : Option (K × K) → K × K × K × K
  | none => (0,0,0,1)
  | some (x,y) => (1,x,y,T.norm x y)

omit [CharP K 2] in
theorem ray_ne (u : Option (K × K)) : T.ray u ≠ 0 := by
  rcases u with _|⟨x,y⟩ <;> simp [ray,Prod.ext_iff]

omit [CharP K 2] in
theorem unique_ray {u v : Option (K × K)} {t : K}
    (h : T.ray u = t • T.ray v) : u=v ∧ t=1 := by
  rcases u with _|⟨a,b⟩ <;> rcases v with _|⟨x,y⟩ <;>
    simp [ray,Prod.smul_mk,smul_eq_mul] at h ⊢ <;> grind

def pairing (a b : K × K × K × K) : K :=
  a.1*b.2.2.2 + a.2.2.2*b.1 + a.2.1*b.2.2.1 + a.2.2.1*b.2.1

theorem skew {p q : Option (K × K)} (ne : p ≠ q) :
    pairing (T.ray p) (T.ray q) ≠ 0 := by
  rcases p with _|⟨a,b⟩ <;> rcases q with _|⟨x,y⟩
  · contradiction
  · simp [pairing,ray]
  · simp [pairing,ray]
  · simpa only [pairing,ray,one_mul,mul_one] using T.separate (fun h => ne (congrArg some h))

/-- A line through any two different directions contains no third direction. -/
theorem no_third {p q r : Option (K × K)} (ne : p ≠ q) (s t : K)
    (h : T.ray r = s • T.ray p + t • T.ray q) : r=p ∨ r=q := by
  by_cases m : s=0
  · rw [m,zero_smul,zero_add] at h
    exact .inr (T.unique_ray h).1
  by_cases n : t=0
  · rw [n,zero_smul,add_zero] at h
    exact .inl (T.unique_ray h).1
  rcases p with _|⟨a,b⟩ <;> rcases q with _|⟨x,y⟩ <;> rcases r with _|⟨u,v⟩ <;>
    simp only [ray,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq,
      mul_one,mul_zero,zero_add,add_zero] at h <;> try contradiction
  all_goals try solve | grind
  have z := T.secant (a:=a) (b:=b) (x:=x) (y:=y) (u:=u) (v:=v) (t:=t)
    (fun e => ne (congrArg some e)) (by grind) (by grind) (by grind)
  grind

end Twist
end PartialEFT.Suzuki
