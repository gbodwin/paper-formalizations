import OnlineReachabilityPreservers.CedarCubic

/-! A family of directions in a seven-dimensional space over the fixed field. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] (f : K →+* K)

abbrev Fixed := f.eqLocusField (RingHom.id K)
abbrev Space := K × K × Fixed f

variable {f}
def ray (h : Period f) (s : Fixed f) (x : K) : Space f :=
  (s.val*x,s.val*x^2,s*⟨volume f x,volume_fixed f h x⟩)

theorem ray_sub (h : Period f) (a b : Fixed f) (x : K) :
    ray h a x - ray h b x = ray h (a-b) x := by
  simp only [ray,Prod.mk_sub_mk,Subfield.coe_sub,sub_mul]

theorem ray_zero (h : Period f) (x : K) : ray h 0 x = 0 := by
  simp [ray]

theorem ray_inj (h : Period f) {a : Fixed f} (nz : a ≠ 0) :
    Function.Injective (ray h a) := by
  intro x y eq
  have ne : a.val ≠ 0 := fun e => nz (Subtype.ext e)
  exact mul_left_cancel₀ ne (congrArg Prod.fst eq)

set_option maxHeartbeats 600000 in
theorem isolate (h : Period f) (odd : (2:K) ≠ 0)
    {a b c d : Fixed f} {x y z w : K}
    (aa : a ≠ 0) (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (coeff : a+b+c+d = 0)
    (sum : ray h a x + ray h b y + ray h c z + ray h d w = 0) : False := by
  have one := congrArg Prod.fst sum
  have two := congrArg (fun p => p.2.1) sum
  have norm := congrArg (fun p => p.2.2.val) sum
  have zero := congrArg Subtype.val coeff
  simp only [ray,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
    Subfield.coe_add,Subfield.coe_zero,Subfield.coe_mul] at one two norm zero
  refine independent f h odd (a := a.val) (b := b.val) (c := c.val)
    (u := x-w) (v := y-w) (s := z-w) (w := w)
    a.property b.property c.property (fun e => aa (Subtype.ext e))
    (sub_ne_zero.mpr xw) (fun e => xy (sub_left_inj.mp e)) (fun e => xz (sub_left_inj.mp e)) ?_ ?_ ?_
  · linear_combination one - w*zero
  · linear_combination two - 2*w*one + w^2*zero
  · simp only [add_sub_cancel]
    linear_combination norm - volume f w*zero

end OnlineReachabilityPreservers.Cedar
