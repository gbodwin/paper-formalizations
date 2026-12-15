import OnlineReachabilityPreservers.CedarPaths

/-! Displacement tests when the long coordinate is the layer. The order of its labels is arbitrary. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K] {f : K →+* K} (h : Period f)

theorem ray_add (a b : Fixed f) (x : K) :
    ray h a x + ray h b x = ray h (a+b) x := by
  simp only [ray,Prod.mk_add_mk,Subfield.coe_add,add_mul]

theorem triangle (odd : (2:K) ≠ 0) {a b c : Fixed f} {x y w : K}
    (aa : a ≠ 0) (xy : x ≠ y) (xw : x ≠ w) (coeff : a+b+c = 0)
    (sum : ray h a x + ray h b y + ray h c w = 0) : False :=
  isolate h odd (b := b) (c := 0) (d := c) aa xy xy xw (by rw [add_zero]; exact coeff)
    (by rw [ray_zero,add_zero];exact sum)

theorem long {L : ℕ} (e : Fin L → K) (distinct : Function.Injective e)
    (odd : (2:K) ≠ 0) : Tests (fun (s : Fixed f) i => ray h s (e i)) := by
  constructor
  · intro a b i j lt ne eq
    apply lt.ne
    apply distinct
    apply ray_inj h (sub_ne_zero.mpr ne)
    rw [← ray_sub,← ray_sub]
    unfold step at eq
    linear_combination (norm := abel) -eq
  · intro a b c i j k ij jk ab bc ac eq
    apply triangle h odd (a := c-a) (b := a-b) (c := b-c)
      (x := e i) (y := e j) (w := e k)
      (sub_ne_zero.mpr ac.symm) (distinct.ne ij.ne) (distinct.ne (ij.trans jk).ne)
      (by abel)
    rw [← ray_sub,← ray_sub,← ray_sub]
    unfold step at eq
    linear_combination (norm := abel) eq
  · intro a b c d i j k l ij jk kl ab bc cd ad eq
    apply isolate h odd (a := d-a) (b := a-b) (c := b-c) (d := c-d)
      (x := e i) (y := e j) (z := e k) (w := e l)
      (sub_ne_zero.mpr ad.symm) (distinct.ne ij.ne) (distinct.ne (ij.trans jk).ne)
      (distinct.ne ((ij.trans jk).trans kl).ne) (by abel)
    rw [← ray_sub,← ray_sub,← ray_sub,← ray_sub]
    unfold step at eq
    linear_combination (norm := abel) eq

end OnlineReachabilityPreservers.Cedar
