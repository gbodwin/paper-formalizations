import UniqueShortestPaths.Winding
import UniqueShortestPaths.CyclicReading

/-! Shrinking a boundary contour into the domain of the orientation
comparison. Only the center needs to be an interior point. The
outer endpoints are allowed to lie on the attaching circle. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Contour
open Topology Set
open scoped Classical unitInterval
variable {X : Type*} [TopologicalSpace X]

theorem disk_convex : Convex ℝ (Metric.closedBall (0:ℂ) 1) := by
  intro x hx y hy a b ha hb he
  simp only [Metric.mem_closedBall,dist_zero_right] at hx hy ⊢
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

def shrink (x : Disk) : C(I × Disk,Disk) where
  toFun p := ⟨(1 - p.1.val) • x.val + p.1.val • p.2.val,
    disk_convex x.property p.2.property
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

@[simp] theorem shrink_zero (x y : Disk) : shrink x (0,y) = x := by
  ext1
  simp [shrink]

@[simp] theorem shrink_one (x y : Disk) : shrink x (1,y) = y := by
  ext1
  simp [shrink]

theorem shrink_sub (x y : Disk) (t : I) :
    (shrink x (t,y)).val - x.val = (t.val : ℂ) * (y.val - x.val) := by
  change (1 - t.val) • x.val + t.val • y.val - x.val = _
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem shrink_ne {x y : Disk} (h : y ≠ x) {t : I} (ht : 0 < t) :
    shrink x (t,y) ≠ x := by
  intro he
  have hn : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t.val from ht))
  have z := shrink_sub x y t
  rw [he,sub_self] at z
  exact h (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left hn)))

theorem shrink_in {x : Disk} (hx : ‖x.val‖ < 1) (y : Disk) {t : I} (ht : t < 1) :
    ‖(shrink x (t,y)).val‖ < 1 := by
  have hy : ‖y.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
  have ht' : t.val < 1 := ht
  change ‖(1 - t.val) • x.val + t.val • y.val‖ < 1
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht'.le),
    Real.norm_of_nonneg t.property.1]
  nlinarith [mul_lt_mul_of_pos_left hx (sub_pos.mpr ht'),mul_le_mul_of_nonneg_left hy t.property.1]

theorem small_scale {x : Disk} (F : C(Disk,X)) {U : Set X} (ho : IsOpen U) (hx : F x ∈ U) :
    ∃ a : I, 0 < a ∧ a < 1 ∧ ∀ y, F (shrink x (a,y)) ∈ U := by
  have h1 : ({0} : Set I) ×ˢ (univ : Set Disk) ⊆ (F.comp (shrink x)) ⁻¹' U := by
    rintro ⟨u,y⟩ ⟨hu,_⟩
    obtain rfl : u = 0 := hu
    simpa using hx
  obtain ⟨V,W,hv,_,ht,hw,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (ho.preimage (F.comp (shrink x)).continuous) h1
  have hc : (0 : I) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨a,ha,ha₀,ha₁⟩ := mem_closure_iff.mp hc V hv (ht rfl)
  exact ⟨a,ha₀,ha₁,fun y => h (show (a,y) ∈ V ×ˢ W from ⟨ha,hw trivial⟩)⟩

def scalePath (a : I) : C(I,I) where
  toFun t := ⟨(1-t.val)*a.val+t.val, by
    have he : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
    exact ⟨add_nonneg (mul_nonneg he a.property.1) t.property.1,by
      linarith [mul_le_mul_of_nonneg_left a.property.2 he]⟩⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

@[simp] theorem scalePath_zero (a : I) : scalePath a 0 = a := by
  ext1
  simp [scalePath]

@[simp] theorem scalePath_one (a : I) : scalePath a 1 = 1 := by
  ext1
  simp [scalePath]

theorem scalePath_pos {a : I} (ha : 0 < a) (s : I) : 0 < scalePath a s := by
  change 0 < (1-s.val)*a.val+s.val
  have hp : 0 < a.val := ha
  nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr a.property.2)]

theorem mul_const {p q : I → ℂ} {w : ℂ} (h : Contour p q w) (c : ℂ) (hc : c ≠ 0) :
    Contour (fun t => c * p t) (fun t => c * q t) w :=
  h.change (ContinuousMap.const I (Complex.log c)) (ContinuousMap.const I (Complex.log c))
    rfl rfl (by intro t; simp [Complex.exp_log hc]) (by intro t; simp [Complex.exp_log hc])

theorem transfer {A : Set (OpenPartialHomeomorph X ℂ)} (ha : OrientedAtlas A)
    {e f : OpenPartialHomeomorph X ℂ} (he : e ∈ A) (hf : f ∈ A)
    (F : C(Disk,X)) (hF : ∀ d : Disk, ‖d.val‖ < 1 → F d ∈ e.source ∧ e (F d) = d.val)
    (x : Disk) (hx : ‖x.val‖ < 1) (hxf : F x ∈ f.source)
    (p q : C(I,Disk)) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (hp : ∀ t, F (p t) ≠ F x) (hq : ∀ t, F (q t) ≠ F x)
    (sp : ∀ s t, F (shrink x (s,p t)) ∈ f.source)
    (sq : ∀ s t, F (shrink x (s,q t)) ∈ f.source)
    {w : ℂ} (hw : Contour (fun t => (p t).val - x.val) (fun t => (q t).val - x.val) w) :
    Contour (fun t => f (F (p t)) - f (F x)) (fun t => f (F (q t)) - f (F x)) w := by
  obtain ⟨U,ho,hu,_,invar⟩ := local_invariance ha he hf (F x) ⟨(hF x hx).1,hxf⟩
  obtain ⟨a,ha₀,ha₁,small⟩ := small_scale F ho hu
  have avoids (d : Disk) (hd : F d ≠ F x) (s : I) (hs : 0 < s) :
      F (shrink x (s,d)) ≠ F x := by
    rcases (show s ≤ 1 from s.property.2).eq_or_lt with h|h
    · simpa [h] using hd
    intro eq
    have z := congrArg e eq
    rw [(hF _ (shrink_in hx _ h)).2,(hF x hx).2] at z
    exact shrink_ne (fun k => hd (congrArg F k)) hs (Subtype.ext z)
  let K (r : C(I,Disk)) : C(I,X) :=
    F.comp ((shrink x).comp ⟨fun t => (a,r t),continuous_const.prodMk r.continuous⟩)
  have hsmall : Contour (fun t => f (K p t) - f (F x)) (fun t => f (K q t) - f (F x)) w := by
    refine invar (K p) (K q) (by simp [K,h0]) (by simp [K,h1])
      (fun t => ⟨small _,avoids _ (hp t) _ ha₀⟩)
      (fun t => ⟨small _,avoids _ (hq t) _ ha₀⟩) w ?_
    have z (r : C(I,Disk)) (t : I) : e (K r t) - e (F x) = (a.val : ℂ) * ((r t).val - x.val) := by
      change e (F (shrink x (a,r t))) - e (F x) = _
      rw [(hF _ (shrink_in hx _ ha₁)).2,(hF x hx).2,shrink_sub]
    simp only [z]
    exact hw.mul_const _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < a.val from ha₀)))
  let B (r : C(I,Disk)) (z : I × I) := f (F (shrink x (scalePath a z.1,r z.2))) - f (F x)
  have bc (r : C(I,Disk)) (hr : ∀ s t, F (shrink x (s,r t)) ∈ f.source) :
      Continuous (B r) := by
    exact (f.continuousOn.comp_continuous (F.continuous.comp ((shrink x).continuous.comp
      (((scalePath a).continuous.comp continuous_fst).prodMk (r.continuous.comp continuous_snd))))
      (fun z => hr _ _)).sub continuous_const
  have bn (r : C(I,Disk)) (hr : ∀ s t, F (shrink x (s,r t)) ∈ f.source)
      (hn : ∀ t, F (r t) ≠ F x) (z : I × I) : B r z ≠ 0 :=
    sub_ne_zero.mpr (fun h => avoids _ (hn _) _ (scalePath_pos ha₀ z.1)
      (f.injOn (hr _ _) hxf h))
  have H := homotopy (bc p sp) (bc q sq) (bn p sp hp) (bn q sq hq)
    (by intro s; simp [B,h0]) (by intro s; simp [B,h1]) (v := w)
    (by simpa [K,B] using hsmall)
  simpa [B] using H

theorem exterior (f : OpenPartialHomeomorph X ℂ) (F : C(Disk,X)) (x : Disk) (y : X)
    (hy : y ∈ f.source) (p q : C(I,Disk)) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (sp : ∀ s t, F (shrink x (s,p t)) ∈ f.source ∧ F (shrink x (s,p t)) ≠ y)
    (sq : ∀ s t, F (shrink x (s,q t)) ∈ f.source ∧ F (shrink x (s,q t)) ≠ y) :
    Contour (fun t => f (F (p t)) - f y) (fun t => f (F (q t)) - f y) 0 := by
  let B (r : C(I,Disk)) (z : I × I) := f (F (shrink x (z.1,r z.2))) - f y
  have aux (r : C(I,Disk))
      (hr : ∀ s t, F (shrink x (s,r t)) ∈ f.source ∧ F (shrink x (s,r t)) ≠ y) :
      Continuous (B r) ∧ ∀ z, B r z ≠ 0 := by
    refine ⟨?_,fun z => sub_ne_zero.mpr (fun h => (hr z.1 z.2).2 (f.injOn (hr _ _).1 hy h))⟩
    exact (f.continuousOn.comp_continuous (F.continuous.comp ((shrink x).continuous.comp
      (continuous_fst.prodMk (r.continuous.comp continuous_snd))))
      (fun z => (hr _ _).1)).sub continuous_const
  obtain ⟨cp,np⟩ := aux p sp
  obtain ⟨cq,nq⟩ := aux q sq
  have H := outside cp cq np nq (by intro s; simp [B,h0]) (by intro s; simp [B,h1])
    (by intro t; simp [B])
  simpa [B] using H

end UniqueShortestPaths.Surface.Contour
end

/-! An elementary polar calculation for a small cap of a closed disk.
The front runs along the rim, the back bows into the interior. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Contour
open Set Topology
open scoped Classical unitInterval Real

def ray (θ r : ℝ) : ℂ := (r : ℂ) * (Circle.exp θ).val

@[fun_prop] theorem ray_cont {Y : Type*} [TopologicalSpace Y] (f g : Y → ℝ)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => ray (f t) (g t)) := by
  unfold ray
  fun_prop

@[simp] theorem ray_zero (r : ℝ) : ray 0 r = (r : ℂ) := by simp [ray]

theorem ray_im (θ r : ℝ) : (ray θ r).im = r * Real.sin θ := by
  simp [ray,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]

theorem ray_ne {θ r : ℝ} (h : θ ∈ Ioo (-π) π) (hn : θ ≠ 0) (hr : 0 < r) :
    (ray θ r).im ≠ 0 := by
  rw [ray_im]
  apply mul_ne_zero hr.ne'
  rcases lt_or_gt_of_ne hn with he|he
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt he h.1).ne
  exact (Real.sin_pos_of_pos_of_lt_pi he h.2).ne'

theorem ray_positive (θ r : C(I,ℝ)) (w : ℂ) (hw : w ≠ 0) (x : ℝ)
    (hθ : ∀ t, θ t ∈ Ioo (-π) π) (a : θ 0 < 0) (b : 0 < θ 1)
    (hr : ∀ t, 0 < r t) (hr₀ : r 0 = 1) (hr₁ : r 1 = 1)
    (hx : x < 1) (hmid : ∀ t, θ t = 0 → r t < x) :
    Contour (fun t => w * ray (θ t) 1 - w * (x : ℂ))
      (fun t => w * ray (θ t) (r t) - w * (x : ℂ)) (2 * π * Complex.I) := by
  have h : Contour (fun t => ray (θ t) 1 - (x : ℂ))
      (fun t => ray (θ t) (r t) - (x : ℂ)) (2 * π * Complex.I) := by
    refine positive (by fun_prop) (by fun_prop) (by rw [hr₀]) (by rw [hr₁]) ?_ ?_ ?_ ?_
    · intro t
      by_cases h : θ t = 0
      · exact .inl (by simp [h,sub_pos.mpr hx])
      exact .inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using ray_ne (hθ t) h (show (0:ℝ) < 1 by norm_num))
    · intro t
      by_cases h : θ t = 0
      · exact .inl (by simpa [h] using hmid t h)
      exact .inr (by simpa only [Complex.neg_im,Complex.sub_im,Complex.ofReal_im,sub_zero,
        neg_ne_zero] using ray_ne (hθ t) h (hr t))
    · simpa [ray_im] using Real.sin_neg_of_neg_of_neg_pi_lt a (hθ 0).1
    simpa [ray_im] using Real.sin_pos_of_pos_of_lt_pi b (hθ 1).2
  simpa only [mul_sub] using h.mul_const w hw

structure Sector where
  a : ℝ
  b : ℝ
  c : ℝ
  left : a < 0
  right : 0 < b
  short : b - a < 1
  pos : 0 < c
  small : c < 1

namespace Sector
variable (s : Sector)

def theta : C(I,ℝ) := ⟨fun t => (1-t.val)*s.a + t.val*s.b,by fun_prop⟩

@[simp] theorem theta0 : s.theta 0 = s.a := by simp [theta]
@[simp] theorem theta1 : s.theta 1 = s.b := by simp [theta]

theorem bounds (t : I) : s.theta t ∈ Icc s.a s.b := by
  change (1-t.val)*s.a + t.val*s.b ∈ Icc _ _
  have h := s.left.trans s.right
  exact ⟨by nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr h.le)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h.le)]⟩

theorem angles (t : I) : s.theta t ∈ Ioo (-π) π := by
  obtain ⟨h,k⟩ := s.bounds t
  constructor <;> linarith [s.left,s.right,s.short,Real.two_le_pi]

def back : C(I,ℝ) :=
  ⟨fun t => 1 - s.c * ((s.theta t - s.a) * (s.b - s.theta t)),by fun_prop⟩

def radius : ℝ := 1 - s.c * ((-s.a) * s.b) / 2

@[simp] theorem back0 : s.back 0 = 1 := by simp [back]
@[simp] theorem back1 : s.back 1 = 1 := by simp [back]

theorem back_bounds (t : I) : 1 - s.c < s.back t ∧ s.back t ≤ 1 := by
  obtain ⟨h,k⟩ := s.bounds t
  have hl := sub_nonneg.mpr h
  have hr := sub_nonneg.mpr k
  have hlt : (s.theta t - s.a) * (s.b - s.theta t) < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show s.b - s.theta t ≤ 1 by linarith [s.short]) hl,
      s.short]
  change 1 - s.c < 1 - s.c * _ ∧ 1 - s.c * _ ≤ 1
  constructor
  · linarith [mul_lt_mul_of_pos_left hlt s.pos]
  linarith [mul_nonneg s.pos.le (mul_nonneg hl hr)]

theorem radius_bounds : 1 - s.c < s.radius ∧ s.radius < 1 := by
  have hn := neg_pos.mpr s.left
  have hlt : -s.a * s.b < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show s.b ≤ 1 by linarith [s.short,s.left]) hn.le,
      s.short,s.right]
  unfold radius
  constructor <;> linarith [mul_lt_mul_of_pos_left hlt s.pos, s.pos,
    mul_pos s.pos (mul_pos hn s.right)]

theorem back_mid (t : I) (h : s.theta t = 0) : s.back t < s.radius := by
  simp [back,radius,h]
  linarith [mul_pos s.pos (mul_pos (neg_pos.mpr s.left) s.right)]

theorem winds (w : ℂ) (hw : w ≠ 0) :
    Contour (fun t => w * ray (s.theta t) 1 - w * (s.radius : ℂ))
      (fun t => w * ray (s.theta t) (s.back t) - w * (s.radius : ℂ))
      (2 * π * Complex.I) :=
  ray_positive _ _ _ hw _ s.angles (s.theta0.symm ▸ s.left) (s.theta1.symm ▸ s.right)
    (fun t => (sub_pos.mpr s.small).trans (s.back_bounds t).1)
    s.back0 s.back1 s.radius_bounds.2 s.back_mid

end Sector
end UniqueShortestPaths.Surface.Contour
end

/-! The polar cap furnished with explicit disk maps, an observer
center and the radial arc from that observer to the seam. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Contour
open Set Topology
open scoped unitInterval Classical Real

theorem norm_ray (u : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖ray u r‖ = r := by
  simp [ray,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem ray_axis {u r : ℝ} (hu : u ∈ Ioo (-π) π) (hr : 0 < r) (w : ℂ) (hw : w ≠ 0)
    {x : ℝ} (h : w * ray u r = w * (x : ℂ)) : u = 0 ∧ r = x := by
  have he := mul_left_cancel₀ hw h
  have hz : u = 0 := by
    by_contra hn
    exact ray_ne hu hn hr (by rw [he];simp)
  exact ⟨hz,Complex.ofReal_injective (by simpa [hz] using he)⟩

namespace Sector
variable (s : Sector) (w : Circle)

theorem center_pos : 0 < s.radius := (sub_pos.mpr s.small).trans s.radius_bounds.1

theorem lower (t : I) : 0 < s.back t := (sub_pos.mpr s.small).trans (s.back_bounds t).1

def frontCurve : C(I,Disk) where
  toFun t := ⟨w.val * ray (s.theta t) 1,by
    simp [Metric.mem_closedBall,norm_ray _ (show (0:ℝ) ≤ 1 by norm_num)]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

def backCurve : C(I,Disk) where
  toFun t := ⟨w.val * ray (s.theta t) (s.back t),by
    simpa [Metric.mem_closedBall,norm_ray _ (s.lower t).le] using (s.back_bounds t).2⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

theorem same0 : s.frontCurve w 0 = s.backCurve w 0 := by
  ext1
  simp [frontCurve,backCurve]

theorem same1 : s.frontCurve w 1 = s.backCurve w 1 := by
  ext1
  simp [frontCurve,backCurve]

def center : Disk :=
  ⟨w.val * (s.radius : ℂ),by
    simpa [Metric.mem_closedBall,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.center_pos]
      using s.radius_bounds.2.le⟩

theorem interior : ‖(s.center w).val‖ < 1 := by
  simpa [center,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.center_pos]
    using s.radius_bounds.2

theorem front_avoids (t : I) : s.frontCurve w t ≠ s.center w := by
  intro h
  exact s.radius_bounds.2.ne' (ray_axis (s.angles t) zero_lt_one w.val (by simp)
    (x := s.radius) (congrArg Subtype.val h)).2

theorem back_avoids (t : I) {r : ℝ} (hr : s.radius ≤ r) :
    (s.backCurve w t).val ≠ w.val * (r : ℂ) := by
  intro h
  obtain ⟨hu,he⟩ := ray_axis (s.angles t) (s.lower t) w.val (by simp) h
  exact (s.back_mid t hu).not_ge (he.symm ▸ hr)

theorem winds_disk :
    Contour (fun t => (s.frontCurve w t).val - (s.center w).val)
      (fun t => (s.backCurve w t).val - (s.center w).val) (2 * π * Complex.I) :=
  s.winds w.val (by simp)

def pole (w : Circle) : Disk :=
  ⟨w.val,by simp [Metric.mem_closedBall]⟩

def observer : C(I,Disk) :=
  (shrink (s.center w)).comp ⟨fun t => (t,pole w),continuous_id.prodMk continuous_const⟩

@[simp] theorem observer_zero : s.observer w 0 = s.center w := by simp [observer]
@[simp] theorem observer_one : s.observer w 1 = pole w := by simp [observer]

theorem observer_in {u : I} (hu : u < 1) : ‖(s.observer w u).val‖ < 1 :=
  shrink_in (s.interior w) _ hu

theorem misses (u t : I) : s.backCurve w t ≠ s.observer w u := by
  intro h
  have hz := congrArg Subtype.val h
  have he : (s.observer w u).val = w.val * (((1-u.val)*s.radius + u.val : ℝ) : ℂ) := by
    change (1-u.val) • (w.val * (s.radius : ℂ)) + u.val • w.val = _
    simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  rw [he] at hz
  exact s.back_avoids w t (r := (1-u.val)*s.radius + u.val)
    (by nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr s.radius_bounds.2.le)]) hz

end Sector
end UniqueShortestPaths.Surface.Contour
end

/-! The image of a sufficiently small cap stays in any prescribed
chart containing its rim midpoint, including all contractions to
the observer center used in the winding computation. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Contour.Sector
open Set Topology Metric
open scoped unitInterval Classical
variable {X : Type*} [TopologicalSpace X]

def Fits (s : Sector) (w : Circle) (F : C(Disk,X)) (U : Set X) : Prop :=
  F (s.center w) ∈ U ∧ (∀ t, F (s.observer w t) ∈ U) ∧
    (∀ a t, F (shrink (s.center w) (a,s.frontCurve w t)) ∈ U) ∧
    ∀ a t, F (shrink (s.center w) (a,s.backCurve w t)) ∈ U

theorem open_ball_convex (c : ℂ) (s : ℝ) : Convex ℝ (ball c s) := by
  intro x hx y hy b d hb hd he
  rw [mem_ball,dist_eq_norm] at hx hy ⊢
  have eid : b • x + d • y - c = b • (x-c) + d • (y-c) := by
    calc
      _ = b • x + d • y - (b+d) • c := by rw [he,one_smul]
      _ = _ := by rw [add_smul,smul_sub,smul_sub]; abel
  rw [eid]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hb,Real.norm_of_nonneg hd]
  have he' : b*s + d*s = s := by rw [← add_mul,he,one_mul]
  rcases hb.eq_or_lt with hb'|hb'
  · rw [← hb',zero_add] at he; rw [← hb',he,zero_mul,zero_add,one_mul]; exact hy
  linarith [mul_lt_mul_of_pos_left hx hb',mul_le_mul_of_nonneg_left hy.le hd]

theorem fits_near (w : Circle) (F : C(Disk,X)) {U : Set X} (ho : IsOpen U) (hw : F (pole w) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Sector, -δ < s.a → s.b < δ → s.c < δ → Fits s w F U := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (ho.preimage F.continuous) (pole w) hw
  let B := Metric.ball w.val r
  have incl (d : Disk) (h : d.val ∈ B) : F d ∈ U := sub (show d ∈ Metric.ball (pole w) r from h)
  have seg (x y : Disk) (hx : x.val ∈ B) (hy : y.val ∈ B) (t : I) :
      F (shrink x (t,y)) ∈ U :=
    incl _ (open_ball_convex w.val r hx hy (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel _ _))
  let G (p : ℝ × ℝ) := w.val * ray p.1 p.2
  have hc : Continuous G := by unfold G; fun_prop
  have hm : G (0,1) ∈ B := by simpa [G] using
    (show w.val ∈ B from Metric.mem_ball_self hr)
  obtain ⟨δ,hδ,near⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hc) (0,1) hm
  refine ⟨δ,hδ,?_⟩
  intro s ha hb he
  have close (a b : ℝ) (h : -δ < a) (h' : a < δ) (k : 1 - δ < b) (k' : b ≤ 1) :
      w.val * ray a b ∈ B := by
    apply near (show (a,b) ∈ Metric.ball (0,1) δ from ?_)
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by dsimp;linarith,by dsimp;linarith⟩,
      abs_lt.mpr ⟨by dsimp;linarith,by dsimp;linarith⟩⟩
  have hcen : (s.center w).val ∈ B := by
    simpa [center] using close 0 s.radius (neg_neg_of_pos hδ) hδ
      ((sub_lt_sub_left he 1).trans s.radius_bounds.1) s.radius_bounds.2.le
  refine ⟨incl _ hcen,fun t => seg _ (pole w) hcen (Metric.mem_ball_self hr) t,?_,?_⟩
  · intro a t
    obtain ⟨h,k⟩ := s.bounds t
    exact seg _ (s.frontCurve w t) hcen (close _ _ (ha.trans_le h) (k.trans_lt hb)
      (by linarith) le_rfl) a
  intro a t
  obtain ⟨h,k⟩ := s.bounds t
  exact seg _ (s.backCurve w t) hcen (close _ _ (ha.trans_le h) (k.trans_lt hb)
    ((sub_lt_sub_left he 1).trans (s.back_bounds t).1) (s.back_bounds t).2) a

end UniqueShortestPaths.Surface.Contour.Sector
end
