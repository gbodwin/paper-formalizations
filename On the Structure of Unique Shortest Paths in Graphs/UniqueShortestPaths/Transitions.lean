import UniqueShortestPaths.Deform
import UniqueShortestPaths.Realization

/-! On a fixed sector, the transverse component of displacement has the
sign of the angular increment. The strict inequality handles a link
of length two by excluding its opposite endpoint. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}

namespace Polar
open scoped ComplexConjugate Real
variable {n : ℕ} [NeZero n] (k : Fin n) (r t u v : I)

theorem angle_formula :
    conj (loc k r u).val * ((loc k t v).val - (loc k r u).val) =
    (r.val : ℂ) * (t.val * (Circle.exp (2*π / n * (v.val-u.val)) : ℂ) - r.val) := by
  have e : conj (phase k u).val * (phase k v).val =
      (Circle.exp (2*π / n * (v.val-u.val)) : ℂ) := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,mul_comm,← div_eq_mul_inv]
    have eq (w : I) : phase k w = Circle.exp (2*π / n * ((k.val : ℝ) + w.val)) := by
      unfold phase
      rw [AddCircle.homeomorphCircle_apply,← AddCircle.coe_add,AddCircle.toCircle_apply_mk]
    rw [eq,eq,← Circle.exp_sub]
    rw [show 2 * π / n * ((k.val : ℝ) + v.val) - 2 * π / n * ((k.val : ℝ) + u.val) =
      2 * π / n * (v.val-u.val) by ring]
  have e' : conj (phase k u).val * (phase k u).val = 1 := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  simp only [loc,map_mul,Complex.conj_ofReal]
  linear_combination (r.val : ℂ)*t.val * e - (r.val : ℂ)^2 * e'

theorem cross_formula :
    (radial (loc k r u).val (loc k t v).val).im =
      r.val * t.val * Real.sin (2*π / n * (v.val-u.val)) := by
  change Complex.im (conj (loc k r u).val * ((loc k t v).val - (loc k r u).val)) = _
  rw [angle_formula]
  have h (θ : ℝ) : (Circle.exp θ).val.im = Real.sin θ := by
    rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
    simp only [Complex.add_im,Complex.mul_im,Complex.I_im,Complex.I_re,
      Complex.ofReal_im,Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,
    zero_mul,add_zero,sub_zero,h,mul_assoc]

theorem cross_pos (hn : 2 ≤ n) (hr : 0 < r.val) (ht : 0 < t.val)
    (hu : u.val < v.val) (hb : v.val-u.val < 1) :
    0 < (radial (loc k r u).val (loc k t v).val).im := by
  rw [cross_formula]
  have h : 0 < 2*π / n := div_pos (by positivity) (npos n)
  refine mul_pos (mul_pos hr ht) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos h (sub_pos.mpr hu)) ?_)
  have he : 2*π / n ≤ π := by
    rw [div_le_iff₀ (npos n),mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) Real.pi_pos.le
  exact (mul_lt_of_lt_one_right h hb).trans_le he

theorem cross_neg (hn : 2 ≤ n) (hr : 0 < r.val) (ht : 0 < t.val)
    (hu : v.val < u.val) (hb : u.val-v.val < 1) :
    (radial (loc k r u).val (loc k t v).val).im < 0 := by
  have h := cross_pos k t r v u hn ht hr hu hb
  rw [cross_formula] at h ⊢
  rw [← neg_sub u.val v.val,mul_neg,Real.sin_neg,mul_neg,mul_comm r.val]
  exact neg_neg_of_pos h

theorem safe (hn : 2 ≤ n) (hr : 0 < r.val) (ht : 0 < t.val)
    (hb : v.val-u.val < 1) (hc : u.val-v.val < 1) :
    RaySafe (loc k r u).val (loc k t v).val := by
  intro h
  rcases lt_trichotomy u.val v.val with he|he|he
  · exact ((cross_pos k r t u v hn hr ht he hb).ne' h).elim
  · obtain rfl : u = v := Subtype.ext he
    rw [angle_formula,radius,radius]
    simp
  exact ((cross_neg k r t u v hn hr ht he hc).ne h).elim
end Polar
end UniqueShortestPaths.Surface
end


/-! Two cyclically ordered charts with distinct pivots lie on opposite
sides in the radial displacement test. This includes points on their seam. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}

def Separated (z w z' w' : ℂ) :=
  RaySafe z w ∧ RaySafe z' w' ∧
    ∀ c : ℝ, 0 < c → radial z w ≠ (c : ℂ) * radial z' w'

theorem Separated.symm {z w z' w' : ℂ} (h : Separated z w z' w') :
    Separated z' w' z w := by
  refine ⟨h.2.1,h.1,?_⟩
  intro c hc he
  apply h.2.2 _ (inv_pos.mpr hc)
  rw [he,Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

namespace Polar
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (k : Fin n) (l : Fin m) (r t u v a b x y : I)

theorem inc_angle {r t u v : I} (hr : r.val < t.val)
    (h : t.val * (1-v.val) < r.val * (1-u.val)) : u.val < v.val := by
  by_contra! hn
  exact h.not_ge (mul_le_mul hr.le (sub_le_sub_left hn _)
    (sub_nonneg.mpr u.property.2) t.property.1)

theorem dec_angle {r t u v : I} (hr : r.val < t.val)
    (h : t.val * v.val < r.val * u.val) : v.val < u.val := by
  by_contra! hn
  exact h.not_ge (mul_le_mul hr.le hn u.property.1 t.property.1)

theorem separated (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hr : 0 < r.val) (ht : 0 < t.val) (ha : 0 < a.val) (hb : 0 < b.val)
    (hu : u.val < 1) (hv : v.val < 1) (hx : 0 < x.val) (hy : 0 < y.val)
    (h1 : r.val * (1-u.val) = 1-a.val) (h2 : t.val * (1-v.val) = 1-b.val)
    (h3 : a.val * x.val = 1-r.val) (h4 : b.val * y.val = 1-t.val)
    (hne : (loc k r u).val ≠ (loc k t v).val) :
    Separated (loc k r u).val (loc k t v).val (loc l a x).val (loc l b y).val := by
  have huv : u.val - v.val < 1 := by linarith [v.property.1]
  have hvu : v.val - u.val < 1 := by linarith [u.property.1]
  have hxy : x.val - y.val < 1 := by linarith [x.property.2]
  have hyx : y.val - x.val < 1 := by linarith [y.property.2]
  refine ⟨safe k _ _ _ _ hn hr ht hvu huv,safe l _ _ _ _ hm ha hb hyx hxy,?_⟩
  intro c hc he
  have er := congrArg Complex.re he
  have ei := congrArg Complex.im he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    radial,radius] at er
  rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] at ei
  rcases lt_trichotomy r.val t.val with h|h|h
  · have hh : a.val < b.val :=
      sub_pos.mp (pos_of_mul_pos_right (er ▸ sub_pos.mpr h) hc.le)
    have h₁ := cross_pos k r t u v hn hr ht (inc_angle h (by linarith)) hvu
    have h₂ := cross_neg l a b x y hm ha hb (dec_angle hh (by linarith)) hxy
    linarith [mul_neg_of_pos_of_neg hc h₂]
  · have hh : a.val = b.val := by
      rw [h,sub_self] at er
      exact (sub_eq_zero.mp ((mul_eq_zero.mp er.symm).resolve_left hc.ne')).symm
    have e : 1-u.val = 1-v.val := mul_left_cancel₀ hr.ne' (by rw [h1,h, h2,hh])
    exact hne (by rw [show r = t from Subtype.ext h,show u = v from Subtype.ext (by linarith)])
  have hh : b.val < a.val := by
    by_contra! hn'
    linarith [mul_nonneg hc.le (sub_nonneg.mpr hn')]
  have h₁ := cross_neg k r t u v hn hr ht (inc_angle h (by linarith)) huv
  have h₂ := cross_pos l a b x y hm ha hb (dec_angle hh (by linarith)) hyx
  linarith [mul_pos hc h₂]

end Polar
end UniqueShortestPaths.Surface
end


/-! When the two radial displacements are never positively proportional,
rotate the second by π and interpolate through nonzero vectors. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}

variable {X : Type*} [TopologicalSpace X]

theorem compatible {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : ∀ x, f x ≠ z) (h2 : ∀ x, g x ≠ w)
    (h : ∀ x, Separated z (f x) w (g x)) :
    Deform (fun x => f x - z) (fun x => g x - w) := by
  have f0 := deform_radial hf hz h1 (fun x => (h x).1)
  have g0 := deform_radial hg hw h2 (fun x => (h x).2.1)
  have hn (x : X) := radial_ne hw (h2 x) (h x).2.1
  have gg := Deform.scale ((radial_cont w).comp hg) hn (-1) (by simp)
  refine f0.trans (Deform.trans ?_ (g0.trans gg).symm)
  refine Deform.straight ((radial_cont z).comp hf) (continuous_const.mul ((radial_cont w).comp hg))
    (fun x => radial_ne hz (h1 x) (h x).1) (fun x => mul_ne_zero (by simp) (hn x)) ?_
  intro x a ha
  simpa using (h x).2.2 a ha

/-- Standard local orientation test on a punctured neighborhood. In the
first chart's coordinates the two maps are the displacement from its
center and the displacement after applying the change of chart. -/
def Agrees (e f : OpenPartialHomeomorph X ℂ) :=
  ∀ p ∈ e.source ∩ f.source,
  ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ e.source ∩ f.source ∧
    Deform (fun q : ↥(U \ {p}) => e q.val - e p)
      (fun q : ↥(U \ {p}) => f q.val - f p)

def OrientedAtlas (A : Set (OpenPartialHomeomorph X ℂ)) :=
  (∀ p : X, ∃ e ∈ A, p ∈ e.source) ∧ ∀ e ∈ A, ∀ f ∈ A, Agrees e f

theorem agrees_self (e : OpenPartialHomeomorph X ℂ) : Agrees e e := by
  intro p hp
  refine ⟨e.source,e.open_source,hp.1,fun _ h => ⟨h,h⟩,Deform.refl ?_ ?_⟩
  · exact (e.continuousOn.comp_continuous continuous_subtype_val
      (fun q => q.property.1)).sub continuous_const
  intro q
  exact sub_ne_zero.mpr (fun he => q.property.2 (e.injOn q.property.1 hp.1 he))

end UniqueShortestPaths.Surface
end


/-! Cyclic frames give all three pivot types the same handedness.
Choose one chart per vertex star. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}
namespace Scheme
open Polar Equiv.Perm
variable (s : Scheme F) (a : Frame)

def cyclic (i : Axis) : Frame := Equiv.addRight i

@[simp] theorem cyclic_zero (i : Axis) : cyclic i 0 = i := zero_add _

theorem positive_order (i j : Axis) (h : i ≠ j) (y : F) :
    (s.order (cyclic i) y 2 = j ∧ s.order (cyclic j) y 1 = i) ∨
    (s.order (cyclic j) y 2 = i ∧ s.order (cyclic i) y 1 = j) := by
  unfold order
  cases s.sign y <;> fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

variable [Finite F]
theorem degree_ge (x : F) : 2 ≤ s.degree a x := by
  have hp : s.degree a x ≠ 0 := NeZero.ne _
  have he : s.degree a x ≠ 1 := by
    intro h
    have e : (s.spin a)^[s.degree a x] x = x := iterate_minimalPeriod
    rw [h,iterate_one] at e
    have he : s.sign x = !(s.sign x) := by
      exact (congrArg s.sign e.symm).trans (s.flip _ _)
    cases s.sign x <;> simp_all
  omega

theorem chart_value (x : F) (z : OpenDisk) :
    s.chart a x ((s.fan a x).interior z) = z.val := by
  let : Nonempty OpenDisk := ⟨z⟩
  exact congrArg Subtype.val ((s.chartEmbedding a x).toOpenPartialHomeomorph_left_inv _ (x := z))

theorem value_at (x y : F) (k : Fin (s.degree a x))
    (hk : s.chamber a x k = y) (r u : I) (hr : r.val < 1) :
    s.chart a x (s.put y (Frame.tri (s.order a y) r u)) = (loc k r u).val := by
  subst y
  have hi : (loc k r u).val ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball,dist_zero_right,radius]; exact hr
  have e := s.chart_value a x ⟨_,hi⟩
  change s.chart a x ((s.fan a x).fill (loc k r u)) = _ at e
  rw [Fan.fill_sector] at e
  exact e

theorem same_piece (x y : F) (t v : Tri) (ht : s.put y t ∈ (s.chart a x).source)
    (hv : s.put y v ∈ (s.chart a x).source) :
    ∃ (k : Fin (s.degree a x)) (r p u w : I),
      t = Frame.tri (s.order a y) r u ∧ v = Frame.tri (s.order a y) p w ∧
      s.chart a x (s.put y t) = (loc k r u).val ∧
      s.chart a x (s.put y v) = (loc k p w).val := by
  rw [chart_source,star] at ht hv
  obtain ⟨k,hk⟩ := s.enumerate a x ht.2
  obtain ⟨r,u,rfl⟩ := Frame.surj (s.order a y) t
  obtain ⟨p,w,rfl⟩ := Frame.surj (s.order a y) v
  rw [← s.pivot a y,Frame.at0] at ht hv
  exact ⟨k,r,p,u,w,rfl,rfl,s.value_at _ _ _ k hk _ _ (sub_pos.mp ht.1),
    s.value_at _ _ _ k hk _ _ (sub_pos.mp hv.1)⟩

def rep (i : Axis) (x : F) : F :=
  Classical.choose (show ∃ y, s.Reach (around i) x y from ⟨x,.refl _⟩)

omit [Finite F] in
theorem rep_link (i : Axis) (x : F) : s.Reach (around i) x (s.rep i x) :=
  Classical.choose_spec (show ∃ y, s.Reach (around i) x y from ⟨x,.refl _⟩)

omit [Finite F] in
theorem rep_eq (i : Axis) {x y : F} (h : s.Reach (around i) x y) :
    s.rep i x = s.rep i y := by
  have he : s.Reach (around i) x = s.Reach (around i) y := by
    funext z
    exact propext ⟨fun e => .trans _ _ _ (.symm _ _ h) e,fun e => .trans _ _ _ h e⟩
  unfold rep
  congr 1

def orientedChart (i : Axis) (x : F) := s.chart (cyclic i) (s.rep i x)

theorem oriented_source (i : Axis) (x y : F) (t : Tri) :
    s.put y t ∈ (s.orientedChart i x).source ↔
      0 < t.val i ∧ s.Reach (around i) x y := by
  rw [orientedChart,chart_source,star,cyclic_zero]
  have he := s.rep_link i x
  exact and_congr_right fun _ =>
    ⟨fun e => .trans _ _ _ he e,fun e => .trans _ _ _ (.symm _ _ he) e⟩

def near (p : s.Space) : Set s.Space :=
  (⋃ y : F, if p ∈ range (s.put y) then (∅ : Set s.Space) else range (s.put y))ᶜ

theorem near_open (p : s.Space) : IsOpen (s.near p) := by
  unfold near
  apply isOpen_compl_iff.mpr
  apply isClosed_iUnion_of_finite
  intro y
  split
  · exact isClosed_empty
  exact (isCompact_range (s.put_cont y)).isClosed

omit [Finite F] in
theorem near_self (p : s.Space) : p ∈ s.near p := by
  intro h
  obtain ⟨y,hy⟩ := mem_iUnion.mp h
  split at hy
  · exact hy
  contradiction

omit [Finite F] in
theorem shared_triangle {p q : s.Space} (h : q ∈ s.near p) :
    ∃ y t v, p = s.put y t ∧ q = s.put y v := by
  obtain ⟨y,v,rfl⟩ := s.cover q
  have he : p ∈ range (s.put y) := by
    by_contra hn
    exact h (mem_iUnion.mpr ⟨y,by rw [ite_eq_right hn]; exact ⟨v,rfl⟩⟩)
  obtain ⟨t,rfl⟩ := he
  exact ⟨y,t,v,rfl,rfl⟩

end Scheme
end UniqueShortestPaths.Surface
end


/-! Local topological orientation of the cyclic star atlas. The two
charts may meet across a seam. Every sufficiently near point lies in
a chamber also containing the test point. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}
namespace Scheme
open Polar Equiv.Perm
variable (s : Scheme F) (a : Frame)

variable [Finite F]

theorem separate_ordered (i j : Axis) (x z y : F) (t w : Tri)
    (hij : s.order (cyclic i) y 2 = j) (hji : s.order (cyclic j) y 1 = i)
    (hp : s.put y t ∈ (s.chart (cyclic i) x).source ∩ (s.chart (cyclic j) z).source)
    (hq : s.put y w ∈ (s.chart (cyclic i) x).source ∩ (s.chart (cyclic j) z).source)
    (hne : s.put y t ≠ s.put y w) :
    s.chart (cyclic i) x (s.put y t) ≠ 0 ∧ s.chart (cyclic j) z (s.put y t) ≠ 0 ∧
    Separated (s.chart (cyclic i) x (s.put y t)) (s.chart (cyclic i) x (s.put y w))
      (s.chart (cyclic j) z (s.put y t)) (s.chart (cyclic j) z (s.put y w)) := by
  obtain ⟨k,r,p,u,v,h1,h2,h3,h4⟩ := s.same_piece (cyclic i) x y t w hp.1 hq.1
  obtain ⟨l,a,b,c,d,g1,g2,g3,g4⟩ := s.same_piece (cyclic j) z y t w hp.2 hq.2
  have hi : s.chart (cyclic i) x (s.put y t) ≠ s.chart (cyclic i) x (s.put y w) :=
    fun he => hne ((s.chart (cyclic i) x).injOn hp.1 hq.1 he)
  rw [h3,h4] at hi
  rw [h3,h4,g3,g4]
  have e1 : t.val j = r.val * (1-u.val) := by rw [h1,← hij,Frame.at2]
  have e2 : w.val j = p.val * (1-v.val) := by rw [h2,← hij,Frame.at2]
  have e3 : t.val i = a.val * c.val := by rw [g1,← hji,Frame.at1]
  have e4 : w.val i = b.val * d.val := by rw [g2,← hji,Frame.at1]
  have f1 : t.val i = 1-r.val := by
    rw [h1]
    simpa only [pivot,cyclic_zero] using Frame.at0 (s.order (cyclic i) y) r u
  have f2 : w.val i = 1-p.val := by
    rw [h2]
    simpa only [pivot,cyclic_zero] using Frame.at0 (s.order (cyclic i) y) p v
  have f3 : t.val j = 1-a.val := by
    rw [g1]
    simpa only [pivot,cyclic_zero] using Frame.at0 (s.order (cyclic j) y) a c
  have f4 : w.val j = 1-b.val := by
    rw [g2]
    simpa only [pivot,cyclic_zero] using Frame.at0 (s.order (cyclic j) y) b d
  simp only [mem_inter_iff,chart_source,star,cyclic_zero] at hp hq
  have pr := hp.2.1
  rw [e1] at pr
  have pp := hq.2.1
  rw [e2] at pp
  have pa := hp.1.1
  rw [e3] at pa
  have pb := hq.1.1
  rw [e4] at pb
  have hr := pos_of_mul_pos_left pr (sub_nonneg.mpr u.property.2)
  have ha := pos_of_mul_pos_left pa c.property.1
  refine ⟨norm_pos_iff.mp (by rw [radius];exact hr),norm_pos_iff.mp (by rw [radius];exact ha),?_⟩
  exact separated k l r p u v a b c d (s.degree_ge _ _) (s.degree_ge _ _)
    hr (pos_of_mul_pos_left pp (sub_nonneg.mpr v.property.2)) ha
    (pos_of_mul_pos_left pb d.property.1)
    (sub_pos.mp (pos_of_mul_pos_right pr r.property.1))
    (sub_pos.mp (pos_of_mul_pos_right pp p.property.1))
    (pos_of_mul_pos_right pa a.property.1) (pos_of_mul_pos_right pb b.property.1)
    (e1.symm.trans f3) (e2.symm.trans f4) (e3.symm.trans f1) (e4.symm.trans f2) hi

theorem nearby (i j : Axis) (h : i ≠ j) (x z : F) {p q : s.Space}
    (hp : p ∈ (s.chart (cyclic i) x).source ∩ (s.chart (cyclic j) z).source)
    (hq : q ∈ (s.chart (cyclic i) x).source ∩ (s.chart (cyclic j) z).source)
    (hu : q ∈ s.near p) (hne : p ≠ q) :
    s.chart (cyclic i) x p ≠ 0 ∧ s.chart (cyclic j) z p ≠ 0 ∧
    Separated (s.chart (cyclic i) x p) (s.chart (cyclic i) x q)
      (s.chart (cyclic j) z p) (s.chart (cyclic j) z q) := by
  obtain ⟨y,t,w,rfl,rfl⟩ := s.shared_triangle hu
  rcases s.positive_order i j h y with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact s.separate_ordered i j x z y t w h1 h2 hp hq hne
  obtain ⟨h3,h4,h5⟩ := s.separate_ordered j i z x y t w h1 h2
    ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩ hne
  exact ⟨h4,h3,h5.symm⟩

theorem different_charts (i j : Axis) (x z : F) (hij : i ≠ j) :
    Agrees (s.chart (cyclic i) x) (s.chart (cyclic j) z) := by
  intro p hp
  let e := s.chart (cyclic i) x
  let f := s.chart (cyclic j) z
  let U := (e.source ∩ f.source) ∩ s.near p
  refine ⟨U,(e.open_source.inter f.open_source).inter (s.near_open p),
    ⟨hp,s.near_self p⟩,inter_subset_left,?_⟩
  let B := ↥(U \ {p})
  have h1 : Continuous (fun q : B => e q.val) :=
    e.continuousOn.comp_continuous continuous_subtype_val (fun q => q.property.1.1.1)
  have h2 : Continuous (fun q : B => f q.val) :=
    f.continuousOn.comp_continuous continuous_subtype_val (fun q => q.property.1.1.2)
  have hh (q : B) := s.nearby i j hij x z hp q.property.1.1 q.property.1.2
    (fun he => q.property.2 he.symm)
  rcases isEmpty_or_nonempty B with hn|hn
  · exact Deform.straight (h1.sub continuous_const) (h2.sub continuous_const)
      (fun q => isEmptyElim q) (fun q => isEmptyElim q) (fun q => isEmptyElim q)
  let q : B := Classical.choice hn
  exact compatible h1 h2 (hh q).1 (hh q).2.1
    (fun v he => v.property.2 (e.injOn v.property.1.1.1 hp.1 he))
    (fun v he => v.property.2 (f.injOn v.property.1.1.2 hp.2 he))
    (fun v => (hh v).2.2)

theorem transition (i j : Axis) (x z : F) :
    Agrees (s.orientedChart i x) (s.orientedChart j z) := by
  by_cases hij : i = j
  · subst j
    intro p hp
    obtain ⟨y,t,rfl⟩ := s.cover p
    have h1 := ((s.oriented_source i x y t).mp hp.1).2
    have h2 := ((s.oriented_source i z y t).mp hp.2).2
    have he : s.orientedChart i x = s.orientedChart i z := by
      unfold orientedChart
      rw [s.rep_eq i h1,s.rep_eq i h2]
    rw [he] at hp ⊢
    exact agrees_self _ _ hp
  exact s.different_charts i j _ _ hij

def cyclicAtlas := range (fun v : Axis × F => s.orientedChart v.1 v.2)

theorem orientable : OrientedAtlas s.cyclicAtlas := by
  constructor
  · intro p
    obtain ⟨y,t,rfl⟩ := s.cover p
    obtain ⟨i,hi⟩ : ∃ i, 0 < t.val i := by
      by_contra! h
      have hn := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      rw [total] at hn
      exact one_pos.not_ge hn
    exact ⟨s.orientedChart i y,⟨(i,y),rfl⟩,
      (s.oriented_source _ _ _ _).mpr ⟨hi,.refl _⟩⟩
  rintro e ⟨⟨i,x⟩,rfl⟩ f ⟨⟨j,z⟩,rfl⟩
  exact s.transition i j x z

end Scheme
end UniqueShortestPaths.Surface
end


/-! Include the specified face disks themselves in the oriented atlas,
so the counterclockwise boundary formulas use the orientation just proved. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

variable (b : Pairing P Q) [Finite J]
open Surface.Scheme

def center (i : Axis) (x : Flag P Q) : Flag P Q :=
  if i = 0 then homeFlag (owner x.1) else b.scheme.rep i x

def localChart (i : Axis) (x : Flag P Q) := b.scheme.chart (cyclic i) (b.center i x)

def atlas := range (fun p : Axis × Flag P Q => b.localChart p.1 p.2)

theorem local_zero (x : Flag P Q) :
    b.localChart 0 x = b.scheme.chart 1 (homeFlag (owner x.1)) := by
  have he : cyclic 0 = 1 := by
    apply Equiv.ext
    intro i
    exact add_zero i
  simp [localChart,center,he]

theorem local_chart_source (i : Axis) (x : Flag P Q) (t : Tri) (h : 0 < t.val i) :
    b.scheme.put x t ∈ (b.localChart i x).source := by
  by_cases hi : i = 0
  · subst i
    rw [local_zero,chart_source]
    exact (b.face_iff _ _ _).mpr ⟨h,rfl⟩
  have he : b.localChart i x = b.scheme.orientedChart i x := by
    simp [localChart,orientedChart,center,hi]
  rw [he,oriented_source]
  exact ⟨h,.refl _⟩

theorem atlas_oriented : OrientedAtlas b.atlas := by
  constructor
  · intro z
    obtain ⟨x,t,rfl⟩ := b.scheme.cover z
    obtain ⟨i,hi⟩ : ∃ i, 0 < t.val i := by
      by_contra! h
      have hn := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      rw [Surface.total] at hn
      exact one_pos.not_ge hn
    exact ⟨b.localChart i x,⟨(i,x),rfl⟩,b.local_chart_source _ _ _ hi⟩
  rintro e ⟨⟨i,x⟩,rfl⟩ f ⟨⟨j,y⟩,rfl⟩
  change Agrees (b.localChart i x) (b.localChart j y)
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      rw [local_zero,local_zero]
      intro p hp
      obtain ⟨z,t,rfl⟩ := b.scheme.cover p
      rw [mem_inter_iff,chart_source,chart_source] at hp
      have h1 := ((b.face_iff (owner x.1) z t).mp hp.1).2
      have h2 := ((b.face_iff (owner y.1) z t).mp hp.2).2
      rw [← h1,← h2] at hp ⊢
      exact agrees_self _ _ (by rw [mem_inter_iff,chart_source];exact hp)
    have he (w : Flag P Q) : b.localChart i w = b.scheme.orientedChart i w := by
      simp [localChart,orientedChart,center,hi]
    rw [he,he]
    exact b.scheme.transition _ _ _ _
  exact b.scheme.different_charts i j _ _ h

theorem face_chart (i : J ⊕ J) :
    ∃ e ∈ b.atlas, e.source = range (b.face i).interior ∧
      ∀ z : OpenDisk, e ((b.face i).interior z) = z.val := by
  refine ⟨b.scheme.chart 1 (homeFlag i),?_,b.scheme.chart_source _ _,b.scheme.chart_value _ _⟩
  refine ⟨(0,homeFlag i),?_⟩
  change b.localChart 0 (homeFlag i) = _
  rw [local_zero,home_owner]

end UniqueShortestPaths.Pairing

namespace UniqueShortestPaths.Gluing
open Surface Set
variable {V : Type*} (g : Gluing V)

theorem oriented_realization :
    g.Realized ∧ OrientedAtlas g.pairing.atlas ∧
    ∀ i, ∃ e ∈ g.pairing.atlas, e.source = range (g.pairing.face i).interior ∧
      ∀ z : OpenDisk, e ((g.pairing.face i).interior z) = z.val :=
  ⟨g.realization,g.pairing.atlas_oriented,g.pairing.face_chart⟩

end UniqueShortestPaths.Gluing
end
