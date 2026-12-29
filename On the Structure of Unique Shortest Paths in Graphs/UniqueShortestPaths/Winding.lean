import UniqueShortestPaths.SurfacePairs

/-! A compact-parameter logarithm lemma for the local orientation test.
The continuation along the interval uses a tube and the usual branch
of the logarithm near 1. No covering-space or degree theorem assumed. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
open scoped Classical unitInterval Real
variable {Y : Type*} [TopologicalSpace Y]

def LogChange (R : Y → Y → Prop) (f g : Y → ℂ) :=
  ∃ L : C(Y,ℂ), (∀ y, g y = Complex.exp (L y) * f y) ∧
    ∀ x y, R x y → L x = L y

namespace LogChange
variable {R : Y → Y → Prop} {f g h : Y → ℂ}

theorem refl (R : Y → Y → Prop) (f : Y → ℂ) : LogChange R f f :=
  ⟨ContinuousMap.const Y 0,by simp,by simp⟩

theorem trans (a : LogChange R f g) (b : LogChange R g h) : LogChange R f h := by
  obtain ⟨L,u,v⟩ := a
  obtain ⟨M,w,z⟩ := b
  exact ⟨⟨fun y => M y + L y,M.continuous.add L.continuous⟩,fun y => by simp [w y,u y,Complex.exp_add,mul_assoc],
    fun x y k => by simp [v x y k,z x y k]⟩

theorem symm (a : LogChange R f g) : LogChange R g f := by
  obtain ⟨L,u,v⟩ := a
  exact ⟨⟨fun y => -L y,L.continuous.neg⟩,fun y => by simp [u y,Complex.exp_neg,Complex.exp_ne_zero],
    fun x y k => by simp [v x y k]⟩

theorem along [CompactSpace Y] (H : I × Y → ℂ) (hc : Continuous H)
    (hn : ∀ z, H z ≠ 0) (hr : ∀ t x y, R x y → H (t,x) = H (t,y)) :
    LogChange R (fun y => H (0,y)) (fun y => H (1,y)) := by
  let F (t : I) (x : Y) := H (t,x)
  let S := {t | LogChange R (F 0) (F t)}
  have local_iff (t : I) : ∃ U, IsOpen U ∧ t ∈ U ∧ ∀ u ∈ U, (u ∈ S ↔ t ∈ S) := by
    let q (z : I × Y) := H z / F t z.2
    have hq : Continuous q := hc.div
      (hc.comp (continuous_const.prodMk continuous_snd)) (fun z => hn _)
    have h1 : ({t} : Set I) ×ˢ (univ : Set Y) ⊆ q ⁻¹' Complex.slitPlane := by
      rintro ⟨u,x⟩ ⟨hu,_⟩
      obtain rfl : u = t := hu
      simp [q,F,div_self (hn _)]
    obtain ⟨U,V,hu,_,htu,hv,h⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (Complex.isOpen_slitPlane.preimage hq) h1
    refine ⟨U,hu,htu rfl,fun u huu => ?_⟩
    have hl : LogChange R (F t) (F u) := by
      let L (y : Y) := Complex.log (q (u,y))
      have hc' : Continuous L := (hq.comp (continuous_const.prodMk continuous_id)).clog
        (fun y => h (show (u,y) ∈ U ×ˢ V from ⟨huu,hv trivial⟩))
      refine ⟨⟨L,hc'⟩,fun y => ?_,fun x y hxy => ?_⟩
      · change H (u,y) = Complex.exp (Complex.log (H (u,y) / H (t,y))) * H (t,y)
        rw [Complex.exp_log (div_ne_zero (hn _) (hn _)),div_mul_cancel₀ _ (hn _)]
      simp [L,q,F,hr u x y hxy,hr t x y hxy]
    exact ⟨fun a => LogChange.trans a hl.symm,fun a => LogChange.trans a hl⟩
  have hS : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨U,hu,hut,h⟩ := local_iff t
      exact ⟨U,fun u k m => ht ((h u k).mp m),hu,hut⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro t ht
    obtain ⟨U,hu,hut,h⟩ := local_iff t
    exact ⟨U,fun u k => (h u k).mpr ht,hu,hut⟩
  have hh := hS.eq_univ ⟨0,refl _ _⟩
  change (1 : I) ∈ S
  rw [hh]
  trivial
end LogChange
end UniqueShortestPaths.Surface

end
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
open scoped unitInterval Real Classical

/-- The full complex logarithm increment, avoiding any choice of branch. -/
def Turn (f : I → ℂ) (w : ℂ) :=
  ∃ L : C(I,ℂ), (∀ t, f t = Complex.exp (L t)) ∧ L 1 - L 0 = w

namespace Turn
variable {f g : I → ℂ} {v w : ℂ}

theorem exists_of_nonzero (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ w, Turn f w := by
  let F (p : I × I) := f (p.1 * p.2)
  have hc : Continuous F := hf.comp (continuous_fst.mul continuous_snd)
  obtain ⟨A,ha,_⟩ := LogChange.along (R := fun _ _ => False) F hc (fun _ => hn _)
    (by intros; contradiction)
  let B : C(I,ℂ) := ⟨fun t => A t + Complex.log (f 0), A.continuous.add continuous_const⟩
  refine ⟨_,B,fun t => ?_,rfl⟩
  change f t = Complex.exp (A t + Complex.log (f 0))
  rw [Complex.exp_add,Complex.exp_log (hn _)]
  simpa [F] using ha t

theorem unique (a : Turn f v) (b : Turn f w) : v = w := by
  obtain ⟨L,hL,rfl⟩ := a
  obtain ⟨M,hM,rfl⟩ := b
  let u t := L t - M t
  have hc : Continuous u := L.continuous.sub M.continuous
  have he (t : I) : Complex.exp (u t) = 1 :=
    Complex.exp_eq_exp_iff_exp_sub_eq_one.mp ((hL t).symm.trans (hM t))
  let S := {t | u t = u 0}
  have hS : IsClopen S := by
    refine ⟨isClosed_eq hc continuous_const,isOpen_iff_forall_mem_open.mpr ?_⟩
    intro t ht
    let T := (fun t => (u t - u 0).im) ⁻¹' Ioo (-π) π
    refine ⟨T,?_,isOpen_Ioo.preimage (Complex.continuous_im.comp (hc.sub continuous_const)),?_⟩
    · intro y hy
      have hx := Complex.log_exp (x := u y - u 0) hy.1 hy.2.le
      rw [Complex.exp_sub,he,he,div_one,Complex.log_one] at hx
      exact sub_eq_zero.mp hx.symm
    simp [T,show u t = u 0 from ht,Real.pi_pos]
  have hm : u 1 = u 0 := show (1 : I) ∈ S by rw [hS.eq_univ ⟨0,rfl⟩]; trivial
  unfold u at hm
  linear_combination hm

theorem change (a : Turn f v) {R : I → I → Prop} (hr : R 1 0)
    (h : LogChange R f g) : Turn g v := by
  obtain ⟨L,hL,rfl⟩ := a
  obtain ⟨M,hM,hR⟩ := h
  exact ⟨⟨fun t => M t + L t,M.continuous.add L.continuous⟩,fun t => by simp [hM t,hL t,Complex.exp_add],by simp [hR _ _ hr]⟩

theorem deform {Y : Type*} [TopologicalSpace Y] {f g : Y → ℂ} (h : Deform f g)
    (γ : C(I,Y)) (he : γ 1 = γ 0) (a : Turn (f ∘ γ) w) : Turn (g ∘ γ) w := by
  obtain ⟨hf,hg,⟨H⟩⟩ := h
  let k (p : I × I) := H (p.1,γ p.2)
  have hc : Continuous k := H.continuous.comp
    (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
  have hl := LogChange.along (R := fun x y => γ x = γ y) k hc
    (fun p => H.prop p.1 (γ p.2)) (by intro t x y h; unfold k; simp [h])
  have h0 : (fun t => k (0,t)) = f ∘ γ := funext fun t => H.apply_zero (γ t)
  have h1 : (fun t => k (1,t)) = g ∘ γ := funext fun t => H.apply_one (γ t)
  rw [h0,h1] at hl
  exact a.change he hl

end Turn
end UniqueShortestPaths.Surface

end

/-! A positive local winding cannot be deformed to a reflection.
No differentiability or piecewise linearity is assumed. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
open scoped Real unitInterval ComplexConjugate
variable {Y : Type*} [TopologicalSpace Y]

def once : C(I,Circle) :=
  ⟨fun t => Circle.exp (2 * π * t.val),Circle.exp.continuous.comp (by fun_prop)⟩

theorem once_closed : once 1 = once 0 := by simp [once]

def phaseLog : C(I,ℂ) :=
  ⟨fun t => ((2 * π * t.val : ℝ) : ℂ) * Complex.I, by fun_prop⟩

theorem once_positive : Turn (fun t => (once t).val) (((2 * π : ℝ) : ℂ) * Complex.I) :=
  ⟨phaseLog,fun t => by simp [once,Circle.coe_exp,phaseLog],by simp [phaseLog]⟩

theorem once_negative : Turn (fun t => conj (once t).val)
    (-(((2 * π : ℝ) : ℂ) * Complex.I)) := by
  let g : C(I,ℂ) := ⟨fun t => conj (phaseLog t), by fun_prop⟩
  refine ⟨g,fun t => ?_,?_⟩
  · change conj (once t).val = Complex.exp (conj (phaseLog t))
    rw [Complex.exp_conj]
    simp [once,phaseLog,Circle.coe_exp]
  simp [g,phaseLog,show conj (2:ℂ) = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]]

theorem no_reflection {f g : Y → ℂ} (h : Deform f g) (γ : C(I,Y)) (he : γ 1 = γ 0)
    (hf : ∀ t, f (γ t) = (once t).val) (hg : ∀ t, g (γ t) = conj (once t).val) : False := by
  have a : Turn (f ∘ γ) (((2 * π : ℝ) : ℂ) * Complex.I) := by
    rw [show f ∘ γ = fun t => (once t).val from funext hf]
    exact once_positive
  have b := Turn.deform h γ he a
  rw [show g ∘ γ = fun t => conj (once t).val from funext hg] at b
  have hn := congrArg Complex.im (b.unique once_negative)
  simp at hn
  linarith [Real.pi_pos]

end UniqueShortestPaths.Surface

end

/-! Compare two paths with matching endpoints by subtracting their
logarithm increments. This avoids any choice of parametrization
for the concatenation and reversal. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
open scoped Classical unitInterval

def Contour (f g : I → ℂ) (w : ℂ) :=
  ∃ a b, Turn f a ∧ Turn g b ∧ w = a - b

namespace Contour
variable {f g f' g' : I → ℂ} {v w : ℂ}

theorem unique (a : Contour f g v) (b : Contour f g w) : v = w := by
  obtain ⟨_,_,ha,hb,rfl⟩ := a
  obtain ⟨_,_,hc,hd,rfl⟩ := b
  rw [ha.unique hc,hb.unique hd]

theorem change (a : Contour f g v)
    (L M : C(I,ℂ)) (h0 : L 0 = M 0) (h1 : L 1 = M 1)
    (hl : ∀ t, f' t = Complex.exp (L t) * f t)
    (hm : ∀ t, g' t = Complex.exp (M t) * g t) : Contour f' g' v := by
  obtain ⟨_,_,⟨A,ha,rfl⟩,⟨B,hb,rfl⟩,rfl⟩ := a
  refine ⟨_,_,⟨⟨fun t => L t + A t,L.continuous.add A.continuous⟩,fun t => by simp [hl t,ha t,Complex.exp_add],rfl⟩,
    ⟨⟨fun t => M t + B t,M.continuous.add B.continuous⟩,fun t => by simp [hm t,hb t,Complex.exp_add],rfl⟩,?_⟩
  simp only [ContinuousMap.coe_mk,h0,h1]
  abel

theorem deform {Y : Type*} [TopologicalSpace Y] {u v : Y → ℂ} (h : Deform u v)
    (p q : C(I,Y)) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (a : Contour (u ∘ p) (u ∘ q) w) : Contour (v ∘ p) (v ∘ q) w := by
  obtain ⟨hu,hv,⟨H⟩⟩ := h
  let k : Bool × I → Y := fun i => if i.1 then p i.2 else q i.2
  have hk : Continuous k := continuous_prod_of_discrete_left.mpr (by
    intro b; cases b <;> simp [k,p.continuous,q.continuous])
  let G := fun z : I × (Bool × I) => H (z.1,k z.2)
  have hc : Continuous G := H.continuous.comp
    (continuous_fst.prodMk (hk.comp continuous_snd))
  obtain ⟨L,hl,hr⟩ := LogChange.along (R := fun i j => k i = k j) G hc
    (fun z => H.prop z.1 (k z.2)) (by intro t i j he; simp [G,he])
  let K (b : Bool) : C(I,ℂ) :=
    ⟨fun t => L (b,t),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine a.change (K true) (K false) (hr (true,0) (false,0) h0)
    (hr (true,1) (false,1) h1) ?_ ?_
  · intro t
    simpa [G,K,k] using hl (true,t)
  intro t
  simpa [G,K,k] using hl (false,t)

end Contour
end UniqueShortestPaths.Surface

end

/-! Two collars in a chart. Their boundary traversals need only
factor through the same arc with the same end parameters. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology
open scoped Classical unitInterval

namespace Contour

def about (f : C(I,ℂ)) (x : ℂ) := fun t => f t - x

theorem move (p q z : C(I,ℂ)) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (hp : ∀ s t, p t ≠ z s) (hq : ∀ s t, q t ≠ z s) {v : ℂ}
    (h : Contour (about p (z 0)) (about q (z 0)) v) :
    Contour (about p (z 1)) (about q (z 1)) v := by
  let S := (range z)ᶜ
  let f (s : I) (w : S) := w.val - z s
  have hf (s : I) : Continuous (f s) := continuous_subtype_val.sub continuous_const
  have hd : Deform (f 0) (f 1) := by
    refine ⟨hf _,hf _,⟨{
      toFun := fun a => f a.1 a.2
      continuous_toFun := (continuous_subtype_val.comp continuous_snd).sub
        (z.continuous.comp continuous_fst)
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := ?_ }⟩⟩
    intro t x
    exact sub_ne_zero.mpr fun he => x.property ⟨t,he.symm⟩
  have hP (u : I) : p u ∈ S := by rintro ⟨s,he⟩;exact hp s u he.symm
  have hQ (u : I) : q u ∈ S := by rintro ⟨s,he⟩;exact hq s u he.symm
  let P : C(I,S) := ⟨fun u => ⟨p u,hP u⟩,p.continuous.subtype_mk hP⟩
  let Q : C(I,S) := ⟨fun u => ⟨q u,hQ u⟩,q.continuous.subtype_mk hQ⟩
  exact deform hd P Q (Subtype.ext h0) (Subtype.ext h1) h

theorem reparam (r : C(I,ℂ)) (x : ℂ) (hn : ∀ t, r t ≠ x)
    (a b : C(I,I)) (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    Contour (about (r.comp a) x) (about (r.comp b) x) 0 := by
  obtain ⟨_,⟨L,hl,_⟩⟩ := Turn.exists_of_nonzero (r.continuous.sub (continuous_const (y := x)))
    (fun t => sub_ne_zero.mpr (hn t))
  refine ⟨_,_,⟨L.comp a,fun t => hl (a t),rfl⟩,⟨L.comp b,fun t => hl (b t),rfl⟩,?_⟩
  simp [h0,h1]

theorem subtract {p q a b : I → ℂ} {v w : ℂ}
    (hp : Contour a p v) (hq : Contour b q w) (hr : Contour a b 0) :
    Contour p q (w - v) := by
  obtain ⟨_,_,ha,hp,rfl⟩ := hp
  obtain ⟨_,_,hb,hq,rfl⟩ := hq
  obtain ⟨_,_,ha',hb',he⟩ := hr
  rw [← ha.unique ha',← hb.unique hb'] at he
  refine ⟨_,_,hp,hq,?_⟩
  rw [sub_eq_zero.mp he.symm]
  abel

/-- Equal induced directions force equal winding changes as the
observer moves past the common boundary. For oppositely placed
positive disks these changes would be nonzero and opposite. -/
theorem jump (p q r z : C(I,ℂ)) (a b : C(I,I))
    (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (hp : ∀ s t, p t ≠ z s) (hq : ∀ s t, q t ≠ z s)
    (hr₀ : ∀ t, r t ≠ z 0) (hr₁ : ∀ t, r t ≠ z 1)
    (ha : a 0 = b 0) (hb : a 1 = b 1)
    {v w : ℂ}
    (hP : Contour (about (r.comp a) (z 0)) (about p (z 0)) v)
    (hQ : Contour (about (r.comp b) (z 0)) (about q (z 0)) 0)
    (hP' : Contour (about (r.comp a) (z 1)) (about p (z 1)) 0)
    (hQ' : Contour (about (r.comp b) (z 1)) (about q (z 1)) w) :
    -v = w := by
  have c := subtract hP hQ (reparam r _ hr₀ a b ha hb)
  have d := subtract hP' hQ' (reparam r _ hr₁ a b ha hb)
  simpa using (move p q z h0 h1 hp hq c).unique d

end Contour
end UniqueShortestPaths.Surface

end

/-! Winding of an arc and its return chord, in a frame centered
at an interior observer. The ray through the observer crosses
the arc from below to above and misses the chord. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Contour
open Set Topology
open scoped Real Classical unitInterval

theorem positive {f g : I → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hfront : ∀ t, f t ∈ Complex.slitPlane) (hback : ∀ t, -(g t) ∈ Complex.slitPlane)
    (hi : (f 0).im < 0) (hj : 0 < (f 1).im) :
    Contour f g (2 * π * Complex.I) := by
  let L : C(I,ℂ) := ⟨fun t => Complex.log (f t),hf.clog hfront⟩
  let M : C(I,ℂ) := ⟨fun t => Complex.log (-(g t)) + Complex.log (-1),
    (hg.neg.clog hback).add continuous_const⟩
  refine ⟨_,_,⟨L,fun t => (Complex.exp_log (Complex.slitPlane_ne_zero (hfront t))).symm,rfl⟩,
    ⟨M,fun t => ?_,rfl⟩,?_⟩
  · change g t = Complex.exp (Complex.log (-(g t)) + Complex.log (-1))
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hback t)),
      Complex.exp_log (by simp : (-1:ℂ) ≠ 0)]
    ring
  change 2 * (π : ℂ) * Complex.I = Complex.log (f 1) - Complex.log (f 0) -
    ((Complex.log (-(g 1)) + Complex.log (-1)) - (Complex.log (-(g 0)) + Complex.log (-1)))
  rw [← h0,← h1]
  apply Complex.ext
  · simp [Complex.log_re]
  simp [Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hj,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hi]
  ring

theorem not_both_positive (p q r z : C(I,ℂ)) (a b : C(I,I))
    (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (hp : ∀ s t, p t ≠ z s) (hq : ∀ s t, q t ≠ z s)
    (hr₀ : ∀ t, r t ≠ z 0) (hr₁ : ∀ t, r t ≠ z 1)
    (ha : a 0 = b 0) (hb : a 1 = b 1)
    (hP : Contour (about (r.comp a) (z 0)) (about p (z 0)) (2 * π * Complex.I))
    (hQ : Contour (about (r.comp b) (z 0)) (about q (z 0)) 0)
    (hP' : Contour (about (r.comp a) (z 1)) (about p (z 1)) 0)
    (hQ' : Contour (about (r.comp b) (z 1)) (about q (z 1)) (2 * π * Complex.I)) :
    False := by
  have he := congrArg Complex.im (jump p q r z a b h0 h1 hp hq hr₀ hr₁ ha hb hP hQ hP' hQ')
  simp at he
  linarith [Real.pi_pos]

end UniqueShortestPaths.Surface.Contour

end

/-! Winding under the change from a disk chart to a surface chart.
An outer contour is moved to a sufficiently small one inside the
neighborhood on which the atlas gives a deformation. This lemma
only needs homotopies on the two curves and allows collapsed boundary
segments away from the observer. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Contour
open Topology Set
open scoped Classical unitInterval

theorem homotopy {f g : I × I → ℂ} (hf : Continuous f) (hg : Continuous g)
    (nf : ∀ z, f z ≠ 0) (ng : ∀ z, g z ≠ 0)
    (h0 : ∀ s, f (s,0) = g (s,0)) (h1 : ∀ s, f (s,1) = g (s,1))
    {v : ℂ} (h : Contour (fun t => f (0,t)) (fun t => g (0,t)) v) :
    Contour (fun t => f (1,t)) (fun t => g (1,t)) v := by
  let H (z : I × (Bool × I)) := if z.2.1 then f (z.1,z.2.2) else g (z.1,z.2.2)
  let K (z : Bool × (I × I)) := if z.1 then f z.2 else g z.2
  have hk : Continuous K := continuous_prod_of_discrete_left.mpr (by
    intro b; cases b <;> simp [K,hf,hg])
  have hc : Continuous H := hk.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hn : ∀ z, H z ≠ 0 := by
    rintro ⟨s,b,t⟩
    cases b <;> simp [H,nf,ng]
  let R (x y : Bool × I) := ∀ s, H (s,x) = H (s,y)
  obtain ⟨L,hL,hr⟩ := LogChange.along (R := R) H hc hn (fun s x y h => h s)
  let M (b : Bool) : C(I,ℂ) := ⟨fun t => L (b,t),
    L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact h.change (M true) (M false) (hr (true,0) (false,0) h0)
    (hr (true,1) (false,1) h1) (fun t => hL (true,t)) (fun t => hL (false,t))

theorem outside {f g : I × I → ℂ} (hf : Continuous f) (hg : Continuous g)
    (nf : ∀ z, f z ≠ 0) (ng : ∀ z, g z ≠ 0)
    (h0 : ∀ s, f (s,0) = g (s,0)) (h1 : ∀ s, f (s,1) = g (s,1))
    (he : ∀ t, f (0,t) = g (0,t)) :
    Contour (fun t => f (1,t)) (fun t => g (1,t)) 0 := by
  apply homotopy hf hg nf ng h0 h1
  have hc : Continuous (fun t => f (0,t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,hv⟩ := Turn.exists_of_nonzero hc (fun t => nf _)
  rw [← show (fun t => f (0,t)) = fun t => g (0,t) from funext he]
  exact ⟨v,v,hv,hv,(sub_self v).symm⟩

/-- The exact atlas hypothesis supplies the punctured neighborhood.
Every contour contained in it has the same increment in both charts. -/
theorem local_invariance {Y : Type*} [TopologicalSpace Y]
    {A : Set (OpenPartialHomeomorph Y ℂ)} (ha : OrientedAtlas A)
    {e e' : OpenPartialHomeomorph Y ℂ} (he : e ∈ A) (he' : e' ∈ A)
    (x : Y) (hx : x ∈ e.source ∩ e'.source) :
    ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∩ e'.source ∧
      ∀ (p q : C(I,Y)), p 0 = q 0 → p 1 = q 1 →
        (∀ t, p t ∈ U ∧ p t ≠ x) → (∀ t, q t ∈ U ∧ q t ≠ x) →
        ∀ w, Contour (fun t => e (p t) - e x) (fun t => e (q t) - e x) w →
          Contour (fun t => e' (p t) - e' x) (fun t => e' (q t) - e' x) w := by
  obtain ⟨U,ho,hx,hs,hd⟩ := ha.2 e he e' he' x hx
  refine ⟨U,ho,hx,hs,?_⟩
  intro p q h0 h1 hp hq w h
  let P : C(I,↥(U \ {x})) := ⟨fun t => ⟨p t,hp t⟩,p.continuous.subtype_mk _⟩
  let Q : C(I,↥(U \ {x})) := ⟨fun t => ⟨q t,hq t⟩,q.continuous.subtype_mk _⟩
  exact deform hd P Q (Subtype.ext h0) (Subtype.ext h1) h

end UniqueShortestPaths.Surface.Contour

end
