import UniqueShortestPaths.Collar

/-! Local comparison in the chart of an edge point. Each sector
has its own disk coordinates. The observers meet at the seam. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Contour
open Set Topology
open scoped Classical unitInterval Real
variable {X : Type*} [TopologicalSpace X]

structure Placed (A : Set (OpenPartialHomeomorph X ℂ)) (f : OpenPartialHomeomorph X ℂ) where
  s : Sector
  w : Circle
  F : C(Disk,X)
  fits : s.Fits w F f.source
  face : ∃ e ∈ A, ∀ d : Disk, ‖d.val‖ < 1 → F d ∈ e.source ∧ e (F d) = d.val
  inj : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, F y = F x → y = x
  ends : ∀ t, F (s.backCurve w t) ≠ F (Sector.pole w)

namespace Placed
variable {A : Set (OpenPartialHomeomorph X ℂ)} {f : OpenPartialHomeomorph X ℂ}
variable (p q : Placed A f)

def Apart := ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, p.F x ≠ q.F y

def trace (g : C(I,Disk)) (h : ∀ t, p.F (g t) ∈ f.source) : C(I,ℂ) :=
  ⟨fun t => f (p.F (g t)),f.continuousOn.comp_continuous
    (p.F.continuous.comp g.continuous) h⟩

theorem front_in (t : I) : p.F (p.s.frontCurve p.w t) ∈ f.source := by
  simpa using p.fits.2.2.1 1 t

theorem back_in (t : I) : p.F (p.s.backCurve p.w t) ∈ f.source := by
  simpa using p.fits.2.2.2 1 t

def front := p.trace _ p.front_in
def back := p.trace _ p.back_in
def eye := p.trace _ p.fits.2.1

theorem left : p.front 0 = p.back 0 := by simp [front,back,trace,p.s.same0]
theorem right : p.front 1 = p.back 1 := by simp [front,back,trace,p.s.same1]
theorem start : p.eye 0 = f (p.F (p.s.center p.w)) := by simp [eye,trace]
theorem finish : p.eye 1 = f (p.F (Sector.pole p.w)) := by simp [eye,trace]

theorem positive (ha : OrientedAtlas A) (hf : f ∈ A) :
    Contour (about p.front (p.eye 0)) (about p.back (p.eye 0)) (2 * π * Complex.I) := by
  obtain ⟨e,he,hF⟩ := p.face
  rw [p.start]
  exact transfer ha he hf p.F hF _ (p.s.interior p.w) p.fits.1 _ _
    (p.s.same0 p.w) (p.s.same1 p.w)
    (fun t h => p.s.front_avoids p.w t (p.inj _ (p.s.interior p.w) _ h))
    (fun t h => p.s.back_avoids p.w t le_rfl
      (congrArg Subtype.val (p.inj _ (p.s.interior p.w) _ h)))
    p.fits.2.2.1 p.fits.2.2.2 (p.s.winds_disk p.w)

theorem zero (h : q.Apart p) :
    Contour (about p.front (q.eye 0)) (about p.back (q.eye 0)) 0 := by
  rw [q.start]
  exact exterior f p.F (p.s.center p.w) _ q.fits.1 _ _ (p.s.same0 p.w) (p.s.same1 p.w)
    (fun a t => ⟨p.fits.2.2.1 a t,(h _ (q.s.interior q.w) _).symm⟩)
    (fun a t => ⟨p.fits.2.2.2 a t,(h _ (q.s.interior q.w) _).symm⟩)

theorem avoids (u t : I) : p.back t ≠ p.eye u := by
  intro he
  have eq := f.injOn (p.back_in t) (p.fits.2.1 u) he
  rcases (show u ≤ 1 from u.property.2).eq_or_lt with hu|hu
  · exact p.ends t (by simpa [hu] using eq)
  exact p.s.misses p.w u t (p.inj _ (p.s.observer_in p.w hu) _ eq)

theorem other (h : q.Apart p) (hend : p.eye 1 = q.eye 1) (u t : I) :
    p.back t ≠ q.eye u := by
  rcases (show u ≤ 1 from u.property.2).eq_or_lt with hu|hu
  · rw [hu,← hend];exact p.avoids _ _
  exact fun he => h _ (q.s.observer_in q.w hu) _ (f.injOn (p.back_in t) (q.fits.2.1 u) he).symm

theorem incompatible (ha : OrientedAtlas A) (hf : f ∈ A)
    (hp : p.Apart q) (hq : q.Apart p) (hend : p.eye 1 = q.eye 1)
    (h0 : p.front 0 = q.front 0) (h1 : p.front 1 = q.front 1)
    (h : ∀ y ∈ ({p.eye 0,q.eye 0} : Set ℂ), Contour (about p.front y) (about q.front y) 0) :
    False := by
  have h0' := p.left.symm.trans (h0.trans q.left)
  have h1' := p.right.symm.trans (h1.trans q.right)
  have a := move p.back q.back p.eye h0' h1' p.avoids (q.other p hp hend.symm)
    (subtract (p.positive ha hf) (q.zero p hp) (h _ (by simp)))
  have b := move p.back q.back q.eye h0' h1' (p.other q hq hend) q.avoids
    (subtract (p.zero q hq) (q.positive ha hf) (h _ (by simp)))
  rw [hend] at a
  have he := congrArg Complex.im (a.unique b)
  simp at he
  linarith [Real.pi_pos]

end Placed
end UniqueShortestPaths.Surface.Contour
end

/-! Interpolate directly between the two edge parameters.
Any intermediate parameter is reached by the first traversal.
No strict monotonicity or parametrized inverse is needed. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Contour
open Set Topology
open scoped Classical unitInterval Real
variable {X : Type*} [TopologicalSpace X]

theorem interpolate {a b : C(I,ℝ)} {f : ℝ → ℂ} {x : ℂ}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h : ∀ t, a t ∈ Icc (a 0) (a 1)) (k : ∀ t, b t ∈ Icc (a 0) (a 1))
    (hc : ContinuousOn f (Icc (a 0) (a 1))) (hn : ∀ t, f (a t) ≠ x) :
    Contour (fun t => f (a t) - x) (fun t => f (b t) - x) 0 := by
  let m (z : I × I) := (1-z.1.val) * b z.2 + z.1.val * a z.2
  have hm : Continuous m := by unfold m;fun_prop
  have hi (z : I × I) : m z ∈ Icc (a 0) (a 1) :=
    convex_Icc _ _ (k z.2) (h z.2) (sub_nonneg.mpr z.1.property.2) z.1.property.1
      (sub_add_cancel _ _)
  have aux (t : ℝ) (ht : t ∈ Icc (a 0) (a 1)) : f t ≠ x := by
    obtain ⟨u,_,rfl⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
      a.continuous.continuousOn ht
    exact hn u
  have cf := (hc.comp_continuous hm hi).sub (continuous_const (y := x))
  have cg := (hc.comp_continuous (b.continuous.comp (show Continuous (fun z : I × I => z.2) from continuous_snd))
    (fun z => k z.2)).sub (continuous_const (y := x))
  have H := outside cf cg (fun z => sub_ne_zero.mpr (aux _ (hi z)))
    (fun z => sub_ne_zero.mpr (aux _ (k z.2)))
    (by intro s; simp [m,h0];ring_nf)
    (by intro s; simp [m,h1];ring_nf)
    (by intro t; simp [m])
  simpa [m] using H

namespace Placed
variable {A : Set (OpenPartialHomeomorph X ℂ)} {f : OpenPartialHomeomorph X ℂ}
variable (p q : Placed A f)

theorem along_edge (ha : OrientedAtlas A) (hf : f ∈ A)
    (hp : p.Apart q) (hq : q.Apart p) (hend : p.F (Sector.pole p.w) = q.F (Sector.pole q.w))
    (L : ℝ → X) (a b : C(I,ℝ)) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h : ∀ t, a t ∈ Icc (a 0) (a 1)) (k : ∀ t, b t ∈ Icc (a 0) (a 1))
    (hc : ContinuousOn L (Icc (a 0) (a 1)))
    (hP : ∀ t, p.F (p.s.frontCurve p.w t) = L (a t))
    (hQ : ∀ t, q.F (q.s.frontCurve q.w t) = L (b t)) :
    False := by
  have hqb (t : I) : q.front t = f (L (b t)) := congrArg f (hQ t)
  have hpa' (t : I) : p.front t = f (L (a t)) := congrArg f (hP t)
  have hL : ContinuousOn (f ∘ L) (Icc (a 0) (a 1)) := by
    refine f.continuousOn.comp hc ?_
    intro t ht
    obtain ⟨u,_,rfl⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
      a.continuous.continuousOn ht
    rw [← hP];exact p.front_in _
  refine p.incompatible q ha hf hp hq (by rw [p.finish,q.finish,hend])
    (by rw [hpa',hqb,h0]) (by rw [hpa',hqb,h1]) ?_
  intro y hy
  have hn (t : I) : (f ∘ L) (a t) ≠ y := by
    rw [Function.comp_apply,← hpa']
    rcases hy with rfl|hy
    · rw [p.start]
      exact fun eq => p.s.front_avoids p.w t (p.inj _ (p.s.interior p.w) _
        (f.injOn (p.front_in t) p.fits.1 eq))
    obtain rfl : y = q.eye 0 := hy
    rw [q.start]
    exact fun eq => hq _ (q.s.interior q.w) _ (f.injOn (p.front_in t) q.fits.1 eq).symm
  unfold about
  simp only [hpa',hqb]
  exact interpolate h0 h1 h k hL hn

end Placed
end UniqueShortestPaths.Surface.Contour
end
