import UniqueShortestPaths.Induced

/-! Local form of the existing orientation calculation for pp. 7–8.
Only face interiors and shared edge interiors require plane charts.
Boundary points may have only half-plane charts. These specializations
repeat the winding proof with its coverage hypothesis localized, keeping
the closed-surface library and its hypotheses intact. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing
open scoped Classical unitInterval Real
variable {X : Type*} [TopologicalSpace X]

def Compatible {Y : Type*} [TopologicalSpace Y] (A : Set (OpenPartialHomeomorph Y ℂ)) :=
  ∀ e ∈ A, ∀ f ∈ A, Agrees e f

namespace Contour
theorem invariance_local {Y : Type*} [TopologicalSpace Y]
    {A : Set (OpenPartialHomeomorph Y ℂ)} (ha : Compatible A)
    {e e' : OpenPartialHomeomorph Y ℂ} (he : e ∈ A) (he' : e' ∈ A)
    (x : Y) (hx : x ∈ e.source ∩ e'.source) :
    ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∩ e'.source ∧
      ∀ (p q : C(I,Y)), p 0 = q 0 → p 1 = q 1 →
        (∀ t, p t ∈ U ∧ p t ≠ x) → (∀ t, q t ∈ U ∧ q t ≠ x) →
        ∀ w, Contour (fun t => e (p t) - e x) (fun t => e (q t) - e x) w →
          Contour (fun t => e' (p t) - e' x) (fun t => e' (q t) - e' x) w := by
  obtain ⟨U,ho,hx,hs,hd⟩ := ha e he e' he' x hx
  refine ⟨U,ho,hx,hs,?_⟩
  intro p q h0 h1 hp hq w h
  let P : C(I,↥(U \ {x})) := ⟨fun t => ⟨p t,hp t⟩,p.continuous.subtype_mk _⟩
  let Q : C(I,↥(U \ {x})) := ⟨fun t => ⟨q t,hq t⟩,q.continuous.subtype_mk _⟩
  exact deform hd P Q (Subtype.ext h0) (Subtype.ext h1) h

theorem transfer_local {A : Set (OpenPartialHomeomorph X ℂ)} (ha : Compatible A)
    {e f : OpenPartialHomeomorph X ℂ} (he : e ∈ A) (hf : f ∈ A)
    (F : C(Disk,X)) (hF : ∀ d : Disk, ‖d.val‖ < 1 → F d ∈ e.source ∧ e (F d) = d.val)
    (x : Disk) (hx : ‖x.val‖ < 1) (hxf : F x ∈ f.source)
    (p q : C(I,Disk)) (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (hp : ∀ t, F (p t) ≠ F x) (hq : ∀ t, F (q t) ≠ F x)
    (sp : ∀ s t, F (shrink x (s,p t)) ∈ f.source)
    (sq : ∀ s t, F (shrink x (s,q t)) ∈ f.source)
    {w : ℂ} (hw : Contour (fun t => (p t).val - x.val) (fun t => (q t).val - x.val) w) :
    Contour (fun t => f (F (p t)) - f (F x)) (fun t => f (F (q t)) - f (F x)) w := by
  obtain ⟨U,ho,hu,_,invar⟩ := invariance_local ha he hf (F x) ⟨(hF x hx).1,hxf⟩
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

namespace Placed
variable {A : Set (OpenPartialHomeomorph X ℂ)} {f : OpenPartialHomeomorph X ℂ}
variable (p q : Placed A f)

theorem positive_local (ha : Compatible A) (hf : f ∈ A) :
    Contour (about p.front (p.eye 0)) (about p.back (p.eye 0)) (2 * π * Complex.I) := by
  obtain ⟨e,he,hF⟩ := p.face
  rw [p.start]
  exact transfer_local ha he hf p.F hF _ (p.s.interior p.w) p.fits.1 _ _
    (p.s.same0 p.w) (p.s.same1 p.w)
    (fun t h => p.s.front_avoids p.w t (p.inj _ (p.s.interior p.w) _ h))
    (fun t h => p.s.back_avoids p.w t le_rfl
      (congrArg Subtype.val (p.inj _ (p.s.interior p.w) _ h)))
    p.fits.2.2.1 p.fits.2.2.2 (p.s.winds_disk p.w)

theorem incompatible_local (ha : Compatible A) (hf : f ∈ A)
    (hp : p.Apart q) (hq : q.Apart p) (hend : p.eye 1 = q.eye 1)
    (h0 : p.front 0 = q.front 0) (h1 : p.front 1 = q.front 1)
    (h : ∀ y ∈ ({p.eye 0,q.eye 0} : Set ℂ), Contour (about p.front y) (about q.front y) 0) :
    False := by
  have h0' := p.left.symm.trans (h0.trans q.left)
  have h1' := p.right.symm.trans (h1.trans q.right)
  have a := move p.back q.back p.eye h0' h1' p.avoids (q.other p hp hend.symm)
    (subtract (p.positive_local ha hf) (q.zero p hp) (h _ (by simp)))
  have b := move p.back q.back q.eye h0' h1' (p.other q hq hend) q.avoids
    (subtract (p.zero q hq) (q.positive_local ha hf) (h _ (by simp)))
  rw [hend] at a
  have he := congrArg Complex.im (a.unique b)
  simp at he
  linarith [Real.pi_pos]

theorem along_edge_local (ha : Compatible A) (hf : f ∈ A)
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
  refine p.incompatible_local q ha hf hp hq (by rw [p.finish,q.finish,hend])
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
end Contour

namespace Seam
namespace Incident
open Contour
theorem clash_local {A : Set (OpenPartialHomeomorph X ℂ)} {L : ℝ → X}
    (ha : Compatible A)
    (cover : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ e ∈ A, L x ∈ e.source)
    (hc : ContinuousOn L (Ioo (-1) 1)) (hL : InjOn L (Ioo (-1) 1))
    (p q : Incident A L)
    (hp : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, p.F x ≠ q.F y)
    (hq : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, q.F x ≠ p.F y) : False := by
  obtain ⟨x,hx,hp',hq'⟩ := regular p.g q.g p.walk.mono q.walk.mono
    (show (-1:ℝ) < 1 by norm_num)
  obtain ⟨u,hu,eu⟩ := p.walk.observer hx
  obtain ⟨v,hv,ev⟩ := q.walk.observer hx
  obtain ⟨f,hf,hx'⟩ := cover x hx
  have pu : p.F (Sector.pole (p.rim u)) = L x := by
    rw [p.pole,p.map _ (Ioo_subset_Icc_self hu),eu]
  have qv : q.F (Sector.pole (q.rim v)) = L x := by
    rw [q.pole,q.map _ (Ioo_subset_Icc_self hv),ev]
  obtain ⟨d,hd,sd⟩ := Sector.fits_near (p.rim u) p.F f.open_source (pu.symm ▸ hx')
  obtain ⟨e,he,se⟩ := Sector.fits_near (q.rim v) q.F f.open_source (qv.symm ▸ hx')
  obtain ⟨ε,hε,h⟩ := exists_between (lt_min (lt_min hd he)
    (lt_min (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))
      (lt_min (lt_min (sub_pos.mpr hv.1) (sub_pos.mpr hv.2))
        (show (0:ℝ) < 1/2 by norm_num))))
  simp only [lt_min_iff] at h
  have h9 := h.1.1
  have h10 := h.1.2
  have h11 := h.2.1.1
  have h12 := h.2.1.2
  have h13 := h.2.2.1.1
  have h14 := h.2.2.1.2
  have h15 := h.2.2.2
  obtain ⟨a,b,c,k,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,e0,e1,_,_,_,_⟩ :=
    align p.walk.mono q.walk.mono eu ev hp' hq'
      (show u-ε < u by linarith) (show u < u+ε by linarith)
      (show v-ε < v by linarith) (show v < v+ε by linarith)
  let s : Sector := ⟨a-u,b-u,ε,by linarith,by linarith,by linarith,hε,by linarith⟩
  let r : Sector := ⟨c-v,k-v,ε,by linarith,by linarith,by linarith,hε,by linarith⟩
  have sa : p.a < u + s.a := by dsimp [s];linarith
  have sb : u + s.b < p.b := by dsimp [s];linarith
  have ra : q.a < v + r.a := by dsimp [r];linarith
  have rb : v + r.b < q.b := by dsimp [r];linarith
  let P := p.place f s u sa sb hL (eu.symm ▸ hp')
    (sd s (by dsimp [s];linarith) (by dsimp [s];linarith) h.1.1)
  let Q := q.place f r v ra rb hL (ev.symm ▸ hq')
    (se r (by dsimp [r];linarith) (by dsimp [r];linarith) h.1.2)
  have e₀ : p.edgeParam s u 0 = q.edgeParam r v 0 := by
    simpa [edgeParam,s,r,add_sub_cancel] using e0
  have e₁ : p.edgeParam s u 1 = q.edgeParam r v 1 := by
    simpa [edgeParam,s,r,add_sub_cancel] using e1
  refine P.along_edge_local Q ha hf hp hq (pu.trans qv.symm) L _ _ e₀ e₁
    (p.range_param s u) (by rw [e₀,e₁];exact q.range_param r v)
    (hc.mono ?_) (p.hits s u sa sb) (q.hits r v ra rb)
  have h0 := p.inner (u+s.a) ⟨sa,by linarith [s.left,s.right]⟩
  have h1 := p.inner (u+s.b) ⟨by linarith [s.left,s.right],sb⟩
  simp only [edgeParam,ContinuousMap.coe_mk,Sector.theta0,Sector.theta1]
  exact fun _ hz => ⟨h0.1.trans_le hz.1,hz.2.trans_lt h1.2⟩

end Incident

variable {V E : Type*}

theorem opposite_local {s : Skeleton V E X} {e : E} {F G : C(Disk,X)} {i j : Bool}
    {A : Set (OpenPartialHomeomorph X ℂ)} (ha : Compatible A)
    (cover : ∀ r ∈ innerSeg, ∃ f ∈ A, s.edge e r ∈ f.source)
    (hf : DiskChart A F) (hg : DiskChart A G) (hi : NoOther F) (hj : NoOther G)
    (hp : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, F x ≠ G y)
    (hq : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, G x ≠ F y)
    (v : Visit s e F i) (w : Visit s e G j) : i ≠ j := by
  rintro rfl
  have hc (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      ∃ f ∈ A, edgeLine s e i x ∈ f.source := by
    apply cover (clip (if i then -x else x))
    have h : (if i then -x else x) ∈ Ioo (-1 : ℝ) 1 := by
      cases i
      · exact hx
      simp only [ite_true]
      constructor <;> linarith [hx.1,hx.2]
    simpa only [innerSeg,mem_ofPred_eq,mem_Ioo,clip,min_eq_left h.2.le,max_eq_right h.1.le] using h
  exact Incident.clash_local ha hc (edgeLine s e i).continuous.continuousOn (edge_line_inj s e i)
    (v.incident hf hi) (w.incident hg hj) hp hq

end Seam
end UniqueShortestPaths.Surface
end
