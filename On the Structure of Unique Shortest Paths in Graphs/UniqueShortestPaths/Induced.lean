import UniqueShortestPaths.ArcWinding
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Choosing a common regular observer on an open edge. The two
attaching maps may collapse intervals, including entire subarcs of
their rims. Omit the values attained at rational angles in either
parametrization. A monotone function can then hit the chosen value
at most once. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Seam
open Set Topology Pairing
open scoped unitInterval Classical

def coord (rev : Bool) (r : Segment) : ℝ := if rev then -r.val else r.val

theorem coord_ext (rev : Bool) {r s : Segment} (h : coord rev r = coord rev s) : r = s := by
  cases rev <;> exact Subtype.ext (by simpa [coord] using h)

def reading (rev : Bool) (g : C(ℝ,Segment)) : C(ℝ,ℝ) :=
  ⟨fun u => coord rev (g u),by cases rev <;> simp only [coord,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop⟩

structure Traverses (f : C(ℝ,ℝ)) (a b : ℝ) : Prop where
  lt : a < b
  left : f a = -1
  right : f b = 1
  mono : Monotone f

theorem traverses {a b : ℝ} (hab : a < b) {g : C(ℝ,Segment)} (rev : Bool)
    (hm : Monotone g ∨ Antitone g) (h0 : g a = signed rev 0) (h1 : g b = signed (!rev) 0) :
    Traverses (reading rev g) a b := by
  have h : reading rev g a = -1 := by cases rev <;> simp [reading,coord,h0,signed]
  have k : reading rev g b = 1 := by cases rev <;> simp [reading,coord,h1,signed]
  refine ⟨hab,h,k,?_⟩
  have alt : Monotone (reading rev g) ∨ Antitone (reading rev g) := by
    cases rev
    · rcases hm with hm|hm
      · exact .inl fun _ _ h => hm h
      · exact .inr fun _ _ h => hm h
    rcases hm with hm|hm
    · exact .inr fun _ _ h => neg_le_neg (show (g _).val ≤ (g _).val from hm h)
    · exact .inl fun _ _ h => neg_le_neg (show (g _).val ≤ (g _).val from hm h)
  exact alt.resolve_right (fun ha => by linarith [ha hab.le])

def UniqueAt (f : C(ℝ,ℝ)) (x : ℝ) :=
  ∀ a b : ℝ, f a = x → f b = x → a = b

theorem unique_of_avoid {f : C(ℝ,ℝ)} {x : ℝ}
    (hm : Monotone f) (h : ∀ q : ℚ, x ≠ f q) : UniqueAt f x := by
  have aux (a b : ℝ) (ha : f a = x) (hb : f b = x) (hab : a < b) : False := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hab
    exact h q (le_antisymm (ha ▸ hm hq.le) (hb ▸ hm hq'.le))
  intro a b ha hb
  exact le_antisymm (le_of_not_gt (aux b a hb ha)) (le_of_not_gt (aux a b ha hb))

theorem regular (f g : C(ℝ,ℝ)) (hf : Monotone f) (hg : Monotone g)
    {l r : ℝ} (hlr : l < r) :
    ∃ x ∈ Ioo l r, UniqueAt f x ∧ UniqueAt g x := by
  let d (i : Bool × ℚ) := if i.1 then g i.2 else f i.2
  have hd : Dense (⋂ i, ({d i}ᶜ : Set ℝ)) :=
    dense_iInter_of_isOpen (fun _ => isClosed_singleton.isOpen_compl)
      (fun i => dense_compl_singleton (d i))
  obtain ⟨x,hx,h⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hlr)
  exact ⟨x,h,unique_of_avoid hf (fun q => mem_iInter.mp hx (false,q)),
    unique_of_avoid hg (fun q => mem_iInter.mp hx (true,q))⟩

theorem Traverses.observer {f : C(ℝ,ℝ)} {a b : ℝ} (hf : Traverses f a b)
    {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    ∃ u ∈ Ioo a b, f u = x := by
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hf.lt.le f.continuous.continuousOn
    (show x ∈ Icc (f a) (f b) by rw [hf.left,hf.right];exact ⟨hx.1.le,hx.2.le⟩)
  refine ⟨u,⟨hu.1.lt_of_ne (fun h => ?_),hu.2.lt_of_ne (fun h => ?_)⟩,he⟩
  · exact hx.1.ne (hf.left.symm.trans ((congrArg f h).trans he))
  exact hx.2.ne (he.symm.trans ((congrArg f h).trans hf.right))

theorem near {f : C(ℝ,ℝ)} {x u a b : ℝ} (hm : Monotone f) (hu : f u = x)
    (hx : UniqueAt f x) (hl : a < u) (hr : u < b) :
    f a < x ∧ x < f b := by
  subst x
  exact ⟨(hm hl.le).lt_of_ne fun h => hl.ne (hx _ _ h rfl),
    (hm hr.le).lt_of_ne fun h => hr.ne (hx _ _ rfl h.symm)⟩

theorem align {f g : C(ℝ,ℝ)} {x u v a b c d : ℝ} (hf : Monotone f) (hg : Monotone g)
    (hu : f u = x) (hv : g v = x) (hx : UniqueAt f x) (hy : UniqueAt g x)
    (ha : a < u) (hb : u < b) (hc : c < v) (hd : v < d) :
    ∃ A B C D : ℝ, a < A ∧ A < u ∧ u < B ∧ B < b ∧
      c < C ∧ C < v ∧ v < D ∧ D < d ∧ f A = g C ∧ f B = g D ∧
      UniqueAt f (f A) ∧ UniqueAt f (f B) ∧ UniqueAt g (g C) ∧ UniqueAt g (g D) := by
  obtain ⟨fal,fbr⟩ := near hf hu hx ha hb
  obtain ⟨gcl,gdr⟩ := near hg hv hy hc hd
  obtain ⟨l,⟨hl,hl'⟩,fl,gl⟩ := regular f g hf hg (max_lt fal gcl)
  obtain ⟨r,⟨hr,hr'⟩,fr,gr⟩ := regular f g hf hg (lt_min fbr gdr)
  obtain ⟨A,_,hA⟩ := intermediate_value_Icc ha.le f.continuous.continuousOn
    (show l ∈ Icc (f a) (f u) from ⟨(le_max_left _ _).trans hl.le,hu.symm ▸ hl'.le⟩)
  obtain ⟨C,_,hC⟩ := intermediate_value_Icc hc.le g.continuous.continuousOn
    (show l ∈ Icc (g c) (g v) from ⟨(le_max_right _ _).trans hl.le,hv.symm ▸ hl'.le⟩)
  obtain ⟨B,_,hB⟩ := intermediate_value_Icc hb.le f.continuous.continuousOn
    (show r ∈ Icc (f u) (f b) from ⟨hu.symm ▸ hr.le,hr'.le.trans (min_le_left _ _)⟩)
  obtain ⟨D,_,hD⟩ := intermediate_value_Icc hd.le g.continuous.continuousOn
    (show r ∈ Icc (g v) (g d) from ⟨hv.symm ▸ hr.le,hr'.le.trans (min_le_right _ _)⟩)
  refine ⟨A,B,C,D,hf.reflect_lt ?_,hf.reflect_lt ?_,hf.reflect_lt ?_,hf.reflect_lt ?_,
    hg.reflect_lt ?_,hg.reflect_lt ?_,hg.reflect_lt ?_,hg.reflect_lt ?_,
    hA.trans hC.symm,hB.trans hD.symm,hA.symm ▸ fl,hB.symm ▸ fr,hC.symm ▸ gl,hD.symm ▸ gr⟩
  all_goals simp only [hA,hB,hC,hD,hu,hv]
  all_goals first
    | exact hl'
    | exact hr
    | exact (max_lt_iff.mp hl).1
    | exact (max_lt_iff.mp hl).2
    | exact (lt_min_iff.mp hr').1
    | exact (lt_min_iff.mp hr').2

end UniqueShortestPaths.Surface.Seam
end

/-! A single boundary visit in the original disk chart. A face
need not embed on its rim, even on the arc under consideration. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Seam
open Contour Topology Set
open scoped Classical unitInterval Real
variable {X : Type*} [TopologicalSpace X]

structure Incident (A : Set (OpenPartialHomeomorph X ℂ)) (L : ℝ → X) where
  F : C(Disk,X)
  face : ∃ e ∈ A, ∀ d : Disk, ‖d.val‖ < 1 → F d ∈ e.source ∧ e (F d) = d.val
  inj : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, F y = F x → y = x
  z : Disk
  hz : ‖z.val‖ = 1
  a : ℝ
  b : ℝ
  g : C(ℝ,ℝ)
  walk : Traverses g a b
  map : ∀ t ∈ Icc a b, F (pointAt z hz t) = L (g t)
  inner : ∀ t ∈ Ioo a b, g t ∈ Ioo (-1) 1

namespace Incident
variable {A : Set (OpenPartialHomeomorph X ℂ)} {L : ℝ → X}
variable (p : Incident A L)

def rim (u : ℝ) : Circle :=
  ⟨(pointAt p.z p.hz u).val,by
    change -(Circle.exp u).val * p.z.val ∈ Metric.sphere (0:ℂ) 1
    simp [p.hz]⟩

theorem pole (u : ℝ) : Sector.pole (p.rim u) = pointAt p.z p.hz u := rfl

theorem front_eq (s : Sector) (u : ℝ) (t : I) :
    s.frontCurve (p.rim u) t = pointAt p.z p.hz (u + s.theta t) := by
  ext1
  change (-(Circle.exp u).val * p.z.val) * ray (s.theta t) 1 =
    -(Circle.exp (u + s.theta t)).val * p.z.val
  simp only [ray,Circle.exp_add,Circle.coe_mul,Complex.ofReal_one]
  ring

def edgeParam (s : Sector) (u : ℝ) : C(I,ℝ) :=
  ⟨fun t => p.g (u + s.theta t),by fun_prop⟩

theorem hits (s : Sector) (u : ℝ) (ha : p.a < u + s.a) (hb : u + s.b < p.b)
    (t : I) :
    p.F (s.frontCurve (p.rim u) t) = L (p.edgeParam s u t) := by
  rw [p.front_eq]
  exact p.map _ ⟨by linarith [(s.bounds t).1],by linarith [(s.bounds t).2]⟩

theorem range_param (s : Sector) (u : ℝ) (t : I) :
    p.edgeParam s u t ∈ Icc (p.edgeParam s u 0) (p.edgeParam s u 1) := by
  simp only [edgeParam,ContinuousMap.coe_mk,Sector.theta0,Sector.theta1]
  exact ⟨p.walk.mono (by linarith [(s.bounds t).1]),p.walk.mono (by linarith [(s.bounds t).2])⟩

theorem avoids_pole (s : Sector) (u : ℝ) (ha : p.a < u + s.a) (hb : u + s.b < p.b)
    (hL : InjOn L (Ioo (-1) 1)) (hu : UniqueAt p.g (p.g u)) (t : I) :
    p.F (s.backCurve (p.rim u) t) ≠ p.F (Sector.pole (p.rim u)) := by
  intro he
  rcases (s.back_bounds t).2.eq_or_lt with h|h
  · have eq : s.backCurve (p.rim u) t = s.frontCurve (p.rim u) t := by
      ext1
      simp [Sector.backCurve,Sector.frontCurve,h]
    have hit : u + s.theta t ∈ Ioo p.a p.b := by
      constructor <;> linarith [(s.bounds t).1,(s.bounds t).2]
    have mid : u ∈ Ioo p.a p.b := by constructor <;> linarith [s.left,s.right]
    rw [eq,p.front_eq,p.pole,p.map _ (Ioo_subset_Icc_self hit),p.map _ (Ioo_subset_Icc_self mid)] at he
    have z := hu _ _ (hL (p.inner _ hit) (p.inner _ mid) he) rfl
    exact (s.back_mid t (by linarith)).not_ge (by linarith [s.radius_bounds.2])
  have hi : ‖(s.backCurve (p.rim u) t).val‖ < 1 := by
    simpa [Sector.backCurve,norm_ray _ (s.lower t).le] using h
  have eq := p.inj _ hi _ he.symm
  exact s.misses (p.rim u) 1 t (by rw [s.observer_one,eq])

def place (f : OpenPartialHomeomorph X ℂ) (s : Sector) (u : ℝ)
    (ha : p.a < u + s.a) (hb : u + s.b < p.b)
    (hL : InjOn L (Ioo (-1) 1)) (hu : UniqueAt p.g (p.g u))
    (h : s.Fits (p.rim u) p.F f.source) : Placed A f :=
  ⟨s,p.rim u,p.F,h,p.face,p.inj,p.avoids_pole s u ha hb hL hu⟩

end Incident
end UniqueShortestPaths.Surface.Seam
end

/-! Equal induced edge directions are impossible for two disjoint
open disks with orientation-compatible charts. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Seam.Incident
open Contour Set Topology
open scoped Classical unitInterval Real
variable {X : Type*} [TopologicalSpace X]

theorem clash {A : Set (OpenPartialHomeomorph X ℂ)} {L : ℝ → X}
    (ha : OrientedAtlas A) (hc : ContinuousOn L (Ioo (-1) 1)) (hL : InjOn L (Ioo (-1) 1))
    (p q : Incident A L)
    (hp : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, p.F x ≠ q.F y)
    (hq : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, q.F x ≠ p.F y) : False := by
  obtain ⟨x,hx,hp',hq'⟩ := regular p.g q.g p.walk.mono q.walk.mono
    (show (-1:ℝ) < 1 by norm_num)
  obtain ⟨u,hu,eu⟩ := p.walk.observer hx
  obtain ⟨v,hv,ev⟩ := q.walk.observer hx
  obtain ⟨f,hf,hx'⟩ := ha.1 (L x)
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
  refine P.along_edge Q ha hf hp hq (pu.trans qv.symm) L _ _ e₀ e₁
    (p.range_param s u) (by rw [e₀,e₁];exact q.range_param r v)
    (hc.mono ?_) (p.hits s u sa sb) (q.hits r v ra rb)
  have h0 := p.inner (u+s.a) ⟨sa,by linarith [s.left,s.right]⟩
  have h1 := p.inner (u+s.b) ⟨by linarith [s.left,s.right],sb⟩
  simp only [edgeParam,ContinuousMap.coe_mk,Sector.theta0,Sector.theta1]
  exact fun _ hz => ⟨h0.1.trans_le hz.1,hz.2.trans_lt h1.2⟩

end UniqueShortestPaths.Surface.Seam.Incident
end

/-! Compare signed traversals returned by cycle_reading using the
surface atlas. Pole labels need not be distinct. -/
noncomputable section
namespace UniqueShortestPaths.Surface.Seam
open Set Topology Pairing
open scoped Classical unitInterval
variable {V E X : Type*} [TopologicalSpace X]

def clip (x : ℝ) : Segment :=
  ⟨max (-1) (min x 1),le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

def edgeLine (s : Skeleton V E X) (e : E) (rev : Bool) : C(ℝ,X) where
  toFun x := s.edge e (clip (if rev then -x else x))
  continuous_toFun := (s.edge e).continuous.comp
    (Continuous.subtype_mk (by cases rev <;> simp <;> fun_prop) _)

theorem edge_line (s : Skeleton V E X) (e : E) (rev : Bool) (x : Segment) :
    edgeLine s e rev (coord rev x) = s.edge e x := by
  have h : clip x.val = x :=
    Subtype.ext ((congrArg (max (-1)) (min_eq_left x.property.2)).trans (max_eq_right x.property.1))
  cases rev <;> simp [edgeLine,coord,h]

theorem edge_line_inj (s : Skeleton V E X) (e : E) (rev : Bool) :
    InjOn (edgeLine s e rev) (Ioo (-1) 1) := by
  let g (t : ℝ) := if rev then -t else t
  have he (t : ℝ) (ht : t ∈ Ioo (-1) 1) : (clip (g t)).val = g t ∧ clip (g t) ∈ innerSeg := by
    have hg : g t ∈ Ioo (-1) 1 := by
      cases rev
      · exact ht
      simp only [g,ite_true]
      constructor <;> linarith [ht.1,ht.2]
    have hh : (clip (g t)).val = g t := by simp [clip,min_eq_left hg.2.le,max_eq_right hg.1.le]
    exact ⟨hh,by rw [innerSeg,mem_ofPred_eq,hh];exact hg⟩
  intro x hx y hy h
  have z : (⟨clip (g x),(he x hx).2⟩ : innerSeg) = ⟨clip (g y),(he y hy).2⟩ :=
    (s.interval e).injective h
  have eq := congrArg (fun a : innerSeg => a.val.val) z
  change (clip (g x)).val = (clip (g y)).val at eq
  rw [(he x hx).1,(he y hy).1] at eq
  cases rev <;> simpa [g] using eq

structure Visit (s : Skeleton V E X) (e : E) (F : C(Disk,X)) (rev : Bool) where
  z : Disk
  hz : ‖z.val‖ = 1
  a : ℝ
  b : ℝ
  lt : a < b
  g : C(ℝ,Segment)
  mono : Monotone g ∨ Antitone g
  left : g a = signed rev 0
  right : g b = signed (!rev) 0
  map : ∀ t ∈ Icc a b, F (pointAt z hz t) = s.edge e (g t)
  interior : ∀ t ∈ Ioo a b, F (pointAt z hz t) ∈ s.edge e '' innerSeg

def DiskChart (A : Set (OpenPartialHomeomorph X ℂ)) (F : C(Disk,X)) :=
  ∃ f ∈ A, ∀ x : Disk, ‖x.val‖ < 1 → F x ∈ f.source ∧ f (F x) = x.val

def NoOther (F : C(Disk,X)) :=
  ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, F y = F x → y = x

def Visit.incident {s : Skeleton V E X} {e : E} {F : C(Disk,X)} {rev : Bool}
    {A : Set (OpenPartialHomeomorph X ℂ)}
    (v : Visit s e F rev) (hd : DiskChart A F) (hi : NoOther F) :
    Incident A (edgeLine s e rev) where
  F := F
  face := hd
  inj := hi
  z := v.z
  hz := v.hz
  a := v.a
  b := v.b
  g := reading rev v.g
  walk := traverses v.lt rev v.mono v.left v.right
  map t ht := (v.map t ht).trans (edge_line _ _ _ _).symm
  inner t ht := by
    have h : v.g t ∈ innerSeg := by
      obtain ⟨r,hr,he⟩ := v.interior t ht
      rw [v.map t (Ioo_subset_Icc_self ht)] at he
      obtain ⟨k,u,hu⟩ := signed_full (v.g t)
      rw [← hu] at he ⊢
      rcases u.property.1.eq_or_lt with h|h
      · have h0 : u = 0 := Subtype.ext h.symm
        rw [h0,s.bound] at he
        exact (s.away e _ hr _ he).elim
      exact (inner_signed k u).mpr h
    cases rev
    · exact h
    change -(v.g t).val ∈ Ioo (-1) 1
    constructor <;> linarith [h.1,h.2]

theorem opposite {s : Skeleton V E X} {e : E} {F G : C(Disk,X)} {i j : Bool}
    {A : Set (OpenPartialHomeomorph X ℂ)} (ha : OrientedAtlas A)
    (hf : DiskChart A F) (hg : DiskChart A G) (hi : NoOther F) (hj : NoOther G)
    (hp : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, F x ≠ G y)
    (hq : ∀ x : Disk, ‖x.val‖ < 1 → ∀ y : Disk, G x ≠ F y)
    (v : Visit s e F i) (w : Visit s e G j) : i ≠ j := by
  rintro rfl
  exact Incident.clash ha (edgeLine s e i).continuous.continuousOn (edge_line_inj s e i)
    (v.incident hf hi) (w.incident hg hj) hp hq

end UniqueShortestPaths.Surface.Seam
end
