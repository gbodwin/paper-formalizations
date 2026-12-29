import UniqueShortestPaths.SurfacePairs
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Data.Finset.Sort
import Mathlib.Order.CompleteLatticeIntervals

/-! Definition 1.6. Extract the traversals directly as connected components
of the attaching circles with the preimages of the vertices removed.
No subdivision of those circles or regularity at the vertices is presumed. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical
variable {J V E X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

theorem connected_lift {f : A → X} (hf : IsClosedMap f) {S : Set X}
    (hs : IsConnected S) (h : ∀ x ∈ S, IsConnected (f ⁻¹' {x})) :
    IsConnected (f ⁻¹' S) := by
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨a,ha⟩ := (h x hx).1
  refine ⟨⟨a,show f a ∈ S from (show f a = x from ha).symm ▸ hx⟩,
    isPreconnected_closed_iff.mpr ?_⟩
  rintro B C hb hc hcov ⟨p,hp,hpb⟩ ⟨q,hq,hqc⟩
  have cover : S ⊆ f '' B ∪ f '' C := by
    intro y hy
    obtain ⟨b,hb'⟩ := (h y hy).1
    have he : f b = y := hb'
    exact (hcov (show f b ∈ S from he.symm ▸ hy)).imp
      (fun k => ⟨b,k,he⟩) (fun k => ⟨b,k,he⟩)
  obtain ⟨y,hy,⟨u,hu,eu⟩,v,hv,ev⟩ := isPreconnected_closed_iff.mp hs.2 _ _
    (hf B hb) (hf C hc) cover ⟨f p,hp,p,hpb,rfl⟩ ⟨f q,hq,q,hqc,rfl⟩
  have sub : f ⁻¹' {y} ⊆ f ⁻¹' S := preimage_mono (singleton_subset_iff.mpr hy)
  obtain ⟨z,hz,ht⟩ := isPreconnected_closed_iff.mp (h y hy).2 _ _ hb hc
    (sub.trans hcov) ⟨u,eu,hu⟩ ⟨v,ev,hv⟩
  exact ⟨z,sub hz,ht⟩

theorem inner_connected : IsConnected innerSeg := by
  let g : Ioo (-1 : ℝ) 1 → Segment := fun x => ⟨x.val,x.property.1.le,x.property.2.le⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have he : innerSeg = range g := by
    ext x
    exact ⟨fun h => ⟨⟨x.val,h⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.property⟩
  rw [he]
  let _ : ConnectedSpace (Ioo (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num))
  exact isConnected_range hg

variable [TopologicalSpace J] [DiscreteTopology J] [Finite J] [T2Space X]

/-- Every geometric open edge has exactly one connected lift per color.
This also applies to any connected subinterval of that edge. -/
theorem Interiors.strip {F : J → C(Disk,X)} (h : Interiors F)
    {s : Skeleton V E X} (e : E)
    (hs : ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r))
    {T : Set Segment} (ht : IsConnected T) (hi : T ⊆ innerSeg) :
    IsConnected (fillAll F ⁻¹' (s.edge e '' T)) := by
  refine connected_lift (fillAll_cont F).isClosedMap
    (ht.image _ (s.edge e).continuous.continuousOn) ?_
  rintro _ ⟨r,hr,rfl⟩
  exact h.connected (hs r (hi hr))

theorem Interiors.unique_face {F : J → C(Disk,X)} (h : Interiors F)
    {s : Skeleton V E X} (e : E)
    (hs : ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r)) :
    ∃! i, ∃ z, F i z ∈ s.edge e '' innerSeg := by
  have hh := h.strip (s := s) e hs inner_connected Subset.rfl
  obtain ⟨⟨i,z⟩,hz⟩ := hh.1
  refine ⟨i,⟨z,hz⟩,?_⟩
  rintro j ⟨w,hw⟩
  exact hh.2.constant continuous_fst.continuousOn (x := (j,w)) hw hz

end UniqueShortestPaths.Surface

end
/-! Identify the connected components without postulating any subdivision.
E may contain parallel edges and loops. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical
variable {V E X J : Type*} [TopologicalSpace X]

namespace Skeleton
variable (s : Skeleton V E X)

def ordinary : Set X := ⋃ e, s.edge e '' innerSeg

theorem sole {e d : E} {x : X} (he : x ∈ s.edge e '' innerSeg)
    (hd : x ∈ range (s.edge d)) : e = d := by
  obtain ⟨z,hz,rfl⟩ := he
  obtain ⟨w,hw⟩ := hd
  obtain ⟨t,r,rfl⟩ := signed_full w
  rcases r.property.1.eq_or_lt with h|h
  · have h0 : r = 0 := Subtype.ext h.symm
    subst r
    exact (s.away _ _ hz _ (hw.symm.trans (s.bound d t))).elim
  exact s.distinct e d _ _ hz ((inner_signed t r).mpr h) hw.symm

variable [Finite E] [T2Space X]
theorem stays {S : Set X} (hs : IsPreconnected S) (ho : S ⊆ s.ordinary)
    {e : E} {x : X} (hx : x ∈ S) (he : x ∈ s.edge e '' innerSeg) :
    S ⊆ s.edge e '' innerSeg := by
  let B := ⋃ d ∈ ({e}ᶜ : Set E), range (s.edge d)
  have hb : IsClosed B := (toFinite _).isClosed_biUnion fun d _ =>
    (isCompact_range (s.edge d).continuous).isClosed
  have cov : S ⊆ range (s.edge e) ∪ B := by
    intro y hy
    obtain ⟨d,hd⟩ := mem_iUnion.mp (ho hy)
    by_cases h : d = e
    · subst d; exact .inl (image_subset_range _ _ hd)
    exact .inr (mem_biUnion (show d ∈ ({e}ᶜ : Set E) from h) (image_subset_range _ _ hd))
  intro y hy
  obtain ⟨d,hd⟩ := mem_iUnion.mp (ho hy)
  by_cases h : d = e
  · subst d; exact hd
  obtain ⟨z,hz,hze,hzb⟩ := isPreconnected_closed_iff.mp hs _ _
    (isCompact_range (s.edge e).continuous).isClosed hb cov
    ⟨x,hx,image_subset_range _ _ he⟩
    ⟨y,hy,mem_biUnion (show d ∈ ({e}ᶜ : Set E) from h) (image_subset_range _ _ hd)⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp (ho hz)
  obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp hzb
  exact (hb ((s.sole ha hb').symm.trans (s.sole ha hze))).elim

end Skeleton

variable [TopologicalSpace J] [DiscreteTopology J] [Finite J] [T2Space X] [Finite E]
variable {F : J → C(Disk,X)} {s : Skeleton V E X}

theorem Interiors.component (h : Interiors F)
    (hs : ∀ e, ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r))
    {a : J × Disk} {e : E} (ha : fillAll F a ∈ s.edge e '' innerSeg) :
    connectedComponentIn (fillAll F ⁻¹' s.ordinary) a =
      fillAll F ⁻¹' (s.edge e '' innerSeg) := by
  let T := fillAll F ⁻¹' s.ordinary
  have ht : fillAll F ⁻¹' (s.edge e '' innerSeg) ⊆ T :=
    preimage_mono (subset_iUnion (fun d => s.edge d '' innerSeg) e)
  refine Subset.antisymm ?_
    ((h.strip (s := s) e (hs e) inner_connected Subset.rfl).2.subset_connectedComponentIn ha ht)
  have hc : IsPreconnected (connectedComponentIn T a) := isPreconnected_connectedComponentIn
  exact image_subset_iff.mp (s.stays (hc.image _ (fillAll_cont F).continuousOn)
    (image_subset_iff.mpr (connectedComponentIn_subset T a))
    (mem_image_of_mem _ (mem_connectedComponentIn (ht ha))) ha)

/-- The source boundary with all visits to vertices removed.
There is no upper bound on the size of a vertex fiber. -/
def punctured (s : Skeleton V E X) (F : J → C(Disk,X)) :=
  {a : J × Disk | ‖a.2.val‖ = 1 ∧ fillAll F a ∉ range s.vertex}

/-- Only the ordinary CW attaching and disjointness properties enter here. -/
def Attaches (s : Skeleton V E X) (F : J → C(Disk,X)) :=
  (∀ i z, ‖(z : Disk).val‖ = 1 → F i z ∈ range s.vertex ∪ s.ordinary) ∧
    ∀ i z, insideOf F i z ∉ s.ordinary

omit [TopologicalSpace J] [DiscreteTopology J] [Finite J] [T2Space X] [Finite E] in
theorem Attaches.rim (ha : Attaches s F) : punctured s F = fillAll F ⁻¹' s.ordinary := by
  ext a
  obtain ⟨i,z⟩ := a
  constructor
  · exact fun h => (ha.1 i z h.1).resolve_left h.2
  intro h
  have hl : ‖z.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
  refine ⟨hl.eq_or_lt.resolve_right fun k => ha.2 i
    ⟨z.val,by rw [Metric.mem_ball,dist_zero_right]; exact k⟩ h,?_⟩
  obtain ⟨d,u,hu,he⟩ := mem_iUnion.mp (show fillAll F (i,z) ∈ s.ordinary from h)
  rintro ⟨v,hv⟩
  exact s.away d _ hu v (he.trans hv.symm)

theorem traversals (h : Interiors F) (ha : Attaches s F)
    (hs : ∀ e, ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r)) :
    (∀ a ∈ punctured s F, ∃! e, connectedComponentIn (punctured s F) a =
      fillAll F ⁻¹' (s.edge e '' innerSeg)) ∧
    (∀ e, ∃ a ∈ punctured s F, fillAll F '' connectedComponentIn (punctured s F) a =
      s.edge e '' innerSeg) := by
  rw [ha.rim]
  constructor
  · intro a hmem
    obtain ⟨e,he⟩ := mem_iUnion.mp (show fillAll F a ∈ s.ordinary from hmem)
    refine ⟨e,h.component (s := s) hs he,fun d hd => ?_⟩
    have hm := mem_connectedComponentIn hmem
    rw [hd] at hm
    exact s.sole hm (image_subset_range _ _ he)
  intro e
  obtain ⟨a,ha⟩ := (h.strip (s := s) e (hs e) inner_connected Subset.rfl).1
  refine ⟨a,mem_iUnion.mpr ⟨e,ha⟩,?_⟩
  rw [h.component (s := s) hs ha]
  apply image_preimage_eq_of_subset
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨b,hb⟩ := (h.connected (hs e r hr)).1
  exact ⟨b,hb⟩

end UniqueShortestPaths.Surface

end

/-! The weak topology on the one-skeleton, a closed subcomplex of
a CW decomposition, suffices for both finiteness statements. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical unitInterval
variable {V E X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem compact_discrete_family {A : Type*} (f : A → X) (hi : Function.Injective f)
    (hc : ∀ C ⊆ range f, IsClosed C) : Finite A := by
  have hd : IsDiscrete (range f) := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun C hC => ⟨C,hc C hC,inter_eq_left.mpr hC⟩
  have hr := (hc _ Subset.rfl).isCompact.finite hd
  let _ := hr.fintype
  exact Finite.of_injective (fun i => (⟨f i,mem_range_self _⟩ : range f))
    fun i j e => hi (congrArg Subtype.val e)

namespace Skeleton
variable (s : Skeleton V E X)

def Weak := ∀ C ⊆ range s.vertex ∪ s.ordinary,
  (∀ e, IsClosed (s.edge e ⁻¹' C)) → IsClosed C

theorem weak_finite (hw : s.Weak) : Finite V ∧ Finite E := by
  have hm : signed false 1 ∈ innerSeg := (inner_signed _ _).mpr zero_lt_one
  constructor
  · apply compact_discrete_family _ s.injective
    intro C hC
    apply hw C (fun _ h => .inl (hC h))
    intro e
    have he : s.edge e ⁻¹' C ⊆ range (fun t : Bool => signed t 0) := by
      intro x hx
      obtain ⟨t,r,rfl⟩ := signed_full x
      obtain ⟨v,hv⟩ := hC hx
      rcases r.property.1.eq_or_lt with hr|hr
      · obtain rfl : r = 0 := Subtype.ext hr.symm
        exact ⟨t,rfl⟩
      exact (s.away e _ ((inner_signed _ _).mpr hr) v hv.symm).elim
    exact ((finite_range _).subset he).isClosed
  apply compact_discrete_family s.mark (fun e d h => s.distinct _ _ _ _ hm hm h)
  intro C hC
  refine hw C ?_ ?_
  · intro x hx
    obtain ⟨e,rfl⟩ := hC hx
    exact .inr (mem_iUnion.mpr ⟨e,_,hm,rfl⟩)
  intro e
  have he : s.edge e ⁻¹' C ⊆ {signed false 1} := by
    intro x hx
    obtain ⟨d,hd⟩ := hC hx
    have heq : d = e := s.sole (x := s.mark d) ⟨_,hm,rfl⟩ ⟨x,hd.symm⟩
    subst d
    obtain ⟨t,r,rfl⟩ := signed_full x
    rcases r.property.1.eq_or_lt with hr|hr
    · obtain rfl : r = 0 := Subtype.ext hr.symm
      exact (s.away e _ hm _ (hd.trans (s.bound _ _))).elim
    have hh : (⟨signed false 1,hm⟩ : innerSeg) = ⟨signed t r,(inner_signed _ _).mpr hr⟩ :=
      (s.interval e).injective hd
    exact (congrArg Subtype.val hh).symm
  exact ((finite_singleton _).subset he).isClosed

end Skeleton
end UniqueShortestPaths.Surface

end
/-! Cut the attaching circle at a lift of a vertex. Use a continuous
angle on its complement, independently of the parametrization. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical Real unitInterval
variable {V E J X : Type*} [TopologicalSpace X] [TopologicalSpace J] [DiscreteTopology J]
  [Finite J] [T2Space X] {s : Skeleton V E X} {F : J → C(Disk,X)}

theorem cut_point (h : Interiors F) (ha : Attaches s F) (e : E)
    (hs : ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r)) (t : Bool) :
    ∃ i z, ‖(z : Disk).val‖ = 1 ∧ F i z = s.vertex (s.pole e t) ∧
      ∀ a ∈ fillAll F ⁻¹' (s.edge e '' innerSeg), (a : J × Disk).1 = i := by
  obtain ⟨i,_,hu⟩ := h.unique_face (s := s) e hs
  let S := {z : Disk | ‖z.val‖ = 1}
  have hclosed : IsClosed S := isClosed_eq continuous_subtype_val.norm continuous_const
  let g := fun r => s.edge e (signed t r)
  have hg : Continuous g := (s.edge _).continuous.comp
    (splitSeg.continuous.comp (continuous_const.prodMk continuous_id))
  have hz : (0 : I) ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have sub : Ioo (0 : I) 1 ⊆ g ⁻¹' (F i '' S) := by
    intro r hr
    have hi := (inner_signed t r).mpr hr.1
    obtain ⟨⟨j,z⟩,he⟩ := (h.connected (hs _ hi)).1
    have hm : F j z ∈ s.edge e '' innerSeg := ⟨_,hi,(show F j z = g r from he).symm⟩
    have hej : j = i := hu j ⟨z,hm⟩
    subst i
    have hb : (j,z) ∈ punctured s F := by rw [ha.rim]; exact mem_iUnion.mpr ⟨e,hm⟩
    exact ⟨z,hb.1,he⟩
  have h0 : g 0 ∈ F i '' S := closure_minimal sub
    (((F i).continuous.isClosedMap S hclosed).preimage hg) hz
  obtain ⟨z,hz,he⟩ := h0
  exact ⟨i,z,hz,he.trans (s.bound _ _),fun a hm => hu _ ⟨a.2,hm⟩⟩

def cutAngle (z : Disk) (a : J × Disk) := Complex.arg (-(a.2.val / z.val))

theorem slit {w : ℂ} (hn : ‖w‖ = 1) (hne : w ≠ -1) : w ∈ Complex.slitPlane := by
  by_contra h
  have hi : w.im = 0 := by_contra fun hh => h (.inr hh)
  have hr : w.re ≤ 0 := le_of_not_gt fun hh => h (.inl hh)
  have he : (w.re : ℂ) = w := Complex.ext rfl (by simp [hi])
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hr] at hn
  exact hne (he.symm.trans (by rw [show w.re = -1 by linarith]; simp))

omit [DiscreteTopology J] [Finite J] [T2Space X] in
theorem cut_coord (ha : Attaches s F) {e : E} {z : Disk} (hz : ‖z.val‖ = 1)
    {i : J} (hi : F i z ∈ range s.vertex)
    (hu : ∀ a ∈ fillAll F ⁻¹' (s.edge e '' innerSeg), (a : J × Disk).1 = i) :
    ContinuousOn (cutAngle (J := J) z) (fillAll F ⁻¹' (s.edge e '' innerSeg)) ∧
      InjOn (cutAngle (J := J) z) (fillAll F ⁻¹' (s.edge e '' innerSeg)) := by
  let T := fillAll F ⁻¹' (s.edge e '' innerSeg)
  let f (a : J × Disk) := -(a.2.val / z.val)
  have hn : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hf : Continuous f := ((continuous_subtype_val.comp continuous_snd).div_const _).neg
  have ht (a) (h : a ∈ T) : a ∈ punctured s F := by
    rw [ha.rim]; exact mem_iUnion.mpr ⟨e,h⟩
  have h1 (a) (h : a ∈ T) : ‖f a‖ = 1 := by
    simp [f,hz,(ht a h).1]
  constructor
  · refine Complex.continuousOn_arg.comp hf.continuousOn (fun a h => slit (h1 a h) ?_)
    intro he
    have h' : a.2 = z := Subtype.ext ((div_eq_one_iff_eq hn).mp (neg_inj.mp he))
    apply (ht a h).2
    unfold fillAll
    rwa [hu a h,h']
  intro a h b k he
  have hh : f a = f b := by
    have eq := congrArg Circle.exp he
    change Circle.exp (f a).arg = Circle.exp (f b).arg at eq
    let c (x) (hx : x ∈ T) : Circle := ⟨f x,by change f x ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using h1 x hx⟩
    exact congrArg Subtype.val ((Circle.exp_arg (c a h)).symm.trans
      (eq.trans (Circle.exp_arg (c b k))))
  exact Prod.ext ((hu a h).trans (hu b k).symm)
    (Subtype.ext (mul_right_cancel₀ hn ((div_eq_div_iff hn hn).mp (neg_inj.mp hh))))

end UniqueShortestPaths.Surface

end
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical unitInterval Interval
variable {V E J X : Type*} [TopologicalSpace X] [TopologicalSpace J] [DiscreteTopology J]
  [Finite J] [T2Space X] {s : Skeleton V E X} {F : J → C(Disk,X)}

theorem no_turn (h : Interiors F) (e : E)
    (hs : ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r))
    (θ : J × Disk → ℝ)
    (hc : ContinuousOn θ (fillAll F ⁻¹' (s.edge e '' innerSeg)))
    (hi : InjOn θ (fillAll F ⁻¹' (s.edge e '' innerSeg)))
    {x y z : J × Disk} {p q r : Segment} (hp : p ∈ innerSeg)
    (hq : q ∈ innerSeg) (hr : r ∈ innerSeg)
    (hx : fillAll F x = s.edge e p) (hy : fillAll F y = s.edge e q)
    (hz : fillAll F z = s.edge e r) (h1 : θ x ≤ θ y) (h2 : θ y ≤ θ z) :
    q ∈ uIcc p r := by
  let _ : Fact ((-1:ℝ) ≤ 1) := ⟨by norm_num⟩
  have sub := inner_connected.2.ordConnected.uIcc_subset hp hr
  let T := fillAll F ⁻¹' (s.edge e '' uIcc p r)
  have ht : T ⊆ fillAll F ⁻¹' (s.edge e '' innerSeg) := preimage_mono (image_mono sub)
  have hk : IsConnected T := h.strip (s := s) e hs
    ⟨⟨p,left_mem_uIcc⟩,isPreconnected_uIcc (α := Segment)⟩ sub
  have ho := (hk.2.image θ (hc.mono ht)).ordConnected
  have hm : θ y ∈ θ '' T := ho.out
    (mem_image_of_mem θ (show x ∈ T from ⟨p,left_mem_uIcc,hx.symm⟩))
    (mem_image_of_mem θ (show z ∈ T from ⟨r,right_mem_uIcc,hz.symm⟩)) ⟨h1,h2⟩
  obtain ⟨a,ha,hea⟩ := hm
  have he := hi (ht ha) (show y ∈ fillAll F ⁻¹' (s.edge e '' innerSeg)
    from ⟨q,hq,hy.symm⟩) hea
  subst a
  obtain ⟨b,hb,eb⟩ := ha
  have hh : (⟨b,sub hb⟩ : innerSeg) = ⟨q,hq⟩ :=
    (s.interval e).injective (eb.trans hy)
  exact (show b = q from congrArg Subtype.val hh) ▸ hb

/-- The entire edge is read monotonically in an actual angular coordinate.
The angle domain is an interval. There may be whole intervals at one value. -/
theorem angular_traversal (h : Interiors F) (ha : Attaches s F) (e : E)
    (hs : ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r))
    (i : J) (z : Disk) (hz : ‖z.val‖ = 1) (hvertex : F i z ∈ range s.vertex)
    (hu : ∀ a ∈ fillAll F ⁻¹' (s.edge e '' innerSeg), (a : J × Disk).1 = i) :
    ∃ (U : Set ℝ) (f : U → Segment),
      IsConnected U ∧ (Monotone f ∨ Antitone f) ∧
      range f = innerSeg ∧
      (∀ a ∈ fillAll F ⁻¹' (s.edge e '' innerSeg),
        ∃ t : U, t.val = cutAngle z a ∧ s.edge e (f t) = fillAll F a) ∧
      U = cutAngle z '' (fillAll F ⁻¹' (s.edge e '' innerSeg)) := by
  obtain ⟨hc,hi⟩ := cut_coord (s := s) (e := e) ha hz (i := i) hvertex hu
  let T := fillAll F ⁻¹' (s.edge e '' innerSeg)
  let θ := cutAngle (J := J) z
  let U := θ '' T
  have ex (t : U) : ∃ a r, a ∈ T ∧ θ a = t.val ∧ r ∈ innerSeg ∧ fillAll F a = s.edge e r := by
    obtain ⟨a,ha,hθ⟩ := t.property
    obtain ⟨r,hr,hf⟩ := (show fillAll F a ∈ s.edge e '' innerSeg from ha)
    exact ⟨a,r,ha,hθ,hr,hf.symm⟩
  choose a f hm ht hf hg using ex
  have fact (b : J × Disk) (hb : b ∈ T) :
      ∃ t : U, t.val = θ b ∧ s.edge e (f t) = fillAll F b := by
    let t : U := ⟨θ b,mem_image_of_mem θ hb⟩
    exact ⟨t,rfl,(hg t).symm.trans (congrArg (fillAll F) (hi (hm t) hb (ht t)))⟩
  refine ⟨U,f,(h.strip (s := s) e hs inner_connected Subset.rfl).image θ hc,
    ?_,?_,fact,rfl⟩
  · by_contra! hn
    obtain ⟨i,j,k,hij,hjk,hbad⟩ := not_monotone_not_antitone_iff_exists_le_le.mp hn
    have hx := no_turn (s := s) h e hs θ hc hi (hf i) (hf j) (hf k)
      (hg i) (hg j) (hg k) (by rw [ht,ht];exact hij) (by rw [ht,ht];exact hjk)
    rcases hbad with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact (max_lt h₁ h₂).not_ge hx.2
    exact (lt_min h₁ h₂).not_ge hx.1
  refine Subset.antisymm (range_subset_iff.mpr hf) ?_
  intro r hr
  obtain ⟨b,hb⟩ := (h.connected (hs r hr)).1
  obtain ⟨t,_,he⟩ := fact b ⟨r,hr,(show fillAll F b = s.edge e r from hb).symm⟩
  have htr : (⟨f t,hf t⟩ : innerSeg) = ⟨r,hr⟩ := (s.interval e).injective (he.trans hb)
  exact ⟨t,congrArg Subtype.val htr⟩
end UniqueShortestPaths.Surface

end

/-! A monotone parametrization onto an open interval extends uniquely
at the two ends. The attaching map may still collapse subintervals. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
open scoped Classical

variable {B : Type*} [LinearOrder B] [DenselyOrdered B] [TopologicalSpace B] [OrderTopology B]
  {U : Set ℝ} {l r : B} {f : U → B}

theorem extend_increasing (hc : IsConnected U) (hb : BddBelow U) (ha : BddAbove U)
    (h : Monotone f) (hf : range f = Ioo l r) (hl : ∀ x, l ≤ x) (hr : ∀ x, x ≤ r) :
    U = Ioo (sInf U) (sSup U) ∧ sInf U < sSup U ∧
    ∃ g : C(ℝ,B), Monotone g ∧ g (sInf U) = l ∧ g (sSup U) = r ∧
      ∀ t : U, g t.val = f t := by
  have hm (x : U) : f x ∈ Ioo l r := hf ▸ mem_range_self x
  have between (x : U) : x.val ∈ Ioo (sInf U) (sSup U) := by
    obtain ⟨a,ha₁,ha₂⟩ := exists_between (hm x).1
    obtain ⟨b,hb₁,hb₂⟩ := exists_between (hm x).2
    obtain ⟨i,rfl⟩ := show a ∈ range f from hf.symm ▸
      (show a ∈ Ioo l r from ⟨ha₁,ha₂.trans (hm x).2⟩)
    obtain ⟨j,rfl⟩ := show b ∈ range f from hf.symm ▸
      (show b ∈ Ioo l r from ⟨(hm x).1.trans hb₁,hb₂⟩)
    exact ⟨(csInf_le hb i.property).trans_lt (show i < x from h.reflect_lt ha₂),
      (show x.val < j.val from h.reflect_lt hb₁).trans_le (le_csSup ha j.property)⟩
  obtain ⟨u,hu⟩ := hc.nonempty
  have hne := lt_trans (between ⟨u,hu⟩).1 (between ⟨u,hu⟩).2
  have he : U = Ioo (sInf U) (sSup U) := Subset.antisymm (fun t ht => between ⟨t,ht⟩)
    (hc.Ioo_csInf_csSup_subset hb ha)
  let g (t : ℝ) := if ht : t ∈ U then f ⟨t,ht⟩ else if t ≤ sInf U then l else r
  have gl (t : ℝ) (ht : t ≤ sInf U) : g t = l := by
    have hn : t ∉ U := fun k => ht.not_gt (between ⟨t,k⟩).1
    simp [g,hn,ht]
  have gr (t : ℝ) (ht : sSup U ≤ t) : g t = r := by
    have hn : t ∉ U := fun k => ht.not_gt (between ⟨t,k⟩).2
    simp [g,hn,not_le.mpr (hne.trans_le ht)]
  have gg (t : U) : g t.val = f t := by simp [g,t.property]
  have hg : Monotone g := by
    intro x y hxy
    rcases le_or_gt x (sInf U) with hx|hx
    · rw [gl x hx]; exact hl _
    rcases le_or_gt (sSup U) y with hy|hy
    · rw [gr y hy]; exact hr _
    have hx' : x ∈ U := (hc.Ioo_csInf_csSup_subset hb ha) ⟨hx,hxy.trans_lt hy⟩
    have hy' : y ∈ U := (hc.Ioo_csInf_csSup_subset hb ha) ⟨hx.trans_le hxy,hy⟩
    exact (gg ⟨x,hx'⟩).trans_le ((h (show (⟨x,hx'⟩ : U) ≤ ⟨y,hy'⟩ from hxy)).trans_eq
      (gg ⟨y,hy'⟩).symm)
  have hs : Function.Surjective g := by
    intro x
    rcases (hl x).eq_or_lt with h|h
    · exact ⟨_,(gl _ le_rfl).trans h⟩
    rcases (hr x).eq_or_lt with k|k
    · exact ⟨_,(gr _ le_rfl).trans k.symm⟩
    obtain ⟨t,rfl⟩ := (show x ∈ range f by rw [hf]; exact ⟨h,k⟩)
    exact ⟨_,gg t⟩
  exact ⟨he,hne,⟨g,hg.continuous_of_surjective hs⟩,hg,gl _ le_rfl,gr _ le_rfl,gg⟩

open Pairing
theorem extend_segment {f : U → Segment} (hc : IsConnected U)
    (hb : BddBelow U) (ha : BddAbove U)
    (h : Monotone f ∨ Antitone f) (hf : range f = innerSeg) :
    U = Ioo (sInf U) (sSup U) ∧ sInf U < sSup U ∧
    ∃ (g : C(ℝ,Segment)) (t : Bool), (Monotone g ∨ Antitone g) ∧
      g (sInf U) = signed t 0 ∧ g (sSup U) = signed (!t) 0 ∧
      ∀ u : U, g u.val = f u := by
  let a := signed false 0
  let b := signed true 0
  have al : a.val = -1 := by simp [a,signed]
  have bl : b.val = 1 := by simp [b,signed]
  have ha' (x : Segment) : a ≤ x := show a.val ≤ x.val from al.trans_le x.property.1
  have hb' (x : Segment) : x ≤ b := show x.val ≤ b.val from x.property.2.trans_eq bl.symm
  have hs : innerSeg = Ioo a b := by
    ext x
    change _ ↔ (a.val < x.val ∧ x.val < b.val)
    rw [al,bl]
    rfl
  rw [hs] at hf
  rcases h with h|h
  · obtain ⟨he,hn,g,hg,h1,h2,h3⟩ := extend_increasing hc hb ha h hf ha' hb'
    exact ⟨he,hn,g,false,.inl hg,h1,h2,h3⟩
  have hh : range (fun x => OrderDual.toDual (f x)) = Ioo (OrderDual.toDual b) (OrderDual.toDual a) := by
    ext x
    exact (Set.ext_iff.mp hf (OrderDual.ofDual x)).trans and_comm
  obtain ⟨he,hn,g,hg,h1,h2,h3⟩ := extend_increasing (B := Segmentᵒᵈ) hc hb ha
    (f := fun x => OrderDual.toDual (f x)) h hh hb' ha'
  exact ⟨he,hn,⟨fun x => g x,g.continuous⟩,true,.inr hg,h1,h2,h3⟩
end UniqueShortestPaths.Surface

end
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical Real unitInterval
variable {V E J X : Type*} [TopologicalSpace X] [TopologicalSpace J] [DiscreteTopology J]
  [Finite J] [T2Space X] {s : Skeleton V E X} {F : J → C(Disk,X)}

def pointAt (z : Disk) (hz : ‖z.val‖ = 1) : C(ℝ,Disk) where
  toFun t := ⟨-(Circle.exp t).val * z.val,by simp [Metric.mem_closedBall,hz]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

omit [TopologicalSpace J] [DiscreteTopology J] [Finite J] in
theorem pointAt_cut {z : Disk} (hz : ‖z.val‖ = 1) (a : J × Disk) (ha : ‖a.2.val‖ = 1) :
    pointAt z hz (cutAngle z a) = a.2 := by
  let c : Circle := ⟨-(a.2.val / z.val), by change -(a.2.val / z.val) ∈ Metric.sphere (0:ℂ) 1; simp [hz,ha]⟩
  have he : Circle.exp (cutAngle z a) = c := Circle.exp_arg c
  have hn : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  apply Subtype.ext
  change -(Circle.exp (cutAngle z a)).val * z.val = _
  rw [he]
  exact (congrArg (fun x => x * z.val) (neg_neg _)).trans (div_mul_cancel₀ _ hn)

/-- An oriented angular parametrization per edge, with the orientation
here chosen independently on each source circle. The endpoint labels
are obtained by continuity, including the case of a loop. -/
theorem closed_traversal (h : Interiors F) (ha : Attaches s F) (e : E)
    (hs : ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r))
    (i : J) (z : Disk) (hz : ‖z.val‖ = 1) (hvertex : F i z ∈ range s.vertex)
    (hu : ∀ a ∈ fillAll F ⁻¹' (s.edge e '' innerSeg), (a : J × Disk).1 = i) :
    ∃ (a b : ℝ) (g : C(ℝ,Segment)) (t : Bool),
      -π ≤ a ∧ a < b ∧ b ≤ π ∧ (Monotone g ∨ Antitone g) ∧
      g a = signed t 0 ∧ g b = signed (!t) 0 ∧
      F i (pointAt z hz a) = s.vertex (s.pole e t) ∧
      F i (pointAt z hz b) = s.vertex (s.pole e (!t)) ∧
      (∀ u ∈ Icc a b, F i (pointAt z hz u) = s.edge e (g u)) ∧
      (fun u => (i,pointAt z hz u)) '' Ioo a b = fillAll F ⁻¹' (s.edge e '' innerSeg) := by
  obtain ⟨U,f,hU,hm,hf,hfac,hT⟩ := angular_traversal (s := s) h ha e hs i z hz hvertex hu
  let T := fillAll F ⁻¹' (s.edge e '' innerSeg)
  have θ (p : J × Disk) (hp : p ∈ T) : (i,pointAt z hz (cutAngle z p)) = p := by
    have hb : p ∈ punctured s F := by rw [ha.rim]; exact mem_iUnion.mpr ⟨e,hp⟩
    exact Prod.ext (hu p hp).symm (pointAt_cut hz p hb.1)
  have lo : -π ∈ lowerBounds U := by
    rw [hT]; rintro _ ⟨p,_,rfl⟩; exact (Complex.neg_pi_lt_arg _).le
  have up : π ∈ upperBounds U := by
    rw [hT]; rintro _ ⟨p,_,rfl⟩; exact Complex.arg_le_pi _
  obtain ⟨he,hn,g,t,hm',hg₀,hg₁,hg⟩ :=
    extend_segment hU ⟨_,lo⟩ ⟨_,up⟩ hm hf
  have him : (fun u => (i,pointAt z hz u)) '' U = T := by
    rw [hT]
    ext p
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      change (i,pointAt z hz (cutAngle z q)) ∈ T
      rw [θ q hq]; exact hq
    intro hp
    exact ⟨_,mem_image_of_mem _ hp,θ p hp⟩
  have hv (u : ℝ) (hu : u ∈ Icc (sInf U) (sSup U)) :
      F i (pointAt z hz u) = s.edge e (g u) := by
    have hd : closure U = Icc (sInf U) (sSup U) := by
      conv => lhs; rw [he,closure_Ioo hn.ne]
    rw [← hd] at hu
    refine closure_minimal ?_ (isClosed_eq ((F i).continuous.comp (pointAt z hz).continuous)
      ((s.edge e).continuous.comp g.continuous)) hu
    intro v hv
    obtain ⟨p,hp,ep⟩ := (show v ∈ cutAngle z '' T from hT ▸ hv)
    have hv' := θ p hp
    rw [ep] at hv'
    change fillAll F (i,pointAt z hz v) = s.edge e (g v)
    rw [hv',hg ⟨v,hv⟩]
    obtain ⟨w,hw,hw'⟩ := hfac p hp
    rw [show (⟨v,hv⟩ : U) = w from Subtype.ext (ep.symm.trans hw.symm),hw']
  refine ⟨_,_,g,t,le_csInf hU.1 lo,hn,csSup_le hU.1 up,hm',hg₀,hg₁,?_,?_,hv,?_⟩
  · rw [hv _ (left_mem_Icc.mpr hn.le),hg₀,s.bound]
  · rw [hv _ (right_mem_Icc.mpr hn.le),hg₁,s.bound]
  rw [← he]
  exact him

end UniqueShortestPaths.Surface

end

/-! Sort the angular intervals on one attaching circle. A gap between
traversals can be an entire interval over a vertex. It still contributes
just one vertex visit. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Polar
open scoped Real Classical
variable {D X V : Type*} [TopologicalSpace X]

structure ArcFamily (D : Type*) (γ : C(ℝ,X)) (v : V → X) where
  a : D → ℝ
  b : D → ℝ
  lower : ∀ d, -π ≤ a d
  lt : ∀ d, a d < b d
  upper : ∀ d, b d ≤ π
  separate : ∀ d e x, x ∈ Ioo (a d) (b d) → x ∈ Ioo (a e) (b e) → d = e
  outside : ∀ x ∈ Icc (-π) π, (∀ d, x ∉ Ioo (a d) (b d)) → γ x ∈ range v
  closed : γ (-π) = γ π

namespace ArcFamily
variable {γ : C(ℝ,X)} {v : V → X} (A : ArcFamily D γ v)

theorem disjoint {d e : D} (hle : A.a d ≤ A.a e) (hne : d ≠ e) :
    A.b d ≤ A.a e := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min h (A.lt e))
  exact hne (A.separate d e x ⟨hle.trans_lt hx,(lt_min_iff.mp hx').1⟩
    ⟨hx,(lt_min_iff.mp hx').2⟩)

theorem inj : Function.Injective A.a := by
  intro d e he
  by_contra h
  exact (A.lt d).not_ge ((A.disjoint he.le h).trans he.ge)

theorem sort [Fintype D] : ∃ k : Fin (Fintype.card D) ≃ D, StrictMono (A.a ∘ k) := by
  let _ := LinearOrder.lift' A.a A.inj
  let k := Fintype.orderIsoFinOfCardEq D rfl
  exact ⟨k.toEquiv,fun _ _ h => k.strictMono h⟩

variable [Finite V] [T2Space X]

theorem gap {x y : ℝ} (hx : -π ≤ x) (hy : y ≤ π) (hxy : x ≤ y)
    (h : ∀ d, A.b d ≤ x ∨ y ≤ A.a d) : γ x = γ y := by
  apply isPreconnected_Icc.constant_of_mapsTo (finite_range v).isDiscrete
    γ.continuous.continuousOn _ (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  intro t ht
  refine A.outside t ⟨hx.trans ht.1,ht.2.trans hy⟩ ?_
  intro d hd
  rcases h d with h|h
  · exact hd.2.not_ge (h.trans ht.1)
  exact hd.1.not_ge (ht.2.trans h)

theorem cycle {n : ℕ} [NeZero n] (k : Fin n ≃ D) (hs : StrictMono (A.a ∘ k))
    (i : Fin n) : γ (A.b (k i)) = γ (A.a (k (advance i))) := by
  have inOrder {i j : Fin n} (h : i < j) : A.b (k i) ≤ A.a (k j) :=
    A.disjoint (hs h).le (k.injective.ne h.ne)
  have hb (i) := (A.lower (k i)).trans (A.lt (k i)).le
  have ha (i) := (A.lt (k i)).le.trans (A.upper (k i))
  unfold advance
  split
  next hn =>
    let j : Fin n := ⟨i.val+1,hn⟩
    refine A.gap (hb i) (ha j) (inOrder (show i < j by exact Nat.lt_succ_self _)) ?_
    intro d
    obtain ⟨u,rfl⟩ := k.surjective d
    rcases lt_trichotomy u i with h|h|h
    · exact .inl ((inOrder h).trans (A.lt _).le)
    · exact .inl (by rw [h])
    exact .inr (hs.monotone (show j ≤ u from h))
  next hn =>
    have hr : γ (A.b (k i)) = γ π := by
      refine A.gap (hb i) le_rfl (A.upper _) ?_
      intro d
      obtain ⟨u,rfl⟩ := k.surjective d
      have hu : u ≤ i := by omega
      rcases hu.eq_or_lt with h|h
      · exact .inl (by rw [h])
      exact .inl ((inOrder h).trans (A.lt _).le)
    rw [hr,← A.closed]
    refine A.gap le_rfl (ha 0) (A.lower _) ?_
    intro d
    obtain ⟨u,rfl⟩ := k.surjective d
    exact .inr (hs.monotone (Fin.zero_le _))

end ArcFamily
end UniqueShortestPaths.Surface

end

/-! Each edge occurring on a face is read exactly once. The traversal
order is constructed from the source circle, with no assumption about
fibers over vertices. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing Polar
open scoped Real Classical unitInterval
variable {J V E X : Type*} [TopologicalSpace X] [TopologicalSpace J]
  [DiscreteTopology J] [Finite J] [T2Space X]
  {s : Skeleton V E X} {F : J → C(Disk,X)}

theorem wrap (z : Disk) (hz : ‖z.val‖ = 1) : pointAt z hz (-π) = pointAt z hz π := by
  apply Subtype.ext
  simp [pointAt]

theorem window (z : Disk) (hz : ‖z.val‖ = 1) : InjOn (pointAt z hz) (Ioc (-π) π) := by
  intro r hr t ht he
  have hn : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  apply Circle.exp_injOn_Ioc (by linarith) hr ht
  apply Subtype.ext
  exact neg_inj.mp (mul_right_cancel₀ hn (congrArg Subtype.val he))

abbrev OnFace (s : Skeleton V E X) (F : J → C(Disk,X)) (i : J) :=
  {e : E // ∃ z, F i z ∈ s.edge e '' innerSeg}

theorem face_arcs (h : Interiors F) (ha : Attaches s F)
    (hs : ∀ e, ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r))
    (i : J) [Nonempty (OnFace s F i)] :
    ∃ (z : Disk) (hz : ‖z.val‖ = 1)
      (A : ArcFamily (OnFace s F i) ((F i).comp (pointAt z hz)) s.vertex)
      (g : OnFace s F i → C(ℝ,Segment)) (t : OnFace s F i → Bool),
      ∀ d, (Monotone (g d) ∨ Antitone (g d)) ∧
      g d (A.a d) = signed (t d) 0 ∧ g d (A.b d) = signed (!(t d)) 0 ∧
      (∀ u ∈ Icc (A.a d) (A.b d), F i (pointAt z hz u) = s.edge d.val (g d u)) ∧
      (fun u => (i,pointAt z hz u)) '' Ioo (A.a d) (A.b d) =
        fillAll F ⁻¹' (s.edge d.val '' innerSeg) := by
  obtain ⟨d⟩ := ‹Nonempty (OnFace s F i)›
  have unique (d : OnFace s F i) (a) (hm : a ∈ fillAll F ⁻¹' (s.edge d.val '' innerSeg)) :
      a.1 = i := (h.unique_face (s := s) _ (hs d.val)).unique ⟨a.2,hm⟩ d.property
  obtain ⟨j,z,hz,he,hu⟩ := cut_point (s := s) h ha d.val (hs _) false
  obtain ⟨x,hx⟩ := d.property
  have hji : i = j := hu (i,x) hx
  subst j
  choose a b g t hlo hlt hup hm hga hgb hstart hend map image using fun d : OnFace s F i =>
    closed_traversal (s := s) h ha d.val (hs _) i z hz ⟨_,he.symm⟩ (unique d)
  let φ := pointAt z hz
  have sep (d e) (r : ℝ) (hd : r ∈ Ioo (a d) (b d)) (he : r ∈ Ioo (a e) (b e)) :
      d = e := by
    have hit (k) (hk : r ∈ Ioo (a k) (b k)) : F i (φ r) ∈ s.edge k.val '' innerSeg := by
      change (i,φ r) ∈ fillAll F ⁻¹' (s.edge k.val '' innerSeg)
      rw [← image k]
      exact ⟨_,hk,rfl⟩
    exact Subtype.ext (s.sole (hit d hd) (image_subset_range _ _ (hit e he)))
  have off (r : ℝ) (hr : r ∈ Icc (-π) π) (hn : ∀ d, r ∉ Ioo (a d) (b d)) :
      F i (φ r) ∈ range s.vertex := by
    have hv : ‖(φ r).val‖ = 1 := by simp [φ,pointAt,hz]
    refine (ha.1 i (φ r) hv).resolve_right ?_
    intro h
    obtain ⟨e,he⟩ := mem_iUnion.mp h
    let d : OnFace s F i := ⟨e,φ r,he⟩
    have hd : (i,φ r) ∈ fillAll F ⁻¹' (s.edge d.val '' innerSeg) := he
    rw [← image d] at hd
    obtain ⟨u,hu,eq⟩ := hd
    have hl := (hlo d).trans_lt hu.1
    have hh := hu.2.trans_le (hup d)
    have hu' : u ∈ Ioc (-π) π := ⟨hl,hh.le⟩
    have heq : φ u = φ r := (Prod.mk.inj eq).2
    rcases hr.1.eq_or_lt with h|h
    · subst r
      exact hh.ne (window z hz hu' ⟨hl.trans hh,le_rfl⟩ (heq.trans (wrap z hz)))
    exact hn d (window z hz hu' ⟨h,hr.2⟩ heq ▸ hu)
  exact ⟨z,hz,⟨a,b,hlo,hlt,hup,sep,off,congrArg (F i) (wrap z hz)⟩,g,t,
    fun d => ⟨hm d,hga d,hgb d,map d,image d⟩⟩

theorem cycle_reading [Finite V] [Finite E] (h : Interiors F) (ha : Attaches s F)
    (hs : ∀ e, ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r))
    (i : J) [Nonempty (OnFace s F i)] :
    ∃ (n : ℕ) (nz : NeZero n) (k : Fin n ≃ OnFace s F i)
      (z : Disk) (hz : ‖z.val‖ = 1)
      (A : ArcFamily (OnFace s F i) ((F i).comp (pointAt z hz)) s.vertex)
      (g : OnFace s F i → C(ℝ,Segment)) (t : OnFace s F i → Bool),
      StrictMono (A.a ∘ k) ∧
      (∀ j, s.pole (k j).val (!(t (k j))) =
        s.pole (k (@advance n nz j)).val (t (k (@advance n nz j)))) ∧
      (∀ d, (Monotone (g d) ∨ Antitone (g d)) ∧
        g d (A.a d) = signed (t d) 0 ∧ g d (A.b d) = signed (!(t d)) 0 ∧
        (∀ u ∈ Icc (A.a d) (A.b d), F i (pointAt z hz u) = s.edge d.val (g d u)) ∧
        (fun u => (i,pointAt z hz u)) '' Ioo (A.a d) (A.b d) =
        fillAll F ⁻¹' (s.edge d.val '' innerSeg)) := by
  let _ := Fintype.ofFinite (OnFace s F i)
  let _ : NeZero (Fintype.card (OnFace s F i)) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨z,hz,A,g,t,H⟩ := face_arcs h ha hs i
  obtain ⟨k,hk⟩ := A.sort
  refine ⟨_,inferInstance,k,z,hz,A,g,t,hk,fun j => ?_,H⟩
  apply s.injective
  have eq := A.cycle k hk j
  change F i (pointAt z hz (A.b (k j))) =
    F i (pointAt z hz (A.a (k (advance j)))) at eq
  rw [(H _).2.2.2.1 _ (right_mem_Icc.mpr (A.lt _).le),
    (H _).2.2.2.1 _ (left_mem_Icc.mpr (A.lt _).le),
    (H _).2.2.1,(H _).2.1,s.bound,s.bound] at eq
  exact eq

end UniqueShortestPaths.Surface

end
