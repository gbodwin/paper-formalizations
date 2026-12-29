import UniqueShortestPaths.Checkerboard

/-! Two-sided coloring at a point of an open edge. Each color occupies
one local side. Connected patches of that color can be taken arbitrarily
small and capture all sufficiently near points of the color.
No assumption here counts disk preimages or face occurrences. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

def OneSide (S : Set X) (x : X) : Prop :=
  x ∈ closure S ∧ ∀ U, IsOpen U → x ∈ U →
    ∃ V K, IsOpen V ∧ x ∈ V ∧ IsPreconnected K ∧ V ∩ S ⊆ K ∧ K ⊆ U ∩ S

/-- The fiber of the closed extension of a dense open embedding cannot
split over a point approached from just one local side. -/
theorem OneSide.fiber [CompactSpace A] [T2Space A] [T2Space X]
    {f : A → X} (hc : Continuous f) {G : Set A} (hd : Dense G)
    (hinj : InjOn f G) (ho : ∀ W, IsOpen W → IsOpen (f '' (W ∩ G)))
    {x : X} (hs : OneSide (f '' G) x) : IsConnected (f ⁻¹' {x}) := by
  have hcl : IsClosedMap f := hc.isClosedMap
  have hx : x ∈ range f :=
    closure_minimal (image_subset_range _ _) (isCompact_range hc).isClosed hs.1
  refine ⟨by obtain ⟨w,hw⟩ := hx; exact ⟨w,hw⟩,isPreconnected_closed_iff.mpr ?_⟩
  rintro B C hB hC hcov ⟨a,ha,haB⟩ ⟨b,hb,hbC⟩
  by_contra hn
  have hf : IsClosed (f ⁻¹' {x}) := isClosed_singleton.preimage hc
  have hdis : Disjoint (f ⁻¹' {x} ∩ B) (f ⁻¹' {x} ∩ C) :=
    disjoint_left.mpr fun z h k => hn ⟨z,h.1,h.2,k.2⟩
  obtain ⟨L,R,hl,hr,hbl,hcr,hlr⟩ :=
    normal_separation (hf.inter hB) (hf.inter hC) hdis
  let U := (f '' (L ∪ R)ᶜ)ᶜ
  have hu : IsOpen U := (hcl _ (hl.union hr).isClosed_compl).isOpen_compl
  have hxu : x ∈ U := by
    rintro ⟨z,hz,h⟩
    have he : z ∈ f ⁻¹' {x} := h
    exact hz ((hcov he).imp (fun k => hbl ⟨he,k⟩) fun k => hcr ⟨he,k⟩)
  obtain ⟨V,K,hv,hxv,hk,hvk,hku⟩ := hs.2 U hu hxu
  have meet {W : Set A} (hw : IsOpen W) {z : A} (hz : z ∈ f ⁻¹' {x}) (hz' : z ∈ W) :
      (K ∩ f '' (W ∩ G)).Nonempty := by
    obtain ⟨w,⟨hw',hwv⟩,hwg⟩ := mem_closure_iff.mp (hd z) _ (hw.inter (hv.preimage hc))
      ⟨hz',show f z ∈ V from (show f z = x from hz).symm ▸ hxv⟩
    exact ⟨f w,hvk ⟨hwv,w,hwg,rfl⟩,w,⟨hw',hwg⟩,rfl⟩
  have hsub : K ⊆ f '' (L ∩ G) ∪ f '' (R ∩ G) := by
    intro y hy
    obtain ⟨hyu,z,hzg,rfl⟩ := hku hy
    have hz : z ∈ L ∪ R := by_contra fun h => hyu ⟨z,h,rfl⟩
    exact hz.imp (fun h => ⟨z,⟨h,hzg⟩,rfl⟩) fun h => ⟨z,⟨h,hzg⟩,rfl⟩
  obtain ⟨_,_,⟨z,hz,rfl⟩,w,hw,he⟩ := hk _ _ (ho _ hl) (ho _ hr) hsub
    (meet hl ha (hbl ⟨ha,haB⟩)) (meet hr hb (hcr ⟨hb,hbC⟩))
  obtain rfl := hinj hw.2 hz.2 he
  exact disjoint_left.mp hlr hz.1 hw.1

/-- Conversely, a sole disk preimage transports interior patches to
the geometric side. Used to check the constructed surfaces. -/
theorem OneSide.image [CompactSpace A] [T2Space X]
    {f : A → X} (hc : Continuous f) {G : Set A} {a : A} (hs : OneSide G a)
    (hu : ∀ b, f b = f a → b = a) : OneSide (f '' G) (f a) := by
  refine ⟨image_closure_subset_closure_image hc (mem_image_of_mem f hs.1),?_⟩
  intro U ho hx
  obtain ⟨V,K,hv,ha,hk,hvk,hku⟩ := hs.2 _ (ho.preimage hc) hx
  refine ⟨(f '' Vᶜ)ᶜ, f '' K,(hc.isClosedMap _ hv.isClosed_compl).isOpen_compl,
    ?_,hk.image _ hc.continuousOn,?_,?_⟩
  · rintro ⟨b,hb,he⟩
    exact hb (hu b he ▸ ha)
  · rintro _ ⟨h,⟨b,hb,rfl⟩⟩
    exact ⟨b,hvk ⟨by_contra fun k => h ⟨b,k,rfl⟩,hb⟩,rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨(hku hb).1,b,(hku hb).2,rfl⟩

end UniqueShortestPaths.Surface
