import UniqueShortestPaths.LocalSide

/-! The disjoint union of all characteristic disks of a given color.
The index topology is discrete, independently of vertex labels. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Metric
open scoped Classical
variable {J X : Type*} [TopologicalSpace J] [DiscreteTopology J] [TopologicalSpace X]

def openParts (J : Type*) : Set (J × Disk) := {p | p.2.val ∈ ball (0 : ℂ) 1}

theorem approach (z : Disk) : z.val ∈ closure (ball (0 : ℂ) 1) := by
  rw [closure_ball _ one_ne_zero]
  exact z.property

theorem disk_patches (a : J × Disk) : OneSide (openParts J) a := by
  let g := fun z : Disk => (a.1,z)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have near (U : Set (J × Disk)) (ho : IsOpen U) (ha : a ∈ U) :
      ∃ r : ℝ, 0 < r ∧ ∀ z : Disk, dist z.val a.2.val < r → g z ∈ U := by
    obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (ho.preimage hg) a.2 ha
    exact ⟨r,hr,fun _ hz => h hz⟩
  constructor
  · apply _root_.mem_closure_iff.mpr
    intro U ho ha
    obtain ⟨r,hr,h⟩ := near U ho ha
    obtain ⟨w,hw,hw'⟩ := _root_.mem_closure_iff.mp (approach a.2) _ isOpen_ball (mem_ball_self hr)
    exact ⟨g ⟨w,ball_subset_closedBall hw'⟩,h _ hw,hw'⟩
  intro U ho ha
  obtain ⟨r,hr,h⟩ := near U ho ha
  let V := {a.1} ×ˢ (Subtype.val ⁻¹' ball a.2.val r : Set Disk)
  refine ⟨V,V ∩ openParts J,(isOpen_discrete _).prod (isOpen_ball.preimage continuous_subtype_val),
    ⟨rfl,mem_ball_self hr⟩,?_,Subset.rfl,?_⟩
  · let W := ball a.2.val r ∩ ball (0 : ℂ) 1
    have convex_ball (c : ℂ) (s : ℝ) : Convex ℝ (ball c s) := by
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
    have hw : IsPreconnected W := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    let l := fun z : W => g ⟨z.val,ball_subset_closedBall z.property.2⟩
    have hl : Continuous l := hg.comp (continuous_subtype_val.subtype_mk _)
    have he : V ∩ openParts J = range l := by
      ext ⟨i,z⟩
      constructor
      · rintro ⟨⟨hi,hz⟩,hc⟩
        exact ⟨⟨z.val,hz,hc⟩,Prod.ext (Eq.symm hi) rfl⟩
      rintro ⟨w,he⟩
      rw [← he]
      exact ⟨⟨rfl,w.property.1⟩,w.property.2⟩
    rw [he]
    let _ := isPreconnected_iff_preconnectedSpace.mp hw
    exact isPreconnected_range hl
  rintro ⟨i,z⟩ ⟨⟨hi,hz⟩,hc⟩
  have he : i = a.1 := hi
  subst i
  exact ⟨h z hz,hc⟩

def fillAll (F : J → C(Disk,X)) (p : J × Disk) := F p.1 p.2

theorem fillAll_cont (F : J → C(Disk,X)) : Continuous (fillAll F) :=
  continuous_prod_of_discrete_left.mpr (fun i => (F i).continuous)

def insideOf (F : J → C(Disk,X)) (i : J) (z : OpenDisk) := F i (includeDisk z)

structure Interiors (F : J → C(Disk,X)) : Prop where
  embedded : ∀ i, IsOpenEmbedding (insideOf F i)
  separate : ∀ i j z w, insideOf F i z = insideOf F j w → i = j

variable {F : J → C(Disk,X)}

omit [TopologicalSpace J] [DiscreteTopology J] in
theorem Interiors.inj (h : Interiors F) : InjOn (fillAll F) (openParts J) := by
  rintro ⟨i,z⟩ hz ⟨j,w⟩ hw he
  have e : insideOf F i ⟨z.val,hz⟩ = insideOf F j ⟨w.val,hw⟩ := he
  obtain rfl := h.separate _ _ _ _ e
  exact Prod.ext rfl (Subtype.ext (congrArg (fun a : OpenDisk => a.val) ((h.embedded i).injective e)))

omit [DiscreteTopology J] in
theorem Interiors.opens (h : Interiors F) (W : Set (J × Disk)) (ho : IsOpen W) :
    IsOpen (fillAll F '' (W ∩ openParts J)) := by
  let g := fun (i : J) (z : OpenDisk) => (i,includeDisk z)
  have hc (i : J) : Continuous (g i) :=
    continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
  have he : fillAll F '' (W ∩ openParts J) = ⋃ i, insideOf F i '' (g i ⁻¹' W) := by
    ext x
    constructor
    · rintro ⟨⟨i,z⟩,⟨hw,hz⟩,rfl⟩
      exact mem_iUnion.mpr ⟨i,⟨z.val,hz⟩,hw,rfl⟩
    intro hx
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    exact ⟨g i z,⟨hz,z.property⟩,rfl⟩
  rw [he]
  exact isOpen_iUnion fun i => (h.embedded i).isOpenMap _ (ho.preimage (hc i))

abbrev patch (F : J → C(Disk,X)) := fillAll F '' openParts J

theorem Interiors.connected [Finite J] [T2Space X] (h : Interiors F) {x : X}
    (hs : OneSide (patch F) x) : IsConnected (fillAll F ⁻¹' {x}) :=
  hs.fiber (fillAll_cont F) (fun a => (disk_patches a).1) h.inj h.opens

end UniqueShortestPaths.Surface
