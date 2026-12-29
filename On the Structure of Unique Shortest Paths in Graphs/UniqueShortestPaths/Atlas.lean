import UniqueShortestPaths.NoFold

/-! Disk neighborhoods covering the entire realization, including all seams. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}
namespace Scheme
open Polar Equiv.Perm
variable (s : Scheme F) (a : Frame)

variable [Finite F] (x : F)
theorem star (y : F) (t : Tri) :
    s.put y t ∈ range (s.fan a x).interior ↔
    0 < t.val (a 0) ∧ s.Reach (around (a 0)) x y := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨k,r,u,hr,_,_,he⟩ := (s.fan a x).represent z
    obtain ⟨rfl,h⟩ := (s.put_eq (s.chamber a x k) y
      (Frame.tri (s.order a (s.chamber a x k)) r u) t).mp (he.symm.trans hz)
    have hp : 0 < (Frame.tri (s.order a (s.chamber a x k)) r u).val (a 0) := by
      rw [← s.pivot a (s.chamber a x k),Frame.at0]
      exact sub_pos.mpr hr
    refine ⟨hp,.trans _ _ _ (s.iterate_reach a x k.val) (s.mono ?_ h)⟩
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun ej => hp.ne' (ej ▸ (Finset.mem_filter.mp hj).2),Finset.mem_univ _⟩
  rintro ⟨hp,h⟩
  obtain ⟨k,rfl⟩ := s.enumerate a x h
  obtain ⟨r,u,rfl⟩ := Frame.surj (s.order a (s.chamber a x k)) t
  rw [← s.pivot a (s.chamber a x k),Frame.at0] at hp
  exact (s.fan a x).point_of k r u (sub_pos.mp hp)

theorem star_open : IsOpen (range (s.fan a x).interior) := by
  apply isClosed_compl_iff.mp
  have e : (range (s.fan a x).interior)ᶜ =
      ⋃ y, s.put y '' {t : Tri | 0 < t.val (a 0) ∧ s.Reach (around (a 0)) x y}ᶜ := by
    ext z
    constructor
    · intro h
      obtain ⟨y,t,rfl⟩ := s.cover z
      exact mem_iUnion.mpr ⟨y,t,mt (s.star a x y t).mpr h,rfl⟩
    intro h
    obtain ⟨y,t,ht,rfl⟩ := mem_iUnion.mp h
    exact mt (s.star a x y t).mp ht
  rw [e]
  apply isClosed_iUnion_of_finite
  intro y
  apply (s.put_cont y).isClosedMap
  apply IsOpen.isClosed_compl
  exact (isOpen_lt continuous_const (coord_cont _)).inter isOpen_const

theorem chartEmbedding : IsOpenEmbedding (s.fan a x).interior :=
  (s.fan a x).embedding (s.star_open a x) (s.unique a x)

local instance : Nonempty OpenDisk := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩

def chart : OpenPartialHomeomorph s.Space ℂ :=
  ((s.chartEmbedding a x).toOpenPartialHomeomorph _).symm.trans
    (IsOpenEmbedding.toOpenPartialHomeomorph (fun z : OpenDisk => z.val)
      isOpen_ball.isOpenEmbedding_subtypeVal)

theorem chart_source : (s.chart a x).source = range (s.fan a x).interior := by
  simp [chart]

theorem charts_cover (z : s.Space) : ∃ e : OpenPartialHomeomorph s.Space ℂ, z ∈ e.source := by
  obtain ⟨y,t,rfl⟩ := s.cover z
  obtain ⟨i,hi⟩ : ∃ i, 0 < t.val i := by
    by_contra! h
    have hn := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [total] at hn
    exact one_pos.not_ge hn
  refine ⟨s.chart (Equiv.swap 0 i) y,?_⟩
  rw [chart_source,star,Equiv.swap_apply_left]
  exact ⟨hi,.refl _⟩

instance surface : ChartedSpace ℂ s.Space :=
  ⟨range (fun z => (s.charts_cover z).choose),fun z => (s.charts_cover z).choose,
    fun z => (s.charts_cover z).choose_spec,fun z => ⟨z,rfl⟩⟩

end Scheme
end UniqueShortestPaths.Surface
