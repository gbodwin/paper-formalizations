import PublicGoods.Capped
import PublicGoods.Queries
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {L : Jet ι} {a : Vec ι}

/-- An explicit personalized-price interpretation, separate from [15].
Nonpositive expenditure is affordable. Expenditures balance at every public
profile. Each consumer maximizes utility subject to that budget. -/
def BudgetSupported (E : Economy ι) (a : Vec ι) :=
  ∃ q : Jet ι, (∀ x, ∑ i, q i x = 0) ∧ (∀ i, q i a = 0) ∧
    ∀ i x, x ∈ Box → q i x ≤ 0 → E.u x i ≤ E.u a i

theorem budget_weak [Nonempty ι] (hb : E.BudgetSupported a) : E.WeakPareto a := by
  obtain ⟨q,hq,_,ho⟩ := hb
  intro x hx hg
  have ht : ∀ i, 0 < q i x := fun i => lt_of_not_ge fun hn => (hg i).not_ge (ho i x hx hn)
  have hsum := Finset.sum_pos (s := Finset.univ) (fun i _ => ht i) Finset.univ_nonempty
  exact hsum.ne (hq x).symm

theorem budget_slope (h : E.HasJet a L) (hb : E.BudgetSupported a) {v : Vec ι}
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • v ∈ Box)
    (hc : ∀ q : Vec ι →L[ℝ] ℝ, q a = 0 → q v = 0) (i : ι) : L i v ≤ 0 := by
  obtain ⟨q,_,he,ho⟩ := hb
  apply le_of_tendsto ((h i).hasLineDerivAt v).tendsto_slope_zero_right
  filter_upwards [hv,self_mem_nhdsWithin] with t ht hp
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (show 0 < t from hp).le)
    (sub_nonpos.mpr (ho i _ ht (by simp [he,hc _ (he i)])))

theorem budget_radial (ha : a ∈ Box) (h : E.HasJet a L) (hb : E.BudgetSupported a)
    (i : ι) : 0 ≤ L i a := by
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • (-a) ∈ Box := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht hu
    simpa using segment_box ha zero_box (show 0 < t from ht).le (show t < 1 from hu).le
  simpa using budget_slope h hb hv (fun q he => by simp [he]) i

def jetImage (L : Jet ι) : Set (Vec ι) := {m | ∃ v, ∀ i, m i < L i v}

theorem jetImage_open (L : Jet ι) : IsOpen (jetImage L) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro m ⟨v,hv⟩
  refine ⟨⋂ i, {z : Vec ι | z i < L i v},fun z hz => ⟨v,mem_iInter.mp hz⟩,?_,mem_iInter.mpr hv⟩
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const

theorem jetImage_convex (L : Jet ι) : Convex ℝ (jetImage L) := by
  rintro m ⟨v,hv⟩ n ⟨w,hw⟩ r s hr hs he
  refine ⟨r • v + s • w,fun i => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
  rcases hr.eq_or_lt with h|h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hv i).le hr)
      (mul_lt_mul_of_pos_left (hw i) (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hv i) h)
    (mul_le_mul_of_nonneg_left (hw i).le hs)

theorem jet_separator (hn : 0 ∉ jetImage L) :
    ∃ p : StrongDual ℝ (Vec ι), (∀ m : Vec ι, (∀ i, 0 < m i) → 0 < p m) ∧
      ∀ v, p (fun i => L i v) = 0 := by
  obtain ⟨p,hp⟩ := geometric_hahn_banach_open_point (jetImage_convex L) (jetImage_open L) hn
  rw [map_zero] at hp
  have pos (m : Vec ι) (hm : ∀ i, 0 < m i) : 0 < p m := by
    simpa using hp (-m) ⟨0,fun i => by simpa using hm i⟩
  have h1 := pos 1 fun _ => zero_lt_one
  have hle (v : Vec ι) : p (fun i => L i v) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε he
    have hh := hp ((fun i => L i v) - (ε / p 1) • (1 : Vec ι))
      ⟨v,fun i => by simpa using div_pos he h1⟩
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h1.ne'] at hh
    linarith
  refine ⟨p,pos,fun v => le_antisymm (hle v) ?_⟩
  have he : (fun i => L i (-v)) = -(fun i => L i v) := by ext; simp
  have hh := hle (-v)
  rw [he,map_neg,neg_nonpos] at hh
  exact hh

variable [Nonempty ι]

theorem no_jet_gain (ha : Inside a) (h : E.HasJet a L) (hr : Radial L a) :
    0 ∉ jetImage L := by
  rintro ⟨v,hg⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => v i / a i) Finset.univ_nonempty
  let r := v i / a i
  have hl : v ≤ r • a := fun j => (div_le_iff₀ (ha j).1).mp (hi j (Finset.mem_univ _))
  have he : (r • a - v) i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (ha i).1.ne')
  have hle : 0 ≤ L i (r • a - v) := by
    rcases (sub_nonneg.mpr hl).eq_or_lt with he'|ht
    · rw [← he',map_zero]
    exact (h.other ha i ht he).le
  rw [map_sub,map_smul,hr i,smul_zero,zero_sub,neg_nonneg] at hle
  exact (hg i).not_ge hle

theorem radial_budget (ha : Inside a) (h : E.HasJet a L) (hr : Radial L a) :
    E.BudgetSupported a := by
  obtain ⟨p,hp,hz⟩ := jet_separator (no_jet_gain ha h hr)
  have pos (i : ι) : 0 < p (vertex i) := by
    let v := vertex i
    have hv : 0 < v := by
      constructor
      · intro j; by_cases hj : j = i <;> simp [v,vertex,hj]
      exact fun hn => one_pos.not_ge (by simpa [v,vertex] using hn i : (1:ℝ) ≤ 0)
    let c := |L i v| + 1
    have hc : 0 < c := by unfold c; positivity
    have hh : 0 < p ((fun j => L j v) + c • v) := by
      apply hp
      intro j
      by_cases he : j = i
      · subst j
        change 0 < L i v + c * v i
        rw [show v i = 1 by simp [v,vertex],mul_one]
        unfold c
        linarith [neg_le_abs (L i v)]
      have he' : v j = 0 := by simp [v,vertex,he]
      simpa only [Pi.add_apply,Pi.smul_apply,he',smul_zero,add_zero] using
        (show 0 < L j v + c • v j by simpa [he'] using h.other ha j hv he')
    rw [map_add,hz,zero_add,map_smul,smul_eq_mul] at hh
    exact pos_of_mul_pos_right hh hc.le
  refine ⟨fun i => p (vertex i) • L i, ?_,fun i => by simp [hr i],?_⟩
  · intro v
    have he : ∑ i, L i v • vertex i = (fun i => L i v) := by
      ext j; simp [Finset.sum_apply,vertex]
    have hh := hz v
    rw [← he,map_sum] at hh
    simpa [mul_comm] using hh
  intro i x hx hc
  have hu := h.upper ha.box hx i
  rw [map_sub,hr i,sub_zero] at hu
  exact sub_nonpos.mp (hu.trans (nonpos_of_mul_nonpos_right hc (pos i)))

theorem budget_iff (ha : Inside a) (h : E.HasJet a L) :
    E.BudgetSupported a ↔ Radial L a :=
  ⟨fun hb i => le_antisymm (budget_slope h hb (ha.eventually a) (fun _ he => he) i)
    (budget_radial ha.box h hb i),radial_budget ha h⟩

theorem budget_local_iff (ha : Inside a) (h : E.HasJet a L) :
    E.BudgetSupported a ↔ E.Certified a L := (budget_iff ha h).trans (local_iff ha h).symm

theorem budget_certificate (ha : a ∈ Box) (h : E.HasJet a L) (hs : E.Smooth)
    (hb : E.BudgetSupported a) : E.Certified a L :=
  (capped_local_iff ha h hs).mpr ⟨(h.weak_iff ha).mp (budget_weak hb),budget_radial ha h hb⟩

end PublicGoods.Economy

