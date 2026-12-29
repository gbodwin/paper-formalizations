import PublicGoods.Balance
set_option autoImplicit false
noncomputable section
open Set Filter Topology unitInterval
open scoped Classical
namespace PublicGoods
variable {ι : Type} [Fintype ι] {v x : Vec ι} {p : Price ι}
namespace Economy
variable {E : Economy ι}

theorem hit_exists (hp : p ∈ E.Prices x) (hx : ∀ i, 0 < x i) :
    ∃ v ∈ LP x p 0, ∃ i, v i = x i := by
  let K := fun ε : Set.Ioi (0 : ℝ) => LP x p ε.val ∩ {v | ∃ i, v i = x i}
  have hcp : ∀ ε, IsCompact (K ε) := by
    intro ε
    apply (lp_compact _ _ _).inter_right
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite (fun i => isClosed_eq (continuous_apply i) continuous_const)
  have hn : ∀ ε, (K ε).Nonempty := by
    intro ε
    have he : 0 < ε.val := ε.prop
    have hz : 0 ∈ LP x p ε.val := by
      refine ⟨⟨le_rfl,fun i => (hx i).le⟩,fun _ _ => rfl, fun i => ?_⟩
      have hv : flow i (0 : Vec ι) = 0 := by ext; simp [flow]
      rw [hv,map_zero]; exact neg_nonpos.mpr he.le
    obtain ⟨w,hw,hm⟩ := (lp_compact x p ε.val).exists_isMaxOn ⟨0,hz⟩ mass_cont.continuousOn
    exact ⟨w,hw,lp_hits hp hx he hw hm⟩
  have hd : Directed (· ⊇ ·) K := by
    have hm : Monotone K := by
      intro e f hef y h
      exact ⟨⟨h.1.1,h.1.2.1, fun i => (neg_le_neg (show e.val ≤ f.val from hef)).trans
        (h.1.2.2 i)⟩,h.2⟩
    exact fun e f => ⟨min e f, hm (min_le_left _ _), hm (min_le_right _ _)⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hn hcp (fun ε => (hcp ε).isClosed)
  have hall := mem_iInter.mp hw
  have h := hall ⟨1,mem_Ioi.mpr zero_lt_one⟩
  refine ⟨w,⟨h.1.1,h.1.2.1, ?_⟩,h.2⟩
  intro i
  rw [neg_zero]
  apply le_of_forall_pos_le_add
  intro ε he
  have hh := (hall ⟨ε,mem_Ioi.mpr he⟩).1.2.2 i
  change -ε ≤ p (flow i w) at hh
  linarith

theorem scale_lp (hv : v ∈ LP x p 0) {r : ℝ} (hr : 0 ≤ r) (hle : r • v ≤ x) :
    r • v ∈ LP x p 0 := by
  refine ⟨⟨smul_nonneg hr hv.1.1, hle⟩,fun i hi => by simp [hv.2.1 i hi], fun i => ?_⟩
  have h : flow i (r • v) = r • flow i v := by
    simpa using flow_mix i v v r 0
  rw [h,map_smul,smul_eq_mul,neg_zero]
  exact mul_nonneg hr (by simpa using hv.2.2 i)

theorem lp_optimal_hits (hp : p ∈ E.Prices x) (hx : ∀ i, 0 < x i)
    (hv : v ∈ LP x p 0) (hm : IsMaxOn mass (LP x p 0) v) : ∃ i, v i = x i := by
  obtain ⟨w, hw, i, hi⟩ := hit_exists hp hx
  have hpos : 0 < w := lt_of_le_not_ge hw.1.1 (fun h => (hx i).not_ge (hi.ge.trans (h i)))
  have hmv : mass 0 < mass v := (mass_strict hpos).trans_le (hm hw)
  have hvpos : 0 < v := lt_of_le_not_ge hv.1.1 fun h => hmv.not_ge (mass_strict.monotone h)
  by_contra! hn
  have hlt : ∀ j, (1:ℝ) * v j < x j := fun j =>
    by simpa using lt_of_le_of_ne (hv.1.2 j) (hn j)
  have hall : ∀ᶠ r in 𝓝[>] (1:ℝ), ∀ j, r * v j < x j := by
    apply eventually_all.mpr
    intro j
    exact (continuous_id'.mul (continuous_const (y := v j))).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (hlt j))
  obtain ⟨r,hr,he⟩ := (hall.and (eventually_mem_nhdsWithin (s := Ioi (1:ℝ)))).exists
  have h1 : 1 < r := he
  have hmem := scale_lp hv (zero_le_one.trans h1.le) (fun j => (hr j).le)
  exact (mass_strict (lt_smul_of_one_lt_left hvpos h1)).not_ge (hm hmem)

theorem lemma20 (hp : p ∈ E.Prices x) (hx : x ∈ Box) (hv : v ∈ LP x p 0) :
    E.u (x-v) ≤ E.u x := by
  have hy : x - v ∈ Icc 0 x := ⟨sub_nonneg.mpr hv.1.2, sub_le_self _ hv.1.1⟩
  intro i
  by_cases hi : p (diag i) = 0
  · exact E.own_mono ⟨hy.1,hy.2.trans hx.2⟩ hx hy.2 i (by simp [hv.2.1 i hi])
  have hd : 0 ≤ p (diag i) := by
    rw [← map_zero p]
    exact price_mono hp (fun k j => by simp [diag]; split <;> norm_num)
  have hb := row_bound hp hx.1 i hy
  rw [sub_sub_cancel] at hb
  have hl := hv.2.2 i
  by_contra! hh
  linarith [mul_pos (sub_pos.mpr hh) (lt_of_le_of_ne hd (Ne.symm hi))]

theorem lp_segment (hp : p ∈ E.Prices x) (hx : x ∈ Box) (hv : v ∈ LP x p 0) :
    JoinedIn (E.D x) x (x-v) := by
  apply JoinedIn.ofLine (f := fun r : ℝ => x - r • v)
    (continuous_const.sub (continuous_id'.smul continuous_const)).continuousOn
    (by simp) (by simp)
  rintro _ ⟨r,hr,rfl⟩
  have hle := (smul_le_of_le_one_left hv.1.1 hr.2).trans hv.1.2
  exact ⟨⟨sub_nonneg.mpr hle,(sub_le_self _ (smul_nonneg hr.1 hv.1.1)).trans hx.2⟩,
    lemma20 hp hx (scale_lp hv hr.1 hle)⟩

theorem lemma21 (hp : p ∈ E.Prices x) (hx : x ∈ Box) (hv : v ∈ LP x p 0)
    {i : ι} (hi : v i = x i) {b : Vec ι} (hb : b ∈ Icc 0 x)
    (hg : ∀ j, 0 < b j → E.u x j < E.u b j) : b i = 0 := by
  by_contra hn
  have h : E.Blocks x {j | 0 < b j} b := by
    refine ⟨⟨i,lt_of_le_of_ne (hb.1 i) (Ne.symm hn)⟩,⟨hb.1,hb.2.trans hx.2⟩, ?_,hg⟩
    exact fun j hj => le_antisymm (le_of_not_gt hj) (hb.1 j)
  have hle := (lemma11 h (lp_segment hp hx hv) hb.2).le i
  exact hn (le_antisymm (by simpa [hi] using hle) (hb.1 i))

end Economy
end PublicGoods
