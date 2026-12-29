import PublicGoods.Paths
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace PublicGoods
variable {ι : Type} [Fintype ι]
def Positive (x : Vec ι) := ∀ i, 0 < x i

structure Cooperative (g : Vec ι → Vec ι) : Prop where
  zero : g 0 = 0
  cont : Continuous g
  ext : ∀ ⦃x y⦄, x < y → ∀ i, x i = y i → g x i < g y i

namespace Cooperative
variable {g : Vec ι → Vec ι} {x : Vec ι}

omit [Fintype ι] in
theorem advance (h : Cooperative g) (i : ι) {b : ℝ} (hb : b < g x i)
    {cap : ℝ} (hc : x i < cap) :
    ∃ y, x < y ∧ y i ≤ cap ∧ (∀ j, j ≠ i → y j = x j) ∧
      b < g y i ∧ ∀ j, j ≠ i → g x j < g y j := by
  let f := fun r : ℝ => fun j => if j = i then r else x j
  have cf : Continuous f := by
    apply continuous_pi; intro j
    by_cases hj : j = i <;> simp [f,hj,continuous_id',continuous_const]
  have fe : f (x i) = x := by ext j; by_cases hj : j = i <;> simp [f,hj]
  have hl : b < g (f (x i)) i := by rwa [fe]
  have h1 : ∀ᶠ r in 𝓝[>] x i, r < cap := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)
  obtain ⟨r,hr,h2,h3⟩ := (h1.and ((eventually_mem_nhdsWithin (s := Ioi (x i))).and
    (((continuous_apply i).comp (h.cont.comp cf)).continuousWithinAt.tendsto.eventually
      (lt_mem_nhds hl)))).exists
  have hlt : x i < r := h2
  have ht : x < f r := by
    constructor
    · intro j; by_cases hj : j = i <;> simp [f,hj,hlt.le]
    exact fun hn => hlt.not_ge (by simpa [f] using hn i)
  exact ⟨f r,ht,by simpa [f] using hr.le,fun j hj => by simp [f,hj], h3,
    fun j hj => h.ext ht j (by simp [f,hj])⟩

theorem make_positive (h : Cooperative g) (hx : 0 ≤ x) (hg : Positive (g x)) :
    ∃ y, Positive y ∧ Positive (g y) := by
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, Positive (g (x + r • (1 : Vec ι))) := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun r : ℝ => g (x + r • (1 : Vec ι)) i) := (continuous_apply i).comp (h.cont.comp
      ((continuous_const (y := x)).add (continuous_id'.smul (continuous_const (y := (1 : Vec ι))))))
    exact hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa using hg i))
  obtain ⟨r,hr,hp⟩ := (he.and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  exact ⟨_,fun i => add_pos_of_nonneg_of_pos (hx i) (by simpa using (show 0 < r from hp)),hr⟩

theorem nonnegative_case (h : Cooperative g) (hx : 0 < x) (hg : 0 ≤ g x) :
    (∃ y, Positive y ∧ Positive (g y)) ∨ (Positive x ∧ g x = 0) := by
  by_cases he : g x = 0
  · refine Or.inr ⟨fun i => lt_of_le_of_ne (hx.le i) fun hi => ?_, he⟩
    have ht := h.ext hx i hi
    rw [h.zero,he] at ht
    exact ht.false
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, g x i ≤ 0 from
    fun hh => he (le_antisymm hh hg))
  have hp : 0 < g x i := lt_of_not_ge hi
  obtain ⟨y,hl,_,_,hy,ho⟩ := h.advance i hp (lt_add_one (x i))
  apply Or.inl
  apply h.make_positive (hx.le.trans hl.le)
  intro j
  by_cases hj : j = i
  · subst j; exact hy
  exact (hg j).trans_lt (ho j hj)


theorem alternative (h : Cooperative g) :
    (∃ v, Positive v ∧ Positive (fun i => -g v i)) ∨
    (∃ v, Positive v ∧ Positive (g v)) ∨ (∃ v, Positive v ∧ g v = 0) := by
  by_cases hn : ∃ v, Positive v ∧ Positive (fun i => -g v i)
  · exact Or.inl hn
  let K := fun e : Ioi (0:ℝ) => {v ∈ Box | (fun _ => -e.val) ≤ g v}
  have hcp : ∀ e, IsCompact (K e) := fun _ =>
    (isCompact_Icc : IsCompact (Box (ι := ι))).inter_right (isClosed_le continuous_const h.cont)
  have hne : ∀ e, (K e ∩ {v | ∃ i, v i = 1}).Nonempty := by
    intro e
    have he : 0 < e.val := e.prop
    have hz : 0 ∈ K e := ⟨Economy.zero_box,by rw [h.zero]; exact fun _ => neg_nonpos.mpr he.le⟩
    obtain ⟨v,⟨hv,hg⟩,hm⟩ := (hcp e).exists_isMaxOn ⟨0,hz⟩ mass_cont.continuousOn
    refine ⟨v,⟨hv,hg⟩,?_⟩
    change ∃ i, v i = 1
    by_contra! hb
    have ht (i : ι) : g v i < 0 := by
      by_contra! hi
      obtain ⟨y,hv',hyi,hfix,hgi,hgo⟩ := h.advance i
        ((neg_neg_of_pos he).trans_le hi) (lt_of_le_of_ne (hv.2 i) (hb i))
      apply (mass_strict hv').not_ge
      apply hm
      refine ⟨⟨hv.1.trans hv'.le,?_⟩,?_⟩
      · intro j
        by_cases hj : j = i
        · subst j; exact hyi
        rw [hfix j hj]; exact hv.2 j
      intro j
      by_cases hj : j = i
      · subst j; exact hgi.le
      exact (hg j).trans (hgo j hj).le
    apply hn
    refine ⟨v,?_,fun i => neg_pos.mpr (ht i)⟩
    intro i
    refine lt_of_le_of_ne (hv.1 i) fun hi => ?_
    rcases hv.1.eq_or_lt with hv0|hv0
    · rw [← hv0,h.zero] at ht; exact (ht i).false
    have hh := h.ext hv0 i hi
    rw [h.zero] at hh
    exact (ht i).asymm hh
  let T := fun e : Ioi (0:ℝ) => K e ∩ {v | ∃ i, v i = 1}
  have ht : ∀ e, IsCompact (T e) := by
    intro e
    apply (hcp e).inter_right
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite (fun i => isClosed_eq (continuous_apply i) continuous_const)
  have hd : Directed (· ⊇ ·) T := by
    have hm : Monotone T := by
      intro e f hef y hy
      exact ⟨⟨hy.1.1,fun i => (neg_le_neg (show e.val ≤ f.val from hef)).trans (hy.1.2 i)⟩,
        hy.2⟩
    exact fun e f => ⟨min e f, hm (min_le_left _ _), hm (min_le_right _ _)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hne ht (fun e => (ht e).isClosed)
  have hall := mem_iInter.mp hx
  obtain ⟨⟨hbox,_⟩,i,hi⟩ := hall ⟨1,mem_Ioi.mpr zero_lt_one⟩
  have hpos : 0 < x := lt_of_le_not_ge hbox.1 fun hle => one_pos.not_ge (hi.ge.trans (hle i))
  have hg : 0 ≤ g x := by
    intro j
    apply le_of_forall_pos_le_add
    intro e he
    have hl := (hall ⟨e,mem_Ioi.mpr he⟩).1.2 j
    change -e ≤ g x j at hl
    change 0 ≤ g x j + e
    linarith
  exact Or.inr ((h.nonnegative_case hpos hg).imp_right fun hh => ⟨x,hh⟩)
end Cooperative
end PublicGoods
