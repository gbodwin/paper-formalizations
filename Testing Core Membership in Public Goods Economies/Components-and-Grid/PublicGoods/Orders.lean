import PublicGoods.Counterexamples
import PublicGoods.Frontier
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods
namespace Counterexamples
theorem face_orders :
    (0 : Vec Bool) < cap ∧ swap.u 0 < swap.u cap ∧
    (¬ ∃ y ∈ Box, (∀ i, y i < cap i) ∧ ∀ i, swap.u y i < swap.u cap i) ∧
    swap.u cap < swap.u 1 ∧ ¬ (1 : Vec Bool) ≤ cap ∧
    ¬ ∃ y ∈ Box, (∀ i, cap i < y i) ∧ swap.u cap < swap.u y := by
  refine ⟨⟨cap_box.1,fun h => one_pos.not_ge (h true : (1:ℝ) ≤ 0)⟩,
    ⟨fun i => cap_box.1 (!i),fun h => one_pos.not_ge (h false : (1:ℝ) ≤ 0)⟩,
    ?_,cap_improvement,fun h => one_pos.not_ge (h false : (1:ℝ) ≤ 0),?_⟩
  · rintro ⟨y,hy,hl,_⟩
    exact (hl false).not_ge (hy.1 false)
  rintro ⟨y,hy,hl,_⟩
  exact (hl true).not_ge (hy.2 true)
end Counterexamples

namespace Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {a b : Vec ι}

/-- Lemma 19 with actual coalition membership, including zero contributors. -/
theorem lemma19_strict [Nonempty ι] (S : Finset ι) [Nonempty S]
    (ha : a ∈ Box) (hp : E.WeakPareto a)
    {C : Set ι} (hc : C ⊆ (S : Set ι)) (hb : E.Blocks a C b)
    {z : Vec S} (ho : (E.project S).Opt (restrict S a) (restrict S (E.u a)) z)
    (hn : (E.project S).u z ≤ restrict S (E.u a)) : restrict S b < z := by
  obtain ⟨i,hi⟩ := hb.1
  let j : S := ⟨i,hc hi⟩
  have hq : Supported (S : Set ι) b := fun k hk => hb.2.2.1 k fun he => hk (hc he)
  have he : (E.project S).u (restrict S b) = restrict S (E.u b) := by
    change restrict S (E.u (pad S (restrict S b))) = _
    rw [pad_restrict S hq]
  have hl : (E.project S).gain (restrict S (E.u a)) z ≤ 0 :=
    ((E.project S).gain_le _ _ j).trans (sub_nonpos.mpr (hn j))
  have hg : ∀ k : S, 0 < restrict S b k →
      restrict S (E.u a) k < (E.project S).u (restrict S b) k := by
    intro k hk
    rw [he]
    exact hb.2.2.2 _ (Classical.byContradiction fun hn' => hk.ne' (hb.2.2.1 k hn'))
  apply lt_of_le_of_ne (lemma19 (restrict_box S ha) ho hl
    ⟨fun k => hb.2.1.1 k,fun k => (lemma10 ha hp hb).le k⟩ hg)
  rintro rfl
  change (E.project S).u (restrict S b) ≤ restrict S (E.u a) at hn
  rw [he] at hn
  exact (hb.2.2.2 i hi).not_ge (hn j)

theorem raise_above (ha : a ∈ Box) (hcap : ∀ i, a i < 1)
    {y : Vec ι} (hy : y ∈ Box) (hay : a ≤ y) (h : E.u a < E.u y) :
    ∃ w ∈ Box, a ≤ w ∧ ∀ i, E.u a i < E.u w i := by
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ j, E.u y j ≤ E.u a j from h.not_ge)
  let z := (1/2 : ℝ) • a + (1/2 : ℝ) • y
  have hz : z ∈ Box := (convex_Icc _ _) ha hy (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu (j : ι) : 1/2 * E.u a j + 1/2 * E.u y j ≤ E.u z j :=
    (E.conc j).2 ha hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hzi : z i < (1 : Vec ι) i := by
    change 1/2 * a i + 1/2 * y i < 1
    linarith [hcap i, show y i ≤ 1 from hy.2 i]
  obtain ⟨w,hw',hl,hwi,he⟩ := E.raise_one ⟨zero_le_one,le_rfl⟩ hz i hzi
    (show E.u a i < E.u z i by linarith [hu i])
  have haz : a ≤ z := fun j => by
    change a j ≤ 1/2 * a j + 1/2 * y j
    linarith [hay j]
  refine ⟨w,hw',haz.trans hl.le,?_⟩
  intro j
  by_cases hj : j = i
  · subst j; exact hwi
  exact lt_of_le_of_lt (by linarith [h.le j, hu j]) (E.ext hz hw' hl j (he j hj).symm)

/-- Claim 5 under upper slack, allowing zero coordinates. -/
theorem raise_all (ha : a ∈ Box) (hcap : ∀ i, a i < 1) (hb : b ∈ Box)
    (hg : E.u a < E.u b) (hn : ¬ b ≤ a) :
    ∃ y ∈ Box, (∀ i, a i < y i) ∧ ∀ i, E.u a i < E.u y i := by
  let z := a ⊔ b
  have hz : z ∈ Box := ⟨ha.1.trans le_sup_left,sup_le ha.2 hb.2⟩
  have hza : a < z := lt_of_le_not_ge le_sup_left fun h => hn (le_sup_right.trans h)
  have hzu : E.u a < E.u z := by
    rcases (show b ≤ z from le_sup_right).eq_or_lt with he|he
    · rw [← he];exact hg
    have hu (i : ι) : E.u a i < E.u z i := by
      rcases le_total (b i) (a i) with h|h
      · exact E.ext ha hz hza i (max_eq_left h).symm
      exact (hg.le i).trans_lt (E.ext hb hz he i (max_eq_right h).symm)
    exact ⟨fun i => (hu i).le,fun h => hg.not_ge fun i => ((hu i).not_ge (h i)).elim⟩
  obtain ⟨w,hw,haw,hwu⟩ := raise_above ha hcap hz hza.le hzu
  let f := fun t : ℝ => (1-t) • w + t • (1 : Vec ι)
  have hc : Continuous f := by unfold f;fun_prop
  have hbox : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ Box := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with t ht ht'
    exact (convex_Icc _ _) hw ⟨zero_le_one,le_rfl⟩
      (sub_nonneg.mpr (show t < 1 from ht').le) (show 0 < t from ht).le (sub_add_cancel _ _)
  have hf : Tendsto f (𝓝[>] 0) (𝓝[Box] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [f] using (hc.continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto,hbox⟩
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, E.u a j < E.u (f t) j :=
    eventually_all.mpr fun j => ((continuous_apply j).continuousAt.tendsto.comp
      ((E.cont w hw).tendsto.comp hf)).eventually (lt_mem_nhds (hwu j))
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,hg',ht0,ht1⟩ := (hbox.and (hgood.and ((eventually_mem_nhdsWithin
    (s := Ioi (0:ℝ))).and hsmall))).exists
  refine ⟨_,ht,fun j => ?_,hg'⟩
  change a j < (1-t)*w j + t*1
  linarith [mul_le_mul_of_nonneg_left (haw j) (sub_nonneg.mpr ht1.le),
    mul_lt_mul_of_pos_left (hcap j) (show 0 < t from ht0)]
end Economy
end PublicGoods
