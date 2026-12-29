import PublicGoods.ProgramFour
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Counterexamples
open Economy

theorem all_slopes (x v : Vec Bool) (i : Bool) :
    Tendsto (fun t : ℝ => (two.u (x+t • v) i - two.u x i)/t)
      (𝓝[>] 0) (𝓝 (shift v i)) := by
  apply Tendsto.congr' _ (tendsto_const_nhds (x := shift v i))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  cases i <;> simp [two,utility,shift] <;> field_simp <;> ring

theorem no_kappa (K : ℝ) :
    ∃ v : Vec Bool, (∀ᶠ t : ℝ in 𝓝[>] 0, (0 : Vec Bool) + t • v ∈ Box) ∧ K < shift v true := by
  let c := max K 0 + 1
  have hc : 0 < c := by unfold c;linarith [le_max_right K 0]
  refine ⟨fun _ => c,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (one_div_pos.mpr hc))] with t ht ht'
    have hp : 0 < t := ht
    exact ⟨fun _ => by simp [mul_nonneg hp.le hc.le],
      fun _ => by simpa using ((lt_div_iff₀ hc).mp ht').le⟩
  simp only [shift,↓reduceIte]
  unfold c;linarith [le_max_left K 0]

theorem unit_kappa :
    (∀ v : Vec Bool, (∀ i, |v i| ≤ 1) → ∀ i, shift v i ≤ 1) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, (0 : Vec Bool) + t • (1 : Vec Bool) ∈ Box) ∧
    shift 1 true = 1 := by
  refine ⟨?_,?_,by norm_num [shift]⟩
  · intro v h i
    obtain ⟨h1,h2⟩ := abs_le.mp (h false)
    obtain ⟨h3,h4⟩ := abs_le.mp (h true)
    cases i <;> simp [shift] <;> linarith
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with t ht ht'
  exact ⟨fun _ => by simpa using (show 0 < t from ht).le,
    fun _ => by simpa using (show t < 1 from ht').le⟩

def moved (r : ℝ) : Vec Bool := fun i => if i then 1 else 1-r

theorem moved_box {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : moved r ∈ Box := by
  constructor <;> intro i <;> cases i <;> simp [moved] <;> linarith

/-- Appendix B.2 even after constraining every direction by |vᵢ| ≤ 1. -/
theorem step_failure {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 2/3) :
    let x := moved ε
    let y := moved (ε + ε/2)
    x ∈ Box ∧ y ∈ Box ∧
    (∀ z ∈ Box, two.gain (two.u 1) z ≤ two.gain (two.u 1) x + ε/2) ∧
    ¬ (∀ i, two.u 1 i < two.u x i) ∧
    two.u x false ≤ two.u 1 false + ε/2 ∧
    y false = x false - ε/2 ∧ y true = x true ∧
    two.u 1 false + 2*ε/3 < two.u y false := by
  dsimp only
  refine ⟨moved_box hp.le (by linarith),moved_box (by linarith) (by linarith),?_,?_,?_,?_,rfl,?_⟩
  · intro z hz
    have hl : -(ε/2) ≤ two.gain (two.u 1) (moved ε) := by
      apply (Finset.le_inf'_iff _ _).mpr
      intro i _
      cases i <;> norm_num [two,utility,moved] <;> linarith
    have hh := two.gain_le (two.u 1) z true
    have hb : two.u z true ≤ two.u 1 true := by
      norm_num [two,utility]
      linarith [show z true ≤ 1 from hz.2 true,show z false ≤ 1 from hz.2 false]
    linarith
  · intro h;have hh := h true
    norm_num [two,utility,moved] at hh
    linarith
  · norm_num [two,utility,moved]; linarith
  · simp [moved];ring
  norm_num [two,utility,moved]; linarith
end PublicGoods.Counterexamples
