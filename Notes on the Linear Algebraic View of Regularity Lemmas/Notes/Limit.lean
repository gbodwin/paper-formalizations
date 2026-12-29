import Notes.Profiles
noncomputable section
namespace Notes.ContinuousCase
open MeasureTheory Filter Set
open scoped Classical unitInterval Topology

variable (U : Ultrafilter ℕ)

theorem bounded_limit (g : ℕ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C) :
    ∃ a, Tendsto g U (𝓝 a) := by
  obtain ⟨a,_,h⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_Icc (a := -C) (b := C))
    (Ultrafilter.map g U) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact Eventually.of_forall (fun n => abs_le.mp (hg n)))
  exact ⟨a,h⟩

theorem Regular.limit {h : ℕ → Set I → ℝ} {f : Set I → ℝ} {C : ℝ}
    (hr : ∀ n, Regular (h n) C)
    (hl : ∀ s, Tendsto (fun n => h n s) U (𝓝 (f s))) : Regular f C where
  bound s hs := le_of_tendsto (hl s).abs (Eventually.of_forall fun n => (hr n).bound _ hs)
  modular s t hs ht := by
    have he : (fun n => h n (s ∪ t) + h n (s ∩ t)) = fun n => h n s + h n t :=
      funext fun n => (hr n).modular _ _ hs ht
    exact tendsto_nhds_unique ((hl _).add (hl _)) (he.symm ▸ ((hl s).add (hl t)))
  control s t hs ht hst := le_of_tendsto ((hl s).sub (hl t)).abs
    (Eventually.of_forall fun n => (hr n).control _ _ hs ht hst)

variable (p : Block) (t : ℕ → Set I)

theorem atomic_limit {k : ℕ} {B : H} (h : Cost atoms k B) :
    ∃ g : Set I → ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in (U : Filter ℕ), ∀ s, |value B p s (t n) - g s| ≤ ε := by
  induction h with
  | zero k =>
    exact ⟨fun _ => 0,fun ε he => Eventually.of_forall (fun _ _ => by simp [value,he.le])⟩
  | @one a ha r =>
    obtain ⟨q,rfl⟩ := ha
    let u (s : Set I) := volume.real ((cap p.1 s).val ∩ q.1.val)
    let v (n : ℕ) := volume.real ((cap p.2 (t n)).val ∩ q.2.val)
    obtain ⟨c,hc⟩ := bounded_limit U v (C := 1) (fun _ => by
      rw [abs_of_nonneg (show 0 ≤ v _ from measureReal_nonneg)]
      exact measureReal_le_one)
    refine ⟨fun s => u s * (r*c),fun ε he => ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (hc.const_mul r) ε he] with n hn
    intro s
    have eq : value (r • ind q) p s (t n) = u s * (r * v n) := by
      rw [value,real_inner_smul_right,ind_dot,region,region,prod_inter_prod,
        Measure.volume_eq_prod,measureReal_prod_prod]
      change r * (u s * v n) = _
      ring
    rw [eq,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ u s from measureReal_nonneg)]
    rw [Real.dist_eq] at hn
    exact (mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one).trans hn.le
  | @add i j a b _ _ ih jh =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨f,hf⟩ := jh
    refine ⟨fun s => g s + f s,fun ε he => ?_⟩
    filter_upwards [hg (ε/2) (half_pos he),hf (ε/2) (half_pos he)] with n hn hm
    intro s
    have eq : value (a+b) p s (t n) = value a p s (t n) + value b p s (t n) :=
      inner_add_right _ _ _
    rw [eq,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hn s) (hm s)).trans (by linarith))
  | mono _ _ ih => exact ih

theorem approximation (R : H) {δ : ℝ} (hd : 0 < δ) :
    ∃ k B, Cost atoms k B ∧ ∀ q : Block, |inner ℝ (ind q) R - inner ℝ (ind q) B| ≤ δ := by
  let e := δ / (‖R‖ + 1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨k,_,B,hB,h⟩ := theorem12 atoms R he (fun _ => 1)
  refine ⟨k,B,hB,fun q => ?_⟩
  have hq : Cost atoms 1 (ind q) := by
    simpa using Cost.one (C := atoms) (a := ind q) (Set.mem_range_self q) 1
  have hn : (hilbertGeom H).size (ind q) ≤ 1 := by
    change √(inner ℝ (ind q) (ind q)) ≤ 1
    rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact ind_bound q
  rw [← inner_sub_right]
  apply le_trans ((hilbertGeom H).test (atomic atoms) hq (R-B))
  apply le_trans (mul_le_of_le_one_right (Geometry.restricted_nn ..) hn)
  refine h.trans ?_
  unfold e
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem uniform_limit (R : H) :
    ∃ f : Set I → ℝ, Regular f ‖R‖ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in (U : Filter ℕ), ∀ s, |value R p s (t n) - f s| ≤ ε := by
  have pt (s : Set I) : ∃ c, Tendsto (fun n => value R p s (t n)) U (𝓝 c) := by
    apply bounded_limit U _ (C := ‖R‖)
    intro n
    rw [value,← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ind_bound _))
  choose f hf using pt
  refine ⟨f,Regular.limit U (h := fun n s => value R p s (t n))
    (fun n => left_regular R p (t n)) hf,fun ε he => ?_⟩
  have hd : 0 < ε/4 := by positivity
  obtain ⟨k,B,hB,h⟩ := approximation R hd
  obtain ⟨g,hg⟩ := atomic_limit U p t hB
  have hclose : ∀ᶠ n in (U : Filter ℕ), ∀ s, |value R p s (t n) - g s| ≤ ε/2 := by
    filter_upwards [hg _ hd] with n hn
    intro s
    apply le_trans (abs_sub_le _ (value B p s (t n)) _)
    exact (add_le_add (h _) (hn s)).trans (by linarith)
  filter_upwards [hclose] with n hn
  intro s
  have hfg : |f s - g s| ≤ ε/2 := le_of_tendsto ((hf s).sub (tendsto_const_nhds (x := g s))).abs
    (hclose.mono fun _ h' => h' s)
  rw [abs_sub_comm] at hfg
  exact (abs_sub_le _ (g s) _).trans ((add_le_add (hn s) hfg).trans (by linarith))

end Notes.ContinuousCase
