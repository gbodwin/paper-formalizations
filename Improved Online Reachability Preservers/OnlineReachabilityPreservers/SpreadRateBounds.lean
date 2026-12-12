import OnlineReachabilityPreservers.SpreadRate
import OnlineReachabilityPreservers.LocalOnlineLimit

/-! Uniform bounds for every smaller incidence rectangle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RateCleaning
open Finset Filter
open scoped Topology

noncomputable def fullPowers : Powers :=
  ⟨3/4,1/2,2-2*(1/Real.sqrt 2),1/Real.sqrt 2,by norm_num,le_rfl,
    by linarith [offline_limit_lt],by
      have pos := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
      apply (le_div_iff₀ pos).mpr
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]⟩

theorem full_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ n p, Bound false n p fullPowers K := by
  obtain ⟨K,hK,est⟩ := theorem43_list_limit.{0}
  refine ⟨K,hK,?_⟩
  intro n p u nu v pv rows ss free
  have h := est (Fin u) v rows ss free
  rw [Fintype.card_fin,mul_comm] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ K)
  have a : (u:ℝ) ≤ n := by exact_mod_cast nu
  have b : (v:ℝ) ≤ p := by exact_mod_cast pv
  have pos : (0:ℝ) ≤ (u:ℝ)^(3/4:ℝ)*(v:ℝ)^(1/2:ℝ) := by positivity
  have pos' : (0:ℝ) ≤ (u:ℝ)^(2-2*(1/Real.sqrt 2))*(v:ℝ)^(1/Real.sqrt 2) := by positivity
  simp only [offlineRate,Powers.cross,fullPowers,max_le_iff]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- A common slack for the interval from the square root to the full budget. -/
theorem slack_window (ε : ℕ → ℝ) (pos : ∀ n, 0 ≤ ε n) (lim : Tendsto ε atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ n u : ℕ, u ≤ n → n ≤ u^2 → ε u ≤ η n := by
  let S (n : ℕ) := (range (n+1)).filter fun u => n ≤ u^2
  have nonempty (n) : (S n).Nonempty := ⟨n,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_self _),by nlinarith⟩⟩
  choose f inside best using fun n => exists_max_image (S n) ε (nonempty n)
  have grows : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun j => eventually_atTop.2 ⟨j^2,?_⟩
    intro n h
    have sq : j^2 ≤ (f n)^2 := h.trans (mem_filter.mp (inside n)).2
    nlinarith
  exact ⟨ε ∘ f,fun n => pos _,lim.comp grows,fun n u h lo =>
    best n u (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),lo⟩)⟩

noncomputable def halfPowers {α e : ℝ} (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000)) (he : 0≤e) : Powers :=
  ⟨(2+α)/(3+α)+e,2/(3+α),2-2*α+e,α,by
    have h : (1:ℝ)/2 ≤ (2+α)/(3+α) :=
      (le_div_iff₀ (by linarith [ha.1] : 0<3+α)).mpr (by linarith [ha.1])
    linarith, (le_div_iff₀ (by linarith [ha.1] : 0<3+α)).mpr (by linarith [ha.2]),
    by linarith [ha.2],by linarith [ha.1]⟩

private theorem tiny {M u n p v : ℕ} (a : u^2 ≤ n) (b : v≤p)
    (base : M ≤ 32*u ∨ M ≤ 16*v ∨ M^3 ≤ 32768*(u*v)^2) :
    M ≤ 32*(n+p) := by
  rcases base with h|h|h
  · have hu : u ≤ u^2 := Nat.le_self_pow (by decide) u
    omega
  · omega
  have cube : M^3 ≤ (32*(n+p))^3 := calc
    _ ≤ 32768*(u*v)^2 := h
    _ = 32768*(u^2*v^2) := by ring
    _ ≤ 32768*((n+p)*(n+p)^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring
  exact le_of_not_gt fun lt => cube.not_gt (Nat.pow_lt_pow_left lt (by decide))

theorem half_bound {α : ℝ} (ha : α ∈ Set.Ioo (7/10:ℝ) (701/1000)) (hz : onlineCubic α = 0) :
    ∃ η : ℕ → ℝ, ∃ pos : ∀ n, 0 ≤ η n, Tendsto η atTop (𝓝 0) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ n p, Bound true n p (halfPowers ha (pos n)) K := by
  obtain ⟨ε,pe,lim,K,hK,bound⟩ := theorem38_list_limit.{0} ha hz
  obtain ⟨η,pos,tends,wide⟩ := slack_window ε pe lim
  refine ⟨η,pos,tends,max K 32,by bound,?_⟩
  intro n p u nu v pv rows ss free
  let P := halfPowers ha (pos n)
  have cross : 0 ≤ P.cross u v := by unfold Powers.cross; positivity
  have hu : (u:ℝ) ≤ n := by exact_mod_cast nu
  have hv : (v:ℝ) ≤ p := by exact_mod_cast pv
  by_cases small : u^2 ≤ n
  · have base := lemma27_list rows ss free
    rw [Fintype.card_fin] at base
    have low : (∑ i, ((rows i).length:ℝ)) ≤ 32*((n:ℝ)+p) := by exact_mod_cast tiny small pv base
    exact low.trans (mul_le_mul (le_max_right ..) (le_add_of_nonneg_right cross)
      (by positivity) (by positivity))
  have h := bound (Fin u) v rows ss free
  simp only [Fintype.card_fin] at h
  have one : (1:ℝ) ≤ u := by exact_mod_cast (show 1≤u by nlinarith)
  have le := wide n u nu (by omega)
  have more (a b : ℝ) : (u:ℝ)^(a+ε u)*(v:ℝ)^b ≤ (u:ℝ)^(a+η n)*(v:ℝ)^b :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (by positivity)
  apply h.trans
  apply mul_le_mul (le_max_left ..) _ (by positivity) (by positivity)
  simp only [Powers.cross,halfPowers]
  linarith only [hu,hv,more ((2+α)/(3+α)) (2/(3+α)),more (2-2*α) α]

end OnlineReachabilityPreservers.RateCleaning
