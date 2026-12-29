import IdLaw
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable

noncomputable def residual (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0)
    (B S : Ids m) (R : List (Fin m)) :=
  nativeGreedy G w t 0 B (R.filter (fun x => decide (x ∈ S)))

theorem res_sub (B S : Ids m) :
    residual G w t B S R ⊆ B ∪ (S ∩ R.toFinset) := by
  intro x hx
  rcases mem_union.mp (nativeGreedy_subset_input _ _ _ _ _ _ hx) with h|h
  · exact mem_union_left _ h
  obtain ⟨hl,hs⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
  exact mem_union_right _ (mem_inter.mpr ⟨of_decide_eq_true hs,List.mem_toFinset.mpr hl⟩)

noncomputable def price (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0)
    (H B S : Ids m) (R : List (Fin m)) : ℝ :=
  (totalWeight w (residual G w t B S R \ H) : ℝ)

theorem increment {B : Ids m} (hB : B ⊆ H) (he : e ∉ H) (hr : e ∉ R.toFinset)
    (S : Ids m) :
    (if e ∈ S then (if miss G w t B e (S ∩ R.toFinset) then (1:ℝ) else 0) else 0) *
      (w e : ℝ) + price G w t H B S R ≤ price G w t H B S (e::R) := by
  let U := residual G w t B S R
  have hsub : U ⊆ B ∪ (S ∩ R.toFinset) := res_sub B S
  have hn : e ∉ U := by
    intro h
    exact (mem_union.mp (hsub h)).elim (fun h => he (hB h)) (fun h => hr (mem_inter.mp h).2)
  by_cases hs : e ∈ S
  · have hstep : residual G w t B S (e::R) =
        if NativeCovered G w t 0 U e then U else insert e U := by
      unfold residual
      simp only [List.filter_cons,hs,decide_true,ite_true]
      rw [nativeGreedy]
      change (if e ∈ U ∨ _ then U else insert e U) = _
      simp [hn]
      rfl
    unfold price
    rw [hstep,ite_eq_left hs]
    by_cases hc : NativeCovered G w t 0 U e
    · have hcov : ¬ miss G w t B e (S ∩ R.toFinset) := by
        intro h
        apply h
        intro F _ hf x y l
        obtain ⟨p,hp⟩ := hc.all_faults F hf x y l
        exact ⟨p.mono hsub,by simpa using hp⟩
      rw [ite_eq_left hc,ite_eq_right hcov,zero_mul,zero_add]
    · have hset : insert e U \ H = insert e (U \ H) := by
        ext j;by_cases hj : j=e <;> simp [hj,he]
      rw [ite_eq_right hc,hset,totalWeight,totalWeight,sum_insert (by simp [hn])]
      rw [NNReal.coe_add]
      change _ + (totalWeight w (U \ H) : ℝ) ≤ _
      apply add_le_add_left
      split <;> simp
  · simp [hs,price,residual]

noncomputable def phi (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0) (f : ℕ)
    (H B : Ids m) (R : List (Fin m)) :=
  ∑ S, (coinLaw m f).mass S * price G w t H B S R

theorem gain {B : Ids m} (hB : B ⊆ H) (he : e ∉ H) (hr : e ∉ R.toFinset) :
    rate f * truth G w t f B e R.toFinset * (w e:ℝ) + phi G w t f H B R ≤
    phi G w t f H B (e::R) := by
  rw [← fresh_weight B R.toFinset hr]
  unfold phi
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro S _
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (increment hB he hr S) ((coinLaw m f).nonneg S)

end LightEFTSpanners.NativeWeighted.Layers.Sampler
