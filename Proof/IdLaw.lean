import MeasuredClip
import LightEFTSpanners.CorrectedFairBudget
import LightEFTSpanners.CorrectedVotingLogarithmicSamples
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable

def divisor (f : ℕ) := max 2 f
theorem div_two (f : ℕ) : 2 ≤ divisor f := le_max_left _ _
theorem div_pos (f : ℕ) : 0 < (divisor f : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (div_two f)
noncomputable def rate (f : ℕ) : ℝ := 1/(divisor f:ℝ)

noncomputable def coinLaw (m f : ℕ) : Law (Ids m) where
  mass S := mass univ (rate f) S
  nonneg S := by
    have hp := div_pos f
    have h : (2:ℝ) ≤ divisor f := by exact_mod_cast div_two f
    unfold rate
    exact mass_nonneg _ _ (by positivity) ((div_le_one hp).mpr (by linarith))
  total := by
    have hu : (univ : Ids m).powerset = univ := by ext;simp
    simpa only [hu] using sum_mass (univ : Ids m) (rate f)

def miss (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0)
    (B : Ids m) (e : Fin m) (S : Ids m) :=
  ¬ NativeCovered G w t 0 (B ∪ S) e

noncomputable def truth (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0)
    (f : ℕ) (B : Ids m) (e : Fin m) (U : Ids m) :=
  ∑ S ∈ U.powerset, mass U (rate f) S * (if miss G w t B e S then (1:ℝ) else 0)

theorem truth_full (B U : Ids m) (e : Fin m) :
    (∑ S, (coinLaw m f).mass S * (if miss G w t B e (S ∩ U) then (1:ℝ) else 0)) =
      truth G w t f B e U := by
  have h := sum_mass_restrict (univ : Ids m) U (rate f)
    (fun S => if miss G w t B e S then (1:ℝ) else 0) (subset_univ _)
  rw [show (univ : Ids m).powerset = univ by ext;simp] at h
  exact h

theorem fresh_weight (B U : Ids m) (he : e ∉ U) :
    (∑ S, (coinLaw m f).mass S * (if e ∈ S then
      (if miss G w t B e (S ∩ U) then (1:ℝ) else 0) else 0)) =
      rate f * truth G w t f B e U := by
  have h := sum_mass_mem_restrict (univ : Ids m) U (rate f)
    (fun S => if miss G w t B e S then (1:ℝ) else 0) (subset_univ _) (mem_univ e) he
  rw [show (univ : Ids m).powerset = univ by ext;simp] at h
  exact h

def quota (q f : ℕ) := q+1-2*f

theorem necessary (hb : Cover G A H q T) {U : Ids m} {F : Ids m} (hF : F.card ≤ f)
    {x y : G.vertexSet} (l : G.IsLink e x.val y.val)
    (bad : ∀ p : Walk G (H ∪ U) F x y, t*w e < p.weight w)
    (i : Fin (q+1)) (hi : Disjoint (T i) F) :
    (1:ℝ)/4 ≤ truth G w t f (T i) e U := by
  apply le_trans (CorrectedSampling.fault_avoidance U F (divisor f) (div_two f)
    (hF.trans (le_max_right _ _)))
  rw [sum_filter]
  apply sum_le_sum
  intro S hS
  by_cases h : Disjoint S F
  · have hh : miss G w t (T i) e S := by
      intro hcov
      obtain ⟨p,hp⟩ := hcov ∅ (empty_subset _) (by simp) x y l
      obtain ⟨r,hr⟩ := p.transfer_faults w (D:=F)
        (fun _ he _ => disjoint_left.mp (disjoint_union_left.mpr ⟨hi,h⟩) he)
      have hs := union_subset_union (hb.subset i) (mem_powerset.mp hS)
      have hlt := bad (r.mono hs)
      exact (not_lt_of_ge hp) (by simpa [hr] using hlt)
    simp [h,hh,rate]
  · rw [ite_eq_right h]
    have h₀ := div_pos f
    have h₁ : (2:ℝ) ≤ divisor f := by exact_mod_cast div_two f
    exact mul_nonneg (mass_nonneg _ _ (by unfold rate;positivity)
      ((div_le_one h₀).mpr (by linarith))) (by split <;> norm_num)

end LightEFTSpanners.NativeWeighted.Layers.Sampler
