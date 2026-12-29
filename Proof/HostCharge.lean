import Growth
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable


noncomputable def qualified (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0)
    (t : ℝ≥0) (f : ℕ) (B : Ids m) : List (Fin m) → Ids m :=
  List.rec ∅ fun e l C => if 1/16 ≤ truth G w t f B e l.toFinset then insert e C else C

theorem one_host {B : Ids m} (hB : B ⊆ H) (hn : R.Nodup) (hs : ∀ j ∈ R, j ∉ H) :
    rate f * (1/16) * (totalWeight w (qualified G w t f B R):ℝ) ≤ phi G w t f H B R := by
  induction R with
  | nil =>
    rw [show qualified G w t f B [] = ∅ from rfl, totalWeight,sum_empty,NNReal.coe_zero,mul_zero]
    exact sum_nonneg fun _ _ => mul_nonneg ((coinLaw m f).nonneg _) (NNReal.coe_nonneg _)
  | cons e R ih =>
    have h := ih (List.nodup_cons.mp hn).2 (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    have he := hs e List.mem_cons_self
    have hr : e ∉ R.toFinset := by simpa using (List.nodup_cons.mp hn).1
    apply le_trans _ (gain hB he hr)
    have hp : 0 ≤ rate f := by have := div_pos f;unfold rate;positivity
    let C := qualified G w t f B R
    change rate f * (1/16) * (totalWeight w
      (if 1/16 ≤ truth G w t f B e R.toFinset then insert e C else C):ℝ) ≤ _
    split
    · rename_i hy
      have hc : (totalWeight w (insert e C):ℝ) ≤ (w e:ℝ)+(totalWeight w C:ℝ) := by
        have hh := native_weight_cover w (insert e C) {e} C (by simp)
        simpa [totalWeight] using (show (totalWeight w (insert e C):ℝ) ≤
          (totalWeight w {e}:ℝ)+(totalWeight w C:ℝ) by exact_mod_cast hh)
      apply le_trans (mul_le_mul_of_nonneg_left hc (by positivity))
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hp)
        (NNReal.coe_nonneg _)) h
    · have hh : 0 ≤ truth G w t f B e R.toFinset := by
        rw [← truth_full]
        exact sum_nonneg fun S _ => mul_nonneg ((coinLaw m f).nonneg S) (by split <;> norm_num)
      exact h.trans (le_add_of_nonneg_left (by positivity))

theorem qualified_bound (hb : Cover G A H q T) (ht : 1 < t) (hn : R.Nodup)
    (ho : R.Pairwise (fun e d => w d ≤ w e)) (ha : R.toFinset ⊆ A)
    (hs : ∀ j ∈ R, j ∉ H) (i : Fin (q+1)) :
    (totalWeight w (qualified G w t f (T i) R):ℝ) ≤
      16*(divisor f:ℝ)*extremalLightness n ((t+1:ℝ≥0):ℝ)*(totalWeight w (T i):ℝ) := by
  have h := (one_host (f:=f) (hb.subset i) hn hs).trans (cap hb ht hn ho ha i)
  have hp := div_pos f
  apply (mul_le_mul_iff_right₀ (show 0 < rate f * (1/16) by unfold rate;positivity)).mp
  apply h.trans_eq
  unfold rate
  field_simp

end LightEFTSpanners.NativeWeighted.Layers.Sampler
