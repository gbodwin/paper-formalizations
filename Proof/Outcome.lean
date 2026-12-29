import Growth
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable


def Result (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (A : Ids m) (q f : ℕ)
    (t : ℝ≥0) (Y : Ids m) :=
  IsEFTSpanner G w A Y f t ∧
  (totalWeight w Y:ℝ) ≤ (1+32*(divisor f:ℝ)*extremalLightness n ((t+1:ℝ≥0):ℝ) /
    (quota q f:ℝ))*6*(minimumPreserverWeight G w A q:ℝ)

theorem result (hb : Cover G A H q T) (ho : Order w A es) (ht : 1 < t) (hf : 2*f ≤ q)
    (hw : (totalWeight w H:ℝ) ≤ 6*(minimumPreserverWeight G w A q:ℝ))
    (hist : History G w t f H T (remaining es H) R) :
    Result G w A q f t (H ∪ R.toFinset) := by
  have hr : R.toFinset ⊆ A := by
    intro e he
    exact (ho.mem e).mp (List.mem_filter.mp (hist.sub.subset (List.mem_toFinset.mp he))).1
  constructor
  · apply edgewise_replacement _ _ _ _ _ _ (union_subset hb.seed hr)
    intro F hF x y e l he hn
    by_cases hm : e ∈ H
    · exact NativeSurvivingCovered.of_mem ht.le (mem_union_left R.toFinset hm) F hF hn x y l
    exact hist.span ht.le e (List.mem_filter.mpr ⟨(ho.mem e).mpr he, decide_eq_true hm⟩)
      F hF hn x y l
  let L := extremalLightness n ((t+1:ℝ≥0):ℝ)
  have hL : 0 ≤ L := extremalLightness_nonneg _ (by exact_mod_cast (show 2 < t+1 by linarith))
  have hn : (remaining es H).Nodup := ho.unique.filter _
  have hs : (remaining es H).Pairwise (fun e d => w d ≤ w e) := ho.sorted.filter _
  have h₁ := hist.growth hb hn
  have h₂ := sum_le_sum (s:=univ) (fun i _ =>
    cap (f:=f) hb ht (hn.sublist hist.sub) (hs.sublist hist.sub) hr i)
  rw [← mul_sum] at h₂
  have h₃ : (∑ i, (totalWeight w (T i):ℝ)) ≤ 2*(totalWeight w H:ℝ) := by
    have h := forest_weight_le_two_seed w H T hb.subset
      (by intro e;convert hb.load e using 3)
    exact_mod_cast h
  have h₄ := h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ hL))
  have hd := div_pos f
  have hq : 0 < (quota q f:ℝ) := by exact_mod_cast (show 0 < quota q f by unfold quota;omega)
  have h₅ : (totalWeight w R.toFinset:ℝ) ≤
      32*(divisor f:ℝ)*L/(quota q f:ℝ)*(totalWeight w H:ℝ) := by
    apply (mul_le_mul_iff_right₀ (positive_delta hf)).mp
    refine h₄.trans_eq ?_
    unfold delta rate
    field_simp
    ring
  have hu : (totalWeight w (H ∪ R.toFinset):ℝ) ≤
      (totalWeight w H:ℝ)+(totalWeight w R.toFinset:ℝ) := by
    exact_mod_cast native_weight_cover w _ H R.toFinset Subset.rfl
  rw [mul_assoc]
  refine (hu.trans (add_le_add le_rfl h₅)).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left hw (by change 0 ≤ 1+32*(divisor f:ℝ)*L/(quota q f:ℝ);positivity)

end LightEFTSpanners.NativeWeighted.Layers.Sampler
