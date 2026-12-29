import History
import Potential
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable

noncomputable def delta (q f : ℕ) := (quota q f : ℝ) * (rate f * (1/16))
theorem positive_delta (hf : 2*f ≤ q) : 0 < delta q f := by
  have h : 0 < quota q f := by unfold quota;omega
  have := div_pos f
  unfold delta rate;positivity

theorem History.growth (hb : Cover G A H q T) (h : History G w t f H T es R)
    (hn : es.Nodup) :
    delta q f * (totalWeight w R.toFinset:ℝ) ≤ ∑ i, phi G w t f H (T i) R := by
  induction h with
  | nil =>
    have hz : (totalWeight w (∅ : Ids m) : ℝ) = 0 := by simp [totalWeight]
    rw [List.toFinset_nil,hz,mul_zero]
    exact sum_nonneg (fun i _ => sum_nonneg fun S _ =>
      mul_nonneg ((coinLaw m f).nonneg S) (NNReal.coe_nonneg _))
  | skip _ _ ih => exact ih (List.nodup_cons.mp hn).2
  | @keep es R e hist he hcount ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    have hr : e ∉ R.toFinset := fun hh => hne (hist.sub.subset (List.mem_toFinset.mp hh))
    let x := fun i => truth G w t f (T i) e R.toFinset
    let c := rate f * (1/16) * (w e:ℝ)
    have hp : 0 ≤ rate f := by have := div_pos f;unfold rate;positivity
    have hsum : delta q f * (w e:ℝ) ≤ ∑ i, rate f * x i * (w e:ℝ) := by
      let J := univ.filter (fun i => 1/16 ≤ x i)
      have hj : (quota q f:ℝ) ≤ J.card := by exact_mod_cast (show quota q f ≤ J.card from hcount)
      have hc : 0 ≤ c := by unfold c;positivity
      have hx (i) : 0 ≤ x i := by
        unfold x
        rw [← truth_full]
        exact sum_nonneg fun S _ => mul_nonneg ((coinLaw m f).nonneg S) (by split <;> norm_num)
      calc
        _ = (quota q f : ℝ)*c := by unfold delta c;ring
        _ ≤ J.card*c := mul_le_mul_of_nonneg_right hj hc
        _ = ∑ _i ∈ J, c := by simp
        _ ≤ ∑ i ∈ J, rate f*x i*(w e:ℝ) := by
          apply sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 hp)
            (NNReal.coe_nonneg _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
          mul_nonneg (mul_nonneg hp (hx i)) (NNReal.coe_nonneg _))
    rw [List.toFinset_cons,totalWeight,sum_insert hr,NNReal.coe_add,mul_add]
    apply le_trans (add_le_add hsum (ih hnd))
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => gain (hb.subset i) he hr

theorem cap (hb : Cover G A H q T) (ht : 1 < t) (hn : R.Nodup)
    (ho : R.Pairwise (fun e d => w d ≤ w e)) (ha : R.toFinset ⊆ A) (i : Fin (q+1)) :
    phi G w t f H (T i) R ≤ extremalLightness n ((t+1:ℝ≥0):ℝ)*(totalWeight w (T i):ℝ) := by
  let L := extremalLightness n ((t+1:ℝ≥0):ℝ)*(totalWeight w (T i):ℝ)
  have h (S : Ids m) : price G w t H (T i) S R ≤ L := by
    have hu : residual G w t (T i) S R \ H ⊆ A \ H := by
      apply sdiff_subset_sdiff _ Subset.rfl
      exact (res_sub _ _).trans (union_subset ((hb.subset i).trans hb.seed)
        (inter_subset_right.trans ha))
    have hh := charge hb i (show 2 < t+1 by linarith)
      (hn.filter (fun e => decide (e ∈ S))) (ho.filter _) (residual G w t (T i) S R \ H)
      (by unfold residual;apply subset_of_eq;congr 2 <;> exact Subsingleton.elim _ _)
      (by convert hu using 3)
    rw [Fintype.card_fin] at hh
    exact hh
  have hh := sum_le_sum (s:=univ) (fun S _ =>
    mul_le_mul_of_nonneg_left (h S) ((coinLaw m f).nonneg S))
  rw [← sum_mul,(coinLaw m f).total,one_mul] at hh
  exact hh

end LightEFTSpanners.NativeWeighted.Layers.Sampler
