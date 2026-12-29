import RoundSystem
import ParallelBound
namespace LightEFTSpanners.NativeWeighted.Layers
open Finset
open scoped NNReal
variable {V E : Type*} [Fintype E] [Fintype V]
variable {G : Graph V E} {w : E → ℝ≥0} {A H : Finset E} {q : ℕ}
variable {T : Fin (q+1) → Finset E} {t : ℝ≥0} {es : List E}
variable {step : Fin (q+1) → Finset E → Finset E}
attribute [local instance] Classical.propDecidable

theorem light (hb : Cover G A H q T) (ho : Order w A es) (hs : CorrectStep G w t T es step)
    (ht : 2 < t+1) :
    (totalWeight w (run H step (q+1)) : ℝ) ≤
      (1+2*extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ))*(totalWeight w H : ℝ) := by
  classical
  let L := extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ)
  have hL : 0 ≤ L := extremalLightness_nonneg _ (by exact_mod_cast ht)
  let U := fun i : Fin (q+1) => step i (run H step i.val) \ H
  have cost (i : Fin (q+1)) : (totalWeight w (U i) : ℝ) ≤ L*(totalWeight w (T i) : ℝ) := by
    have hn : (remaining es (run H step i.val)).Nodup := ho.unique.filter _
    have hpair : (remaining es (run H step i.val)).Pairwise (fun e d => w d ≤ w e) :=
      ho.sorted.filter _
    apply charge hb i ht hn hpair (U i)
    · unfold U; rw [hs]
    · intro e he
      obtain ⟨hm,hn'⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨(fresh hb ho hs i hm hn').1,hn'⟩
  have bound (n : ℕ) (hn : n ≤ q+1) : (totalWeight w (run H step n) : ℝ) ≤
      (totalWeight w H : ℝ) + ∑ i ∈ univ.filter (fun i : Fin (q+1) => i.val < n),
        (totalWeight w (U i) : ℝ) := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      let i : Fin (q+1) := ⟨n,hn⟩
      let S := univ.filter (fun j : Fin (q+1) => j.val < n)
      have hs' : univ.filter (fun j : Fin (q+1) => j.val < n+1) = insert i S := by
        ext j
        simp only [S,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff,i]
        omega
      have hsub : run H step (n+1) ⊆ run H step n ∪ U i := by
        rw [run_succ,dite_eq_left (show n < q+1 from hn)]
        intro e he
        rcases mem_union.mp he with h|h
        · exact mem_union_left _ h
        · by_cases he' : e ∈ H
          · exact mem_union_left _ (seed_in step H n he')
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h,he'⟩)
      have hwn : (totalWeight w (run H step (n+1)) : ℝ) ≤
          (totalWeight w (run H step n) : ℝ) + (totalWeight w (U i) : ℝ) := by
        exact_mod_cast native_weight_cover w _ _ _ hsub
      rw [hs',sum_insert (show i ∉ S by simp [S,i]),add_comm (totalWeight w (U i) : ℝ),← add_assoc]
      exact hwn.trans (add_le_add (ih (by omega)) le_rfl)
  have h := bound (q+1) le_rfl
  rw [filter_true_of_mem (fun i _ => i.isLt)] at h
  have hb' : (∑ i, (totalWeight w (T i) : ℝ)) ≤ 2*(totalWeight w H : ℝ) := by
    exact_mod_cast forest_weight_le_two_seed w H T hb.subset hb.load
  have hc := sum_le_sum (fun i (_ : i ∈ univ) => cost i)
  rw [← mul_sum] at hc
  apply h.trans
  calc
    _ ≤ (totalWeight w H : ℝ) + L*(2*(totalWeight w H : ℝ)) :=
      add_le_add le_rfl (hc.trans (mul_le_mul_of_nonneg_left hb' hL))
    _ = _ := by unfold L;ring

theorem guarantee {f : ℕ} (hf : 2*f ≤ q) (ht : 1 < t)
    (hb : Cover G A H q T) (ho : Order w A es) (hs : CorrectStep G w t T es step)
    {c : ℝ} (hcost : (totalWeight w H : ℝ) ≤ c*(minimumPreserverWeight G w A q : ℝ)) :
    IsEFTSpanner G w A (run H step (q+1)) f t ∧
    (totalWeight w (run H step (q+1)) : ℝ) ≤
      (1+2*extremalLightness (Fintype.card V) ((t+1:ℝ≥0):ℝ))*c*
        (minimumPreserverWeight G w A q : ℝ) := by
  have ht' : 2 < t+1 := by linarith
  have hL := extremalLightness_nonneg (Fintype.card V) (show (2:ℝ) < ((t+1:ℝ≥0):ℝ) by exact_mod_cast ht')
  refine ⟨sound hb ho hs ht.le hf, (light hb ho hs ht').trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcost (by positivity)

end LightEFTSpanners.NativeWeighted.Layers
