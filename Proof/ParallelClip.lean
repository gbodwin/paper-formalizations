import ParallelSwap

namespace LightEFTSpanners.NativeWeighted.Clip
open Finset
open scoped NNReal
variable {V E : Type*} {G : Graph V E} {w : E → ℝ≥0} {A B R D : Finset E}
variable {e : E} {q f : ℕ} {t : ℝ≥0}

theorem lift (h : IsEFTSpanner G w A B q 1) (hf : f ≤ q) (hR : IsEFTSpanner G w B R f t) :
    IsEFTSpanner G w A R f t := by
  refine ⟨hR.1.trans h.1,?_⟩
  intro F hF u v p
  obtain ⟨r,hr⟩ := h.2 F (hF.trans hf) u v p
  obtain ⟨s,hs⟩ := hR.2 F hF u v r
  rw [one_mul] at hr
  exact ⟨s,hs.trans (mul_le_mul_of_nonneg_left hr zero_le)⟩

theorem reverse_min (h : IsEFTSpanner G w A B q 1) :
    minimumPreserverWeight G w A q ≤ minimumPreserverWeight G w B q := by
  obtain ⟨R,hr,he,_⟩ := minimumPreserverWeight_attained G w B q
  obtain ⟨_,_,_,ha⟩ := minimumPreserverWeight_attained G w A q
  rw [← he]
  apply ha
  exact ⟨hr.1.trans h.1, fun F hf u v p => hr.2 F hf u v (h.connectivity.2 F hf u v p)⟩

variable [DecidableEq E]

theorem drop_min (h : Spare G w A q e D) :
    minimumPreserverWeight G w (A.erase e) q = minimumPreserverWeight G w A q := by
  apply le_antisymm _ (reverse_min (drop h))
  obtain ⟨R,hr,he,_⟩ := minimumPreserverWeight_attained G w A q
  obtain ⟨_,_,_,ha⟩ := minimumPreserverWeight_attained G w (A.erase e) q
  rw [← he]
  by_cases her : e ∈ R
  · by_cases hs : D ⊆ R
    · have hs' : Spare G w R q e D :=
        ⟨fun d hd => mem_erase.mpr ⟨(mem_erase.mp (h.sub hd)).1,hs hd⟩,h.count,h.links⟩
      have hh : IsConnectivityPreserver G (A.erase e) (R.erase e) q :=
        ⟨erase_subset_erase _ hr.1,fun F hf u v p => (drop hs').connectivity.2 F hf u v
          (hr.2 F hf u v ⟨p.some.mono (erase_subset _ _)⟩)⟩
      exact (ha _ hh).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => zero_le))
    · obtain ⟨d,hd,hn⟩ := not_subset.mp hs
      apply (ha _ (swap hr (h.links d hd) (h.sub hd) hn)).trans
      have hd' : d ∉ R.erase e := fun hm => hn (mem_erase.mp hm).2
      unfold totalWeight
      rw [sum_insert hd',add_comm,← sum_erase_add _ w her]
      exact add_le_add le_rfl (h.links d hd).1
  · exact ha R ⟨fun d hd => mem_erase.mpr ⟨by rintro rfl; contradiction,hr.1 hd⟩,
      fun F hf u v p => hr.2 F hf u v ⟨p.some.mono (erase_subset _ _)⟩⟩

theorem clip (G : Graph V E) (w : E → ℝ≥0) (A : Finset E) (q : ℕ) :
    ∃ B : Finset E, IsEFTSpanner G w A B q 1 ∧
      minimumPreserverWeight G w B q = minimumPreserverWeight G w A q ∧
      ∀ e ∈ B, ∀ D : Finset E, ¬ Spare G w B q e D := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ e ∈ A, ∃ D, Spare G w A q e D
    · obtain ⟨e,he,D,hD⟩ := h
      obtain ⟨B,hB,hm,hc⟩ := ih (A.erase e) (erase_ssubset he)
      exact ⟨B,lift (drop hD) le_rfl hB,hm.trans (drop_min hD),hc⟩
    · exact ⟨A,⟨Subset.rfl,fun _ _ _ _ p => ⟨p,by simp⟩⟩,rfl,fun e he D hd => h ⟨e,he,D,hd⟩⟩

end LightEFTSpanners.NativeWeighted.Clip
