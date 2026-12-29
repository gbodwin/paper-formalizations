import ParallelClip
namespace LightEFTSpanners.NativeWeighted.Clip
open Finset
open scoped NNReal
variable {V E : Type*}

/-- Uniform clipping for identified copies. All failed IDs stay in the original
universe. A clipped instance retains the same q-optimum, and its spanners
transfer at no change in stretch for every f ≤ q. -/
theorem bounded_copies (G : Graph V E) (w : E → ℝ≥0) (A : Finset E) (q : ℕ) :
    ∃ B : Finset E, B ⊆ A ∧
      (∀ u v : V, ∀ D ⊆ B, (∀ d ∈ D, G.IsLink d u v) → D.card ≤ q+1) ∧
      minimumPreserverWeight G w B q = minimumPreserverWeight G w A q ∧
      ∀ f ≤ q, ∀ t H, IsEFTSpanner G w B H f t → IsEFTSpanner G w A H f t := by
  classical
  obtain ⟨B,hB,hm,hc⟩ := clip G w A q
  refine ⟨B,hB.1,?_,hm,fun _ hf _ _ h => lift hB hf h⟩
  intro u v D hs hl
  by_contra! hb
  obtain ⟨e,he,hmax⟩ := D.exists_max_image w (card_pos.mp (by omega))
  apply hc e (hs he) (D.erase e)
  refine ⟨erase_subset_erase _ hs,by have := card_erase_add_one he; omega,?_⟩
  intro d hd
  have hd' := (mem_erase.mp hd).2
  exact ⟨hmax d hd',fun _ _ l => (hl d hd').isLink_iff.mpr
    ((hl e he).eq_and_eq_or_eq_and_eq l)⟩

end LightEFTSpanners.NativeWeighted.Clip
