import Fidelity

/-! Completion of the measure spaces in the graphon statement. -/
noncomputable section
namespace Completion
open Notes Notes.ContinuousCase MeasureTheory Set
open scoped Classical unitInterval

def tests (W : I × I → ℝ) (p : Block) (c : ℝ) : Set ℝ :=
  {x | ∃ S T : Set I, S ⊆ p.1.val ∧ T ⊆ p.2.val ∧
    NullMeasurableSet S volume ∧ NullMeasurableSet T volume ∧
    x = |(∫ z in S ×ˢ T, W z) - c * (volume.real S * volume.real T)|}

def defect (W : I × I → ℝ) (p : Block) :=
  sInf (Set.range fun c => sSup (tests W p c))

theorem test_eq {W B : I × I → ℝ} (he : W =ᵐ[volume] B) (p : Block) (c : ℝ) :
    tests W p c = errors B p c := by
  have hi (S : Set (I × I)) : (∫ z in S, W z) = ∫ z in S, B z :=
    integral_congr_ae (ae_restrict_of_ae he)
  ext x
  constructor
  · rintro ⟨S,T,hs,ht,hS,hT,rfl⟩
    obtain ⟨U,hu,hU,eu⟩ := hS.exists_measurable_subset_ae_eq
    obtain ⟨V,hv,hV,ev⟩ := hT.exists_measurable_subset_ae_eq
    refine ⟨(⟨U,hU⟩,⟨V,hV⟩),⟨hu.trans hs,hv.trans ht⟩,?_⟩
    have hz : U ×ˢ V =ᵐ[volume] S ×ˢ T := Measure.set_prod_ae_eq eu ev
    rw [hi,← setIntegral_congr_set hz,← measureReal_congr eu,← measureReal_congr ev]
    rfl
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,_,hq.1,hq.2,q.1.property.nullMeasurableSet,q.2.property.nullMeasurableSet,
      by rw [hi]; rfl⟩

theorem theorem13 (W : I × I → ℝ) (hw : AEMeasurable W volume)
    (hb : ∀ᵐ z ∂volume, W z ∈ Set.Icc (0:ℝ) 1) {e : ℝ} (he : 0 < e) :
    (∃ P : Finset Cell, IsPartition P ∧ P.card ≤ tower (4 * rounds e) ∧
      ∑ p ∈ P ×ˢ P, defect W p ≤ e) ∧
    ∀ p : Block, (∀ c, IsGreatest (tests W p c) (sSup (tests W p c))) ∧
      IsLeast (Set.range fun c => sSup (tests W p c)) (defect W p) := by
  let B (z : I × I) := min (max (hw.mk W z) 0) 1
  have hm : Measurable B := (hw.measurable_mk.max measurable_const).min measurable_const
  have hv (z) : B z ∈ Set.Icc (0:ℝ) 1 := ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  have ha : W =ᵐ[volume] B := by
    filter_upwards [hw.ae_eq_mk,hb] with z hz h
    unfold B
    rw [← hz,max_eq_left h.1,min_eq_left h.2]
  have hd : defect W = discrepancy B := by
    funext p
    simp only [defect,discrepancy,test_eq ha]
  simp only [hd,test_eq ha]
  exact ⟨Notes.ContinuousCase.theorem13 B hm hv he,graphon_extrema B hm hv⟩

end Completion
