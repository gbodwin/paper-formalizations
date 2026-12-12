import LightEFTSpanners.CorrectedFairWord
import LightEFTSpanners.BernoulliFlagLaw
import LightEFTSpanners.CorrectedVotingAdaptiveConcentration

/-! Each identity, repetition and host gets its own word. The output law
matches the corrected paper's existing freshBatchLaw, scaled by the
probability that the entire fixed block succeeds. -/
namespace LightEFTSpanners.Fair
open Finset FiniteProbability BernoulliFlags CorrectedVoting MeasureTheory
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

abbrev Block (V J : Type*) (m b : ℕ) := J → Fin m → Sym2 V → Word b

def draw (V : Type*) [Fintype V] [DecidableEq V] (f b : ℕ) :
    Decoder (Sym2 V → Word b) (Finset (Sym2 V)) :=
  ((toss f b).batch (Sym2 V)).map selected

def fresh (V J : Type*) [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (f m b : ℕ) : Decoder (Block V J m b) (J → Fin m → Finset (Sym2 V)) :=
  ((draw V f b).batch (Fin m)).batch J

noncomputable def blockLaw (V J : Type*) [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (m b : ℕ) : Law (Block V J m b) :=
  productLaw (productLaw (productLaw (words b)))

attribute [local instance] Classical.propDecidable

private theorem select_law (f : ℕ) (hf : 2≤f) :
    (productLaw (J:=Sym2 V) (coin f hf)).map selected = bernoulliLaw f hf := by
  unfold Law.map Law.bind bernoulliLaw
  congr 1
  funext S
  rw [sum_eq_single (flags S)]
  · have h := productMass_eq (1/(f:ℝ)) (flags S)
    rw [selected_flags] at h
    simp only [Law.pure,selected_flags,ite_true,mul_one]
    exact h
  · intro v _ hv
    have hn : S ≠ selected v := fun he => hv (by rw [he,flags_selected])
    simp [Law.pure,hn]
  · simp

theorem draw_spec (f b : ℕ) (hf : 2≤f) :
    Simulates (draw V f b) (productLaw (words b)) (bernoulliLaw f hf)
      (rate f b ^ Fintype.card (Sym2 V)) := by
  rw [← select_law]
  exact (toss_simulates f b hf).batch.map selected

local instance : MeasurableSpace (Finset (Sym2 V)) := ⊤

private theorem pmf_recover {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Law α) :
    Law.ofMeasure p.toPMF.toMeasure = p := by
  cases p with
  | mk mass nonneg total =>
    unfold Law.ofMeasure
    congr 1
    funext x
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [Law.toPMF,PMF.ofFintype_apply,ENNReal.toReal_ofReal (nonneg _)]

private theorem fresh_law (f m : ℕ) (hf : 2≤f) :
    productLaw (J:=J) (productLaw (J:=Fin m) (bernoulliLaw (V:=V) f hf)) =
      freshBatchLaw f hf m := by
  let p := bernoulliLaw (V:=V) f hf
  let μ := testDrawMeasure (V:=V) f hf m
  have hin : productLaw (J:=Fin m) p = Law.ofMeasure μ := productLaw_measure p
  rw [hin,productLaw_measure]
  have he : (Law.ofMeasure μ).toPMF.toMeasure = μ := by
    ext S hS
    have hh := Law.prob_ofMeasure μ (fun x => x ∈ S)
    have hh' := Law.prob_ofMeasure (Law.ofMeasure μ).toPMF.toMeasure (fun x => x ∈ S)
    rw [pmf_recover] at hh'
    have eq : (Law.ofMeasure μ).toPMF.toMeasure.real S = μ.real S := hh'.symm.trans hh
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp eq
  change _ = Law.ofMeasure (Measure.pi (fun _ : J => μ))
  simp only [he]

theorem fresh_spec (f m b : ℕ) (hf : 2≤f) :
    Simulates (fresh V J f m b) (blockLaw V J m b) (freshBatchLaw f hf m)
      (rate f b ^ (Fintype.card (Sym2 V) * m * Fintype.card J)) := by
  rw [← fresh_law,pow_mul,pow_mul]
  have h := ((draw_spec (V:=V) f b hf).batch (J:=Fin m)).batch (J:=J)
  rw [Fintype.card_fin] at h
  exact h

end LightEFTSpanners.Fair
