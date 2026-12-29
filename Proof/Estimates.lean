import IdLaw
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable

open MeasureTheory CorrectedSampling
local instance : MeasurableSpace (Ids m) := ⊤

abbrev Batch (m q a : ℕ) := Fin (q+1) → Fin a → Ids m
abbrev Tape (m q a l : ℕ) := Fin l → Batch m q a
noncomputable def batch (m q a f : ℕ) : Law (Batch m q a) :=
  productLaw (productLaw (coinLaw m f))

noncomputable def freq (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0)
    (B : Ids m) (e : Fin m) (U : Ids m) (x : Fin a → Ids m) :=
  (∑ j, if miss G w t B e (x j ∩ U) then (1:ℝ) else 0)/(a:ℝ)

def failure (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0) (f : ℕ)
    (B : Ids m) (e : Fin m) (U : Ids m) (x : Fin a → Ids m) :=
  1/16 < |freq G w t B e U x - truth G w t f B e U|

theorem measure_eq {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Law α) (P : α → Prop) :
    p.toPMF.toMeasure.real {x | P x} = p.prob P := by
  rw [← integral_indicator_one (Set.toFinite {x | P x}).measurableSet, Law.integral_toPMF]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [Set.indicator,h]

theorem tail (B U : Ids m) (ha : 0 < a) :
    (productLaw (coinLaw m f)).prob (failure G w t f B e U (a:=a)) ≤
      2*Real.exp (-(a:ℝ)/128) := by
  have h := CorrectedSampling.indicator_sample_tail (coinLaw m f).toPMF.toMeasure
    (fun S => miss G w t B e (S ∩ U)) a ha
  have hh : (coinLaw m f).prob (fun S => miss G w t B e (S ∩ U)) =
      truth G w t f B e U := by
    rw [← truth_full]
    apply sum_congr rfl
    intro S _
    split <;> simp
  rw [measure_eq,hh] at h
  rw [productLaw_measure]
  exact h

def bad (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0) (f : ℕ)
    (T : Fin (q+1) → Ids m) (e : Fin m) (U : Ids m) (x : Batch m q a) :=
  ∃ i ∈ univ, failure G w t f (T i) e U (x i)

theorem batch_bound (U : Ids m) (ha : 0 < a) :
    (batch m q a f).prob (bad G w t f T e U) ≤
      ((q+1:ℕ):ℝ)*(2*Real.exp (-(a:ℝ)/128)) := by
  unfold batch
  rw [productLaw_measure]
  have h := CorrectedSampling.batchLaw_bad_le (productLaw (J:=Fin a) (coinLaw m f)).toPMF.toMeasure
    (univ : Finset (Fin (q+1))) (fun i => failure G w t f (T i) e U)
    (2*Real.exp (-(a:ℝ)/128)) (fun i _ => by rw [measure_eq];exact tail _ _ ha)
  rw [card_univ,Fintype.card_fin] at h
  exact h

end LightEFTSpanners.NativeWeighted.Layers.Sampler
