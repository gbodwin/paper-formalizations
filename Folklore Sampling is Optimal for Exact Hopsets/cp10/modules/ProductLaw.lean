import Fresh
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Uniform
namespace BH.Source
open MeasureTheory Finset

abbrev Space (m : ℕ) (X : Type) := Fin (m+1) → X
variable {X Y : Type} [MeasurableSpace X] {m : ℕ}

noncomputable def law (m : ℕ) (μ : Measure X) : Measure (Space m X) :=
  Measure.pi fun _ => μ

instance lawProb (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (law m μ) := by
  unfold law
  infer_instance

def pick (m i : ℕ) : Fin (m+1) := if h : i < m+1 then ⟨i,h⟩ else 0

def draws (m : ℕ) (f : X → Y) (i : ℕ) (ω : Space m X) := f (ω (pick m i))

theorem fresh_coord (μ : Measure X) [IsProbabilityMeasure μ] (d : X)
    (f : X → Y) {i : ℕ} (hi : i < m+1)
    (A : Set (Space m X)) (ha : Past (draws m f) i A)
    (B : Set X) (hb : MeasurableSet B) :
    (law m μ).real (A ∩ {ω | ω (pick m i) ∈ B}) = μ.real B * (law m μ).real A := by
  let a := pick m i
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) a).symm
  let ν : Measure (Fin m → X) := Measure.pi fun _ => μ
  have pres : MeasurePreserving e (μ.prod ν) (law m μ) :=
    (measurePreserving_piFinSuccAbove (fun _ => μ) a).symm
  let C := {u : Fin m → X | e (d,u) ∈ A}
  have eq (x : X) (u : Fin m → X) : e (x,u) ∈ A ↔ u ∈ C := by
    have same (x y : X) (j : ℕ) (hj : j < i) :
        draws m f j (e (x,u)) = draws m f j (e (y,u)) := by
      have ne : pick m j ≠ a := by
        dsimp [a, pick]
        simp only [hi,lt_trans hj hi,↓reduceDIte]
        exact fun he => hj.ne (congrArg Fin.val he)
      obtain ⟨b,hb'⟩ := Fin.exists_succAbove_eq ne
      unfold draws
      rw [← hb']
      simp [e]
    exact ⟨ha.2 _ _ (same x d),ha.2 _ _ (same d x)⟩
  have eqA : e ⁻¹' A = Set.univ ×ˢ C := by
    ext ⟨x,u⟩
    exact (eq x u).trans (iff_of_eq (by simp))
  have eqB : e ⁻¹' (A ∩ {ω | ω (pick m i) ∈ B}) = B ×ˢ C := by
    ext ⟨x,u⟩
    change (e (x,u) ∈ A ∧ e (x,u) a ∈ B) ↔ (x ∈ B ∧ u ∈ C)
    rw [eq]
    simp [e,and_comm]
  have hs : MeasurableSet (A ∩ {ω | ω (pick m i) ∈ B}) := ha.1.inter (hb.preimage (measurable_pi_apply (pick m i)))
  unfold Measure.real
  rw [← pres.measure_preimage hs.nullMeasurableSet, ← pres.measure_preimage ha.1.nullMeasurableSet,
    eqB,eqA,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul,ENNReal.toReal_mul]

noncomputable def interval : Measure ℝ := volume.restrict (Set.Ioo 0 1)
instance intervalProb : IsProbabilityMeasure interval := by
  constructor
  simp [interval, Real.volume_Ioo]
noncomputable def clip (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then x else 1/2
theorem clip_in (x : ℝ) : clip x ∈ Set.Ioo (0:ℝ) 1 := by
  unfold clip
  split
  · assumption
  · constructor <;> norm_num
theorem clip_meas : Measurable clip :=
  Measurable.ite measurableSet_Ioo measurable_id measurable_const

theorem fresh_interval {i : ℕ} (hi : i < m+1) (A : Set (Space m ℝ))
    (ha : Past (draws m clip) i A) (B : Set ℝ) (hb : MeasurableSet B)
    (sub : B ⊆ Set.Ioo (0:ℝ) 1) :
    (law m interval).real (A ∩ {ω | draws m clip i ω ∈ B}) =
    volume.real B * (law m interval).real A := by
  have e : interval.real (clip ⁻¹' B) = volume.real B := by
    have eq : (clip ⁻¹' B) ∩ Set.Ioo 0 1 = B := by
      ext x
      by_cases h : x ∈ Set.Ioo (0:ℝ) 1
      · simp only [Set.mem_inter_iff,Set.mem_preimage,clip,(show 0 < x ∧ x < 1 from h),↓reduceIte,h,and_true]
      simp [h,show x ∉ B from fun hx => h (sub hx)]
    rw [Measure.real,interval,Measure.restrict_apply' measurableSet_Ioo,eq]
    rfl
  rw [← e]
  exact fresh_coord interval 0 clip hi A ha _ (hb.preimage clip_meas)

noncomputable def uniformFin (k : ℕ) : Measure (Fin (k+1)) :=
  (PMF.uniformOfFintype _).toMeasure

instance uniformProb (k : ℕ) : IsProbabilityMeasure (uniformFin k) := by
  unfold uniformFin
  infer_instance

theorem fresh_index {i k : ℕ} (hi : i < m+1) (A : Set (Space m (Fin (k+1))))
    (ha : Past (draws m Fin.val) i A) (B : Finset ℕ) (sub : B ⊆ range (k+1)) :
    (law m (uniformFin k)).real (A ∩ {ω | draws m Fin.val i ω ∈ B}) =
    (B.card:ℝ) / (k+1:ℝ) * (law m (uniformFin k)).real A := by
  classical
  let S := {a : Fin (k+1) | a.val ∈ B}
  have count : Fintype.card S = B.card := by
    let e : S ≃ ↥B :=
      ⟨fun a => ⟨a.val.val,a.property⟩, fun b => ⟨⟨b.val,mem_range.mp (sub b.property)⟩,b.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  have ms : MeasurableSet S := Set.toFinite S |>.measurableSet
  have prob : (uniformFin k).real S = B.card / (k+1:ℝ) := by
    rw [Measure.real,uniformFin,PMF.toMeasure_uniformOfFintype_apply S ms,count,
      Fintype.card_fin,ENNReal.toReal_div]
    rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one]
  rw [← prob]
  exact fresh_coord _ 0 Fin.val hi A ha S ms

end BH.Source
