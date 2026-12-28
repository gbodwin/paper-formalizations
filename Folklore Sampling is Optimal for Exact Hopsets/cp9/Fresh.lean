import Tail

namespace BH.Source
open MeasureTheory Finset Real

variable {Ω X : Type} [MeasurableSpace Ω]
noncomputable def hits (D : ℕ → Ω → ℝ) (L : ℕ) (ω : Ω) :=
  (range L).filter fun i => D i ω = 0

/-- The cylinder formulation of independence used here. Every measurable
event determined before draw t has the same fresh distribution. -/
def Past (draw : ℕ → Ω → X) (t : ℕ) (A : Set Ω) :=
  MeasurableSet A ∧ ∀ ω ω', (∀ i < t, draw i ω = draw i ω') → ω ∈ A → ω' ∈ A

theorem increasing_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (draw : ℕ → Ω → X) (bad : X → Prop) (f : X → ℝ)
    (D : ℕ → Ω → ℝ) (L : ℕ) (a n : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hn : 3 ≤ n)
    (start : ∀ ω ω', D 0 ω = D 0 ω')
    (meas : ∀ i, MeasurableSet {ω | D i ω = 0})
    (step : ∀ i ω, D (i+1) ω = D i ω + f (draw i ω))
    (inc : ∀ i ω, 0 ≤ f (draw i ω))
    (strict : ∀ i ω, bad (draw i ω) → 0 < f (draw i ω))
    (fresh : ∀ t, t+1 < L → ∀ A, Past draw t A →
      a*μ.real A ≤ μ.real (A ∩ {ω | bad (draw t ω)})) :
    μ.real {ω | 8*log n/a < ((hits D L ω).card:ℝ)} ≤ 1/n^8 := by
  have sub : ∀ ω, hits D L ω ⊆ range L := fun _ => filter_subset _ _
  have mono (ω) : Monotone (fun i => D i ω) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    exact le_add_of_nonneg_right (inc i ω)
  have contig : ∀ ω i j k, i ∈ hits D L ω → k ∈ hits D L ω → i ≤ j → j ≤ k → j ∈ hits D L ω := by
    intro ω i j k hi hk hij hjk
    obtain ⟨_,h₁⟩ := mem_filter.mp hi
    obtain ⟨hlt,h₂⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hjk (mem_range.mp hlt)),
      le_antisymm ((mono ω hjk).trans h₂.le) (h₁.ge.trans (mono ω hij))⟩
  have sameHistory (ω ω' : Ω) (t) (h : ∀ i < t, draw i ω = draw i ω') : D t ω = D t ω' := by
    induction t with
    | zero => exact start _ _
    | succ t ih =>
      rw [step,step,ih (fun i hi => h i (by omega)),h t (by omega)]
  have pm (i m : ℕ) : Past draw (i+m) (meet (hits D L) i m) := by
    constructor
    · have gm (j) : MeasurableSet {ω | j ∈ hits D L ω} := by
        by_cases hj : j < L
        · simpa [hits,hj] using meas j
        · simp [hits,hj]
      have eq : meet (hits D L) i m = {ω | i ∈ hits D L ω} ∩
          ((⋂ j ∈ range i, {ω | j ∈ hits D L ω}ᶜ) ∩ {ω | i+m ∈ hits D L ω}) := by
        ext ω
        simp only [meet,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,mem_range]
        exact and_congr_right fun _ => and_congr_left fun _ =>
          ⟨fun h j hj h' => (not_le_of_gt hj) (h j h'),fun h j hj => le_of_not_gt fun x => h j x hj⟩
      rw [eq]
      exact (gm _).inter ((MeasurableSet.biInter ((finite_toSet (range i)).countable) (fun j _ => (gm j).compl)).inter (gm _))
    · rintro ω ω' h ⟨hi,hmin,hmax⟩
      have same (j) (hj : j ≤ i+m) : j ∈ hits D L ω ↔ j ∈ hits D L ω' := by
        simp only [hits,mem_filter,sameHistory ω ω' j (fun u hu => h u (by omega))]
      refine ⟨(same _ (by omega)).mp hi,?_,(same _ le_rfl).mp hmax⟩
      intro j hj
      by_contra! hlt
      exact (not_le_of_gt hlt) (hmin j ((same j (by omega)).mpr hj))
  refine contiguous_tail μ L (hits D L) a n ha ha' hn sub contig (fun i m => (pm i m).1) ?_
  intro i m lt
  let A := meet (hits D L) i m
  let C := {ω | i+m+1 ∈ hits D L ω}
  have mc : MeasurableSet C := by simpa [C,hits,lt] using meas (i+m+1)
  have lower := fresh _ lt A (pm i m)
  have part : A ∩ {ω | bad (draw (i+m) ω)} ⊆ A \ C := by
    rintro ω ⟨h,b⟩
    refine ⟨h,?_⟩
    intro hc
    have hz := (mem_filter.mp h.2.2).2
    change i+m+1 ∈ hits D L ω at hc
    have hz' := (mem_filter.mp hc).2
    rw [step,hz,zero_add] at hz'
    exact (strict _ _ b).ne' hz'
  have ub := lower.trans (measureReal_mono part)
  have eq := measureReal_inter_add_sdiff (s:=A) mc (μ:=μ)
  change μ.real (A ∩ C) ≤ (1-a)*μ.real A
  linarith only [ub,eq]

end BH.Source
#print axioms BH.Source.increasing_tail
