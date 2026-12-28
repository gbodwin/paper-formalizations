import Fresh
import Split
import Projection

namespace BH.Source
open Finset MeasureTheory Real
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Difference between unshifted rows of two critical paths.
Each draw is uniform on (0,1), independently of all previous draws. -/
theorem lemma4 (draw : ℕ → Ω → ℝ) (x y : ℝ → ℤ) (d e : ℝ)
    (de : d < e) (small : e-d < 1)
    (hx : ∀ t ∈ Set.Ioo (0:ℝ) 1, |(x t:ℝ)+t-d| ≤ 1/2)
    (hy : ∀ t ∈ Set.Ioo (0:ℝ) 1, |(y t:ℝ)+t-e| ≤ 1/2)
    (ms : MeasurableSet {t ∈ Set.Ioo (0:ℝ) 1 | x t ≠ y t})
    (D : ℕ → Ω → ℝ) (L : ℕ) (n : ℝ) (hn : 3 ≤ n)
    (start : ∀ ω ω', D 0 ω = D 0 ω')
    (meas : ∀ i, MeasurableSet {ω | D i ω = 0})
    (step : ∀ i ω, D (i+1) ω = D i ω + ((y (draw i ω):ℝ) - x (draw i ω)))
    (support : ∀ i ω, draw i ω ∈ Set.Ioo (0:ℝ) 1)
    (iid : ∀ i, i+1 < L → ∀ A, Past draw i A →
      ∀ B : Set ℝ, MeasurableSet B → B ⊆ Set.Ioo 0 1 →
      μ.real (A ∩ {ω | draw i ω ∈ B}) = volume.real B * μ.real A) :
    μ.real {ω | 8*log n/(e-d) < ((hits D L ω).card:ℝ)} ≤ 1/n^8 := by
  let B := {t ∈ Set.Ioo (0:ℝ) 1 | x t ≠ y t}
  have sub : B ⊆ Set.Ioo 0 1 := fun _ ht => ht.1
  have le (i ω) : x (draw i ω) ≤ y (draw i ω) := by
    have h : (x (draw i ω):ℝ) < y (draw i ω) + (1:ℝ) := by
      linarith [(abs_le.mp (hx _ (support i ω))).2,(abs_le.mp (hy _ (support i ω))).1]
    rw [← Int.cast_one,← Int.cast_add,Int.cast_lt] at h
    omega
  refine increasing_tail μ draw (fun t => t ∈ B) (fun t => (y t:ℝ)-x t) D L (e-d) n
    (sub_pos.mpr de) small.le hn start meas step ?_ ?_ ?_
  · intro i ω
    exact sub_nonneg.mpr (Int.cast_le.mpr (le i ω))
  · intro i ω h
    exact sub_pos.mpr (Int.cast_lt.mpr (lt_of_le_of_ne (le i ω) h.2))
  intro i hi A hA
  rw [iid i hi A hA B ms sub]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have h := lemma3 d e de.le x y hx hy
  rw [min_eq_left small.le] at h
  have hf : volume B ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; simp) (measure_mono sub)
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp h

omit [MeasurableSpace Ω] in
/-- For gap ≥1 use a common tie-breaking rule, rounding upward at a half.
Without consistent tie-breaking the deterministic conclusion can fail on ties. -/
theorem lemma4_far (draw : ℕ → Ω → ℝ) (d e : ℝ) (large : 1 ≤ e-d)
    (D : ℕ → Ω → ℝ) (L : ℕ)
    (step : ∀ i ω, D (i+1) ω = D i ω +
      ((⌊e+1/2-draw i ω⌋:ℤ) - (⌊d+1/2-draw i ω⌋:ℤ) : ℝ)) (ω : Ω) :
    (hits D L ω).card ≤ 1 := by
  have inc : StrictMono (fun i => D i ω) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [step]
    apply lt_add_of_pos_right
    apply sub_pos.mpr
    linarith [Int.floor_le (d+1/2-draw i ω),Int.lt_floor_add_one (e+1/2-draw i ω)]
  apply card_le_one.mpr
  intro i hi j hj
  exact inc.injective (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm)

/-- D is the second-coordinate difference. The full intersection can only
be smaller. The law concerns the original draws before conditioning on fit. -/
theorem lemma11 (draw : ℕ → Ω → ℕ) (j k q : ℕ) (hj : j < k) (hk : k < q)
    (y : ℕ → ℝ) (up : ∀ t < q-1, y t < y (t+1))
    (D : ℕ → Ω → ℝ) (L : ℕ) (n : ℝ) (hn : 3 ≤ n)
    (start : ∀ ω ω', D 0 ω = D 0 ω')
    (meas : ∀ i, MeasurableSet {ω | D i ω = 0})
    (step : ∀ i ω, D (i+1) ω = D i ω +
       (if decide (draw i ω < j) ≠ decide (draw i ω < k)
        then y (draw i ω + 1) - y (draw i ω) else 0))
    (support : ∀ i ω, draw i ω < q-1)
    (iid : ∀ i, i+1 < L → ∀ A, Past draw i A →
      ∀ B : Finset ℕ, B ⊆ range (q-1) →
      μ.real (A ∩ {ω | draw i ω ∈ B}) = ((B.card:ℝ)/(q-1)) * μ.real A)
    (S : Ω → Finset ℕ) (meetY : ∀ ω, S ω ⊆ hits D L ω) :
    μ.real {ω | 8*q*log n/((k:ℝ)-j) < ((S ω).card:ℝ)} ≤ 1/n^8 := by
  let B := (range (q-1)).filter fun t => decide (t < j) ≠ decide (t < k)
  let a := ((k:ℝ)-j)/q
  have hl : (j:ℝ) < k := by exact_mod_cast hj
  have hu : (k:ℝ) < q := by exact_mod_cast hk
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ha : 0 < a := div_pos (sub_pos.mpr hl) hq
  have ha' : a ≤ 1 := (div_le_one hq).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have eq : 8*q*log n/((k:ℝ)-j) = 8*log n/a := by unfold a; rw [div_div_eq_mul_div]; ring
  rw [eq]
  apply le_trans _ (increasing_tail μ draw (fun t => t ∈ B) (fun t =>
    if decide (t < j) ≠ decide (t < k) then y (t+1)-y t else 0)
    D L a n ha ha' hn start meas step ?_ ?_ ?_)
  · refine measureReal_mono ?_ (measure_ne_top μ _)
    intro ω h
    change 8*log n/a < ((S ω).card:ℝ) at h
    exact lt_of_lt_of_le h (Nat.cast_le.mpr (card_le_card (meetY ω)))
  · intro i ω
    split
    · exact sub_nonneg.mpr (up _ (support i ω)).le
    · exact le_rfl
  · intro i ω h
    split
    · exact sub_pos.mpr (up _ (support i ω))
    · rename_i hn
      exact False.elim (hn (mem_filter.mp h).2)
  intro i hi A hA
  rw [iid i hi A hA B (filter_subset _ _)]
  exact mul_le_mul_of_nonneg_right (lemma10 j k q hj hk).2 measureReal_nonneg
end BH.Source
#print axioms BH.Source.lemma4
#print axioms BH.Source.lemma4_far
#print axioms BH.Source.lemma11
