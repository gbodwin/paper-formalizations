/-
Portions adapted from Mathlib.MeasureTheory.Measure.Decomposition.Hahn
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
Authors of the source proof: Johannes Hölzl, Loic Simon.
Modified to handle real-valued modular functions with measure-continuity bounds.
Distributed under the Apache License, Version 2.0. See Apache-2.0.txt.
-/
import Notes.Extrema

/-! Maximization of a modular set function continuous in the measure metric.
The tail-intersection argument follows the proof strategy in mathlib's
MeasureTheory.Measure.Decomposition.Hahn (Apache-2.0). -/
noncomputable section
namespace Notes.ContinuousCase
open MeasureTheory Filter Set
open scoped Classical unitInterval Topology

structure Regular (f : Set I → ℝ) (C : ℝ) : Prop where
  bound : ∀ s, MeasurableSet s → |f s| ≤ C
  modular : ∀ s t, MeasurableSet s → MeasurableSet t →
    f (s ∪ t) + f (s ∩ t) = f s + f t
  control : ∀ s t, MeasurableSet s → MeasurableSet t → s ⊆ t →
    |f s - f t| ≤ C * √(volume.real t - volume.real s)

variable {f : Set I → ℝ} {C : ℝ}

theorem Regular.converges (hf : Regular f C) (s : ℕ → Set I) (t : Set I)
    (hs : ∀ n, MeasurableSet (s n)) (ht : MeasurableSet t)
    (h : ∀ n, s n ⊆ t ∨ t ⊆ s n)
    (hm : Tendsto (fun n => volume.real (s n)) atTop (𝓝 (volume.real t))) :
    Tendsto (fun n => f (s n)) atTop (𝓝 (f t)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hg := ((hm.sub (tendsto_const_nhds (x := volume.real t))).abs.sqrt).const_mul C
  simp only [sub_self,abs_zero,Real.sqrt_zero,mul_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hg
  rw [Real.dist_eq]
  rcases h n with h | h
  · rw [abs_sub_comm (volume.real _), abs_of_nonneg (sub_nonneg.mpr (measureReal_mono h))]
    exact hf.control _ _ (hs n) ht h
  · rw [abs_sub_comm (f _), abs_of_nonneg (sub_nonneg.mpr (measureReal_mono h))]
    exact hf.control _ _ ht (hs n) h

theorem Regular.maximizer (hf : Regular f C) :
    ∃ s, MeasurableSet s ∧ ∀ t, MeasurableSet t → f t ≤ f s := by
  let R := f '' {s | MeasurableSet s}
  let M := sSup R
  have hb : BddAbove R := by
    refine ⟨C,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (le_abs_self _).trans (hf.bound s hs)
  have upper (s) (hs : MeasurableSet s) : f s ≤ M := le_csSup hb ⟨s,hs,rfl⟩
  have near (n : ℕ) : ∃ s, MeasurableSet s ∧ M - (1/2)^n ≤ f s := by
    have hm : M - (1/2)^n < M := sub_lt_self _ (by positivity)
    obtain ⟨_,⟨s,hs,rfl⟩,hn⟩ := exists_lt_of_lt_csSup
      (show R.Nonempty from ⟨_,(∅ : Set I),by simp,rfl⟩) hm
    exact ⟨s,hs,hn.le⟩
  choose s hs hv using near
  let u (m n : ℕ) := (Finset.Ico m (n+1)).inf s
  have hu (m n : ℕ) : MeasurableSet (u m n) := by
    simp only [u,Finset.inf_eq_iInf]
    exact MeasurableSet.biInter (to_countable _) fun i _ => hs i
  have sub {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) : u i l ⊆ u j k := by
    simp only [u,Finset.inf_eq_iInf]
    exact biInter_subset_biInter_left (Finset.Ico_subset_Ico hij (Nat.succ_le_succ hkl))
  have step (m n) (hmn : m ≤ n) :
      M - 2*(1/2)^m + (1/2)^n ≤ f (u m n) := by
    induction n,hmn using Nat.le_induction with
    | base =>
      simp only [u,Nat.Ico_succ_singleton,Finset.inf_singleton]
      linarith [hv m]
    | succ n h ih =>
      have eq : u m (n+1) = u m n ∩ s (n+1) := by
        unfold u
        rw [← Finset.insert_Ico_right_eq_Ico_add_one (Nat.le_succ_of_le h),
          Finset.inf_insert,inter_comm]
        rfl
      rw [eq]
      have hd := hf.modular _ _ (hu m n) (hs (n+1))
      have ht := upper _ ((hu m n).union (hs (n+1)))
      have hv' := hv (n+1)
      rw [pow_succ] at hv' ⊢
      linarith
  let a (m : ℕ) := ⋂ n, u m n
  have ha m : MeasurableSet (a m) := MeasurableSet.iInter (hu m)
  have ham : Monotone a := fun i j h => iInter_mono fun _ => sub h le_rfl
  have hlim : Tendsto (fun m => f (a m)) atTop (𝓝 (f (⋃ m, a m))) :=
    hf.converges _ _ ha (MeasurableSet.iUnion ha) (fun n => .inl (subset_iUnion a n))
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ham))
  have low m : M - 2*(1/2)^m ≤ f (a m) := by
    have hi : Antitone (u m) := fun _ _ h => sub le_rfl h
    apply ge_of_tendsto (hf.converges (u m) _ (hu m) (ha m)
      (fun n => .inr (iInter_subset (u m) n))
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
        (fun n => (hu m n).nullMeasurableSet) hi ⟨0,measure_ne_top _ _⟩)))
    filter_upwards [eventually_ge_atTop m] with n hn
    exact le_trans (le_add_of_nonneg_right (by positivity)) (step m n hn)
  have he : Tendsto (fun m : ℕ => M - 2*(1/2)^m) atTop (𝓝 M) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
    simpa using (ht.const_mul 2).const_sub M
  exact ⟨_,MeasurableSet.iUnion ha,fun t ht => (upper _ ht).trans
    (le_of_tendsto_of_tendsto' he hlim low)⟩

end Notes.ContinuousCase
