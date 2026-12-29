import Notes.Measurable

noncomputable section
namespace Notes.ContinuousCase
open MeasureTheory Finset
open scoped Classical unitInterval

variable {α : Type*}

/-- Supremum suffices, even if no extremizing rectangle has been chosen. -/
theorem sum_sup_le (s : Finset α) (v : α → Set ℝ) (hne : ∀ i, (v i).Nonempty)
    (C : ℝ) (h : ∀ f : α → ℝ, (∀ i ∈ s, f i ∈ v i) → ∑ i ∈ s, f i ≤ C) :
    ∑ i ∈ s, sSup (v i) ≤ C := by
  induction s using Finset.induction_on generalizing C with
  | empty => simpa using h (fun _ => 0) (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi, ← le_sub_iff_add_le]
    refine csSup_le (hne i) fun x hx => ?_
    rw [le_sub_comm]
    apply ih
    intro f hf
    have he : ∀ j ∈ insert i s, Function.update f i x j ∈ v j := by
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa using hx
      · simpa [hji] using hf j ((mem_insert.mp hj).resolve_left hji)
    have hh := h _ he
    rw [sum_insert hi, Function.update_self, add_comm, ← le_sub_iff_add_le] at hh
    refine le_trans (le_of_eq ?_) hh
    exact sum_congr rfl fun j hj => (Function.update_of_ne (by rintro rfl; contradiction) _ _).symm

theorem signed_norm (s : Finset α) (q : α → Block) (a : α → ℝ)
    (ha : ∀ i ∈ s, |a i| = 1)
    (hd : (↑s : Set α).PairwiseDisjoint (fun i => region (q i))) :
    ‖∑ i ∈ s, a i • ind (q i)‖ ≤ 1 := by
  suffices ‖∑ i ∈ s, a i • ind (q i)‖ ^ 2 ≤ 1 by nlinarith
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  calc
    _ = ∑ i ∈ s, volume.real (region (q i)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [inner_sum,sum_eq_single_of_mem i hi]
      · rw [real_inner_smul_left,real_inner_smul_right,ind_dot,Set.inter_self,← mul_assoc,
            ← sq,← sq_abs,ha i hi]
        ring
      intro j hj hne
      rw [real_inner_smul_left,real_inner_smul_right,ind_dot,
          Set.disjoint_iff_inter_eq_empty.mp (hd hi hj hne.symm)]
      simp
    _ ≤ _ := by
      rw [← measureReal_biUnion_finset hd (fun i _ => meas (q i))]
      exact measureReal_le_one

def peakSet (R : H) (p : Block) : Set ℝ :=
  {x | ∃ q, Sub q p ∧ x = |inner ℝ (ind q) R|}

theorem peak_nonempty (R : H) (p : Block) : (peakSet R p).Nonempty :=
  ⟨_,p,⟨Set.Subset.rfl,Set.Subset.rfl⟩,rfl⟩

theorem peak_bound (R : H) (p : Block) : BddAbove (peakSet R p) := by
  refine ⟨‖R‖,?_⟩
  rintro _ ⟨q,_,rfl⟩
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ind_bound _))

def normK (k : ℕ) (R : H) := (hilbertGeom H).restricted (atomic atoms) k R

theorem orthogonal (R : H) (s : Finset α) (p : α → Block)
    (hd : (↑s : Set α).PairwiseDisjoint (fun i => region (p i)))
    {k : ℕ} (hk : s.card ≤ k) :
    ∑ i ∈ s, sSup (peakSet R (p i)) ≤ normK k R := by
  refine sum_sup_le s (fun i => peakSet R (p i)) (fun i => peak_nonempty _ _) _ ?_
  intro f hf
  have hq : ∀ i ∈ s, ∃ q, Sub q (p i) ∧ f i = |inner ℝ (ind q) R| := hf
  let : Nonempty Block := ⟨(⟨∅,MeasurableSet.empty⟩,⟨∅,MeasurableSet.empty⟩)⟩
  choose! q hs he using hq
  let a (i : α) : ℝ := if 0 ≤ inner ℝ (ind (q i)) R then 1 else -1
  have ha : ∀ i ∈ s, |a i| = 1 := by intro i _; unfold a; split <;> norm_num
  have hdis : (↑s : Set α).PairwiseDisjoint (fun i => region (q i)) := by
    intro i hi j hj hne
    exact (hd hi hj hne).mono (Set.prod_mono (hs i hi).1 (hs i hi).2)
      (Set.prod_mono (hs j hj).1 (hs j hj).2)
  let M := ∑ i ∈ s, a i • ind (q i)
  have hm : Cost atoms k M :=
    .mono hk (cost_sum atoms s _ fun i _ => Cost.one (a := ind (q i)) (Set.mem_range_self _) _)
  have hn : (hilbertGeom H).size M ≤ 1 := by
    change √(inner ℝ M M) ≤ 1
    rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact signed_norm s q a ha hdis
  calc
    _ = inner ℝ M R := by
      unfold M
      rw [sum_inner]
      refine sum_congr rfl fun i hi => ?_
      rw [he i hi,real_inner_smul_left]
      unfold a
      split
      · rename_i h
        rw [abs_of_nonneg h,one_mul]
      · rename_i h
        rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
    _ ≤ _ := (le_abs_self _).trans (((hilbertGeom H).test (atomic atoms) hm R).trans
      (mul_le_of_le_one_right (Geometry.restricted_nn ..) hn))
end Notes.ContinuousCase
