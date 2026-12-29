import GreedyShortcuts.ChainLatestTailMultiplicity
import GreedyShortcuts.ChainLatestTailPhase

/-! Separate the demands above distance two from the one remaining
first-entry unit in each unsaturated uncovered source row. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset ChainFirst

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

noncomputable def aboveTwo (H : Finset (V × V)) : Finset (V × V) := by
  classical
  exact T.important.filter (fun st => 2 < T.distance H st.1 st.2)

theorem aboveTwo_antitone : Antitone T.aboveTwo := by
  classical
  intro H J hHJ st hst
  obtain ⟨hi,hfar⟩ := Finset.mem_filter.mp hst
  exact Finset.mem_filter.mpr ⟨hi,hfar.trans_le (T.distance_antitone st.1 st.2 hHJ)⟩

theorem excess_eq_above_two_add_uncovered (H : Finset (V × V)) :
    T.excessPotential H =
      (∑ st ∈ T.aboveTwo H, (T.distance H st.1 st.2-2))+(T.uncoveredUnsaturated H).card := by
  classical
  let gap := fun st : V × V => T.distance H st.1 st.2-2
  have hgap : (∑ st ∈ T.aboveTwo H, gap st) = ∑ st ∈ T.important, gap st := by
    rw [aboveTwo,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro st _
    dsimp only [gap]
    split_ifs <;> omega
  have hfirst : (T.uncoveredUnsaturated H).card = ∑ st ∈ T.important,
      (if label T.chains st.1 = none ∧ T.endpointFloor st.1 st.2 < T.distance H st.1 st.2
        then (1 : ℕ) else 0) := by
    simp [uncoveredUnsaturated,unsaturated,Finset.filter_filter,and_comm]
  rw [hgap,hfirst,excessPotential,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨s,t⟩ hst
  dsimp only [gap]
  obtain ⟨c,hc⟩ := T.important_covered hst
  by_cases hs : label T.chains s = none
  · have hf := T.floor_eq_one_of_uncovered_source hst hs
    simp only [hs,true_and,hf]
    split_ifs <;> omega
  · simp only [hs,false_and,ite_false,add_zero]
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp hs
    by_cases hdc : d = c
    · subst d
      have hsat := T.same_chain_saturated H (T.important_spec hst).1 hd hc
      simp [endpointFloor,hd,hc] at hsat
      simp [endpointFloor,hd,hc,hsat]
    · rw [T.endpointFloor_eq_two hd hc hdc]

private theorem cubed_excess_two_le (n : ℕ) : (n-2)^3 ≤ 6*Nat.choose n 3 := by
  rw [← show (3:ℕ).factorial = 6 by rfl,← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_one]
  calc
    _ = (n-2)*((n-2)*(n-2)) := by ring
    _ ≤ (n-2)*((n-1)*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

/-- Only demands above two enter the cubic average. The separate
first-entry count is the exact number of remaining low units. -/
theorem latestTail_exact_shift_cubed {H : Finset (V × V)} (hH : H ⊆ candidates T.G) (M : ℕ)
    (hcap : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) ≤ M) :
    (T.excessPotential H-(T.uncoveredUnsaturated H).card)^3 ≤
      6*(T.latestTailChoices H).card*(T.aboveTwo H).card^2*M := by
  classical
  let U := T.aboveTwo H
  let gap := fun st : V × V => T.distance H st.1 st.2-2
  have he := T.excess_eq_above_two_add_uncovered H
  have hA : T.excessPotential H-(T.uncoveredUnsaturated H).card = ∑ st ∈ U, gap st := by
    rw [he,Nat.add_sub_cancel]
  have hJ := pow_sum_le_card_mul_sum_pow (s := U) (f := gap) (fun _ _ => Nat.zero_le _) 2
  change (∑ st ∈ U, gap st)^3 ≤ U.card^2 * ∑ st ∈ U, (gap st)^3 at hJ
  have hsub : U ⊆ T.important := Finset.filter_subset _ _
  have hm : ∑ st ∈ U, (gap st)^3 ≤ 6*(T.latestTailChoices H).card*M := by
    calc
      _ ≤ ∑ st ∈ U, 6*Nat.choose (T.distance H st.1 st.2) 3 :=
        Finset.sum_le_sum (fun st _ => cubed_excess_two_le _)
      _ ≤ ∑ st ∈ T.important, 6*Nat.choose (T.distance H st.1 st.2) 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := by
        rw [← Finset.mul_sum,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (T.latestTail_binomial_moment hH M hcap)
  rw [hA]
  exact hJ.trans ((Nat.mul_le_mul_left _ hm).trans_eq (by dsimp only [U]; ring))

/-- The shifted moment can use the counts at any earlier state in the
same legal history. -/
theorem latestTail_initial_reserve_moment {H₀ H : Finset (V × V)} (h₀ : H₀ ⊆ H)
    (hH : H ⊆ candidates T.G) (M : ℕ)
    (hcap : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) ≤ M) :
    (T.excessPotential H-(T.uncoveredUnsaturated H₀).card)^3 ≤
      6*(T.latestTailChoices H₀).card*(T.aboveTwo H₀).card^2*M := by
  have hu := Finset.card_le_card (T.aboveTwo_antitone h₀)
  have hk := Finset.card_le_card (T.latestTailChoices_antitone h₀)
  have hreserve := Finset.card_le_card (T.uncoveredUnsaturated_antitone h₀)
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left hreserve _) 3).trans
    ((T.latestTail_exact_shift_cubed hH M hcap).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hk)
        (Nat.pow_le_pow_left hu 2))))

/-- The stricter moment gives a phase bound for all maximizing ties.
The three fixed inputs count comparisons, long demands, and
unsaturated demands in uncovered rows at the actual phase start. -/
theorem trace_stopped_latest_high (H : ℕ → Finset (V × V)) (Q R : ℕ)
    (hQ : 2 ≤ Q) (hR : 0 < R)
    (hlegal : ∀ i, H i ⊆ candidates T.G) (hmono : Monotone H)
    (hbest : ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i))) :
    let U := (T.aboveTwo (H 0)).card
    let K := (T.latestTailChoices (H 0)).card
    let reserve := (T.uncoveredUnsaturated (H 0)).card
    T.stopped Q (H (6*K/R^2+1 + (25*(R*U+reserve)/Q^2+1))) := by
  let U := (T.aboveTwo (H 0)).card
  let K := (T.latestTailChoices (H 0)).card
  let reserve := (T.uncoveredUnsaturated (H 0)).card
  apply T.trace_stopped_from_shifted_cubic H Q R U (6*K) reserve hQ hR hlegal hmono hbest
  intro i _ M hcap
  exact T.latestTail_initial_reserve_moment (hmono (Nat.zero_le i)) (hlegal i) M hcap

/-- The exact finite halving bound for a segment of the printed
algorithm, including the separate initial first-entry count. -/
theorem run_half_phase_stopped_latest_high (D : ℕ) (hD : 2 ≤ D) (L R start : ℕ)
    (hcut : D ≤ L/2) (hR : 0 < R) :
    let A := T.algorithm D hD
    let U := (T.aboveTwo (A.run start).1).card
    let K := (T.latestTailChoices (A.run start).1).card
    let reserve := (T.uncoveredUnsaturated (A.run start).1).card
    T.stopped (L/2) (A.run (start+(6*K/R^2+1 + (25*(R*U+reserve)/(L/2)^2+1)))).1 := by
  let A := T.algorithm D hD
  let H := fun i => (A.run (start+i)).1
  obtain ⟨hm,hb⟩ := T.run_segment_maximizes D (L/2) start hD hcut
  simpa only [H,Nat.add_zero,A] using
    T.trace_stopped_latest_high H (L/2) R (hD.trans hcut) hR
      (fun i => (A.run (start+i)).2) hm hb

end GreedyShortcuts.ChainDistance.Context
