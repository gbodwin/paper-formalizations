import GreedyShortcuts.ChainForwardScore
import GreedyShortcuts.FiniteExecutableGreedyWork
import GreedyShortcuts.ChainExecutablePopulationHalving

/-! Count the score and stopping calls of the cached original-objective
runner, and bound the relaxation slots under those calls. This count
is separate from work to construct and serialize its matrices. -/

namespace GreedyShortcuts.ChainForwardScore

open Finset DirectedPaths FiniteExecutableGreedy

variable {n m : ℕ}

def outputWithWork (P : Prepared n m) (D : ℕ) : WorkResult (Fin n × Fin n) :=
  runWithWork P.choices (potential P) (stopped P D) P.choices.toFinset.card ∅

theorem outputWithWork_edges (P : Prepared n m) (D : ℕ) :
    (outputWithWork P D).edges = output P D :=
  runWithWork_edges ..

theorem choices_length_le (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) : (prepare T edge).choices.length ≤ n*n := by
  unfold prepare
  apply (List.length_filter_le _ _).trans
  simp [List.length_flatMap]

theorem outputWithWork_calls (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (D : ℕ) :
    let result := outputWithWork (prepare T edge) D
    result.scoreCalls = result.activeSteps * (prepare T edge).choices.length ∧
      result.scoreCalls ≤ n^4 ∧ result.stopCalls ≤ n^2 := by
  let P := prepare T edge
  let r := outputWithWork P D
  have h := runWithWork_calls P.choices (potential P) (stopped P D) P.choices.toFinset.card ∅
  obtain ⟨hscore, hrounds, hstops⟩ := h
  have hchoice : P.choices.length ≤ n*n := choices_length_le T edge
  have hfuel : P.choices.toFinset.card ≤ n*n := (List.toFinset_card_le _).trans hchoice
  have hn : r.activeSteps ≤ n*n := hrounds.trans hfuel
  refine ⟨hscore, ?_, ?_⟩
  · change r.scoreCalls = r.activeSteps * P.choices.length at hscore
    change r.scoreCalls ≤ n^4
    rw [hscore, show n^4 = (n*n)*(n*n) by ring]
    exact Nat.mul_le_mul hn hchoice
  · change r.stopCalls ≤ n^2
    rw [pow_two]
    exact Nat.le_trans hstops hfuel

/-- A raw score always sweeps all source rows and a stopping test may
short circuit. The extra block is the one-time original reach table. -/
def relaxationSlotBudget (n : ℕ) (r : WorkResult (Fin n × Fin n)) : ℕ :=
  (r.scoreCalls+r.stopCalls+1)*n*FiniteDAGForwardDP.relaxSlots n n

theorem output_relaxationSlotBudget (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (D : ℕ) :
    relaxationSlotBudget n (outputWithWork (prepare T edge) D) ≤ n^7+n^5+n^3 := by
  obtain ⟨_, hScore, hStop⟩ := outputWithWork_calls T edge D
  unfold relaxationSlotBudget
  rw [FiniteDAGForwardDP.relaxSlots_eq n n le_rfl]
  have hCalls := Nat.add_le_add_right (Nat.add_le_add hScore hStop) 1
  exact (Nat.mul_le_mul_right (n*n) (Nat.mul_le_mul_right n hCalls)).trans_eq (by ring)

theorem outputWithWork_spec (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (horder : ∀ u v, u ≠ v → edge u v = true → u < v) (D : ℕ) (hD : 2 ≤ D) :
    let result := outputWithWork (prepare T edge) D
    result.edges ⊆ candidates T.G ∧ T.stopped D result.edges ∧
      relaxationSlotBudget n result ≤ n^7+n^5+n^3 := by
  obtain ⟨hlegal, hstop⟩ := output_spec T edge horder he D hD
  simp only [outputWithWork_edges]
  exact ⟨hlegal, hstop, output_relaxationSlotBudget T edge D⟩

/-- The measured runner retains the exact earlier executable tie policy,
so its output inherits every checked size and hop guarantee of that run. -/
theorem outputWithWork_eq_legacy (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (horder : ∀ u v, u ≠ v → edge u v = true → u < v) (D : ℕ) (hD : 2 ≤ D) :
    (outputWithWork (prepare T edge) D).edges = ChainExecutableGreedy.output T edge D := by
  have hPrepared := represents T edge horder he D hD
  rw [choices_eq T edge horder] at hPrepared
  rw [outputWithWork_edges, output, runUntil_eq_run, ChainExecutableGreedy.output,
    choices_eq T edge horder]
  exact run_eq_of_representations hPrepared (ChainExecutableGreedy.represents T edge he D hD) _

theorem outputWithWork_activeSteps_eq_card (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (horder : ∀ u v, u ≠ v → edge u v = true → u < v) (D : ℕ) (hD : 2 ≤ D) :
    let r := outputWithWork (prepare T edge) D
    r.activeSteps = r.edges.card := by
  let P := prepare T edge
  let F := represents T edge horder he D hD
  have h := runWithWork_card F P.choices.toFinset.card ∅ (Finset.empty_subset _)
  simp only [Finset.card_empty, Nat.zero_add] at h
  exact h.symm

/-- Use the proved weaker unrestricted cardinality bound to count the
actual comparisons and tested source rows at any cutoff D ≥ 2. -/
theorem output_relaxationSlotBudget_population (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (horder : ∀ u v, u ≠ v → edge u v = true → u < v) (D : ℕ) (hD : 2 ≤ D) :
    let B := 2*(ChainDistance.Context.rankPopulationDecayFactor m*(n*m)/D^2+1)
    relaxationSlotBudget n (outputWithWork (prepare T edge) D) ≤ (B*(n*n+1)+2)*n^3 := by
  let B := 2*(ChainDistance.Context.rankPopulationDecayFactor m*(n*m)/D^2+1)
  let P := prepare T edge
  let r := outputWithWork P D
  have hActive := outputWithWork_activeSteps_eq_card T edge he horder D hD
  have hOld := outputWithWork_eq_legacy T edge he horder D hD
  have hBound : r.activeSteps ≤ B := by
    change r.activeSteps = r.edges.card at hActive
    change r.edges = ChainExecutableGreedy.output T edge D at hOld
    rw [hActive, hOld]
    exact ChainExecutableGreedy.output_card_population_halving T edge he D hD
  obtain ⟨hCalls, _, _⟩ := outputWithWork_calls T edge D
  have hScore : r.scoreCalls ≤ B*(n*n) := by
    change r.scoreCalls = r.activeSteps * P.choices.length at hCalls
    rw [hCalls]
    exact Nat.mul_le_mul hBound (choices_length_le T edge)
  have hStop : r.stopCalls ≤ B+1 :=
    (runWithWork_stopCalls_le P.choices (potential P) (stopped P D) P.choices.toFinset.card ∅).trans
      (Nat.add_le_add_right hBound 1)
  change relaxationSlotBudget n r ≤ (B*(n*n+1)+2)*n^3
  unfold relaxationSlotBudget
  rw [FiniteDAGForwardDP.relaxSlots_eq n n le_rfl]
  have hCount := Nat.add_le_add_right (Nat.add_le_add hScore hStop) 1
  exact (Nat.mul_le_mul_right (n*n) (Nat.mul_le_mul_right n hCount)).trans_eq (by ring)

end GreedyShortcuts.ChainForwardScore
