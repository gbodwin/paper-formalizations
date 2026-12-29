import GreedyShortcuts.ChainReferenceObjective
import GreedyShortcuts.ChainExecutableGreedy

/-! The fixed-reference selector computes its own exact scores and takes
the first listed maximizing edge at every active step. -/
namespace GreedyShortcuts.ChainReferenceExecutable

open Finset DirectedPaths ChainFixedReference FiniteExecutableGreedy

variable {n m : ℕ} (T : ChainDistance.Context (Fin n) (Fin m))
variable (edge : Fin n → Fin n → Bool)

def trace (D : ℕ) : ℕ → Finset (Fin n × Fin n) :=
  let F := ChainReferenceObjective.freeze T edge
  let S := ChainExecutableObjective.demands T edge
  run (ChainExecutableGreedy.choices edge) (ChainReferenceObjective.potential edge F S)
    (ChainReferenceObjective.stopped edge F S D)

private theorem represents (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ) (hD : 4 ≤ D) :
    Represents (algorithm T (ChainComputedReference.priorities T) D hD)
      (ChainExecutableGreedy.choices edge)
      (ChainReferenceObjective.potential edge (ChainReferenceObjective.freeze T edge)
        (ChainExecutableObjective.demands T edge))
      (ChainReferenceObjective.stopped edge (ChainReferenceObjective.freeze T edge)
        (ChainExecutableObjective.demands T edge) D) where
  choices_iff := ChainExecutableGreedy.choices_iff T edge he
  score_eq := ChainReferenceObjective.potential_eq T edge he
  stopped_iff := ChainReferenceObjective.stopped_iff T edge he D

/-- The actual executable state sequence is one of the proved argmin traces. -/
def argminTrace (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ) (hD : 4 ≤ D) :
    ArgminTrace T (ChainComputedReference.priorities T) D where
  edges := trace T edge D
  empty := rfl
  freeze i hi :=
    let R := represents T edge he D hD
    R.step_of_stopped _ (R.run_legal i) hi
  active i hi := by
    let R := represents T edge he D hD
    obtain ⟨e, he, hstep, hmin⟩ := R.step_minimizes _ (R.run_legal i) hi
    refine ⟨e, he, hstep, ?_⟩
    intro f hf
    rw [show trace T edge D (i+1) = insert e (trace T edge D i) from hstep]
    exact hmin f hf

/-- If the number of chains is already within the cutoff, there are no
greedy insertions. Otherwise freeze the tables and use the early-exit loop. -/
def output (D : ℕ) : Finset (Fin n × Fin n) :=
  if m ≤ D then ∅ else
    let F := ChainReferenceObjective.freeze T edge
    let S := ChainExecutableObjective.demands T edge
    runUntil (ChainExecutableGreedy.choices edge) (ChainReferenceObjective.potential edge F S)
      (ChainReferenceObjective.stopped edge F S D) (2*(128*S.card/D^2+1)) ∅

theorem output_eq_budget_state (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ) :
    output T edge D = trace T edge D (budget T D) := by
  by_cases hm : m ≤ D
  · have hI : Fintype.card (Fin m) ≤ D := by simpa only [Fintype.card_fin] using hm
    have hs := stopped_of_chain_count T (ChainComputedReference.priorities T) D hI ∅
    have hcheck := (ChainReferenceObjective.stopped_iff T edge he D ∅ (empty_subset _)).mpr hs
    have hrun (i : ℕ) : trace T edge D i = ∅ := by
      induction i with
      | zero => rfl
      | succ i ih =>
        simp only [trace] at ih ⊢
        rw [run, ih]
        simp only [step, ite_eq_left hcheck]
    simp only [output, ite_eq_left hm, hrun]
  · simp only [output, ite_eq_right hm, trace, runUntil_eq_run, budget,
      ChainExecutableObjective.demands_eq T edge he]

theorem output_stopped (he : ∀ u v, edge u v = true ↔ T.G u v) (D : ℕ) (hD : 4 ≤ D) :
    stopped T (ChainComputedReference.priorities T) D (output T edge D) := by
  rw [output_eq_budget_state T edge he D]
  exact ArgminTrace.stopped_after_budget T (ChainComputedReference.priorities T) hD
    (argminTrace T edge he D hD)

end GreedyShortcuts.ChainReferenceExecutable
