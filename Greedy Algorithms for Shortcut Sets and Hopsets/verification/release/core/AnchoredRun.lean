import AnchoredCache
import GreedyShortcuts.ChainForwardWork

namespace GreedyShortcuts.AnchoredCache
open Finset DirectedPaths ChainForwardScore FiniteExecutableGreedy
variable {n m : ℕ}
abbrev Pair (n : ℕ) := Fin n × Fin n

/-- One allocation of the filtered all-pairs table per active state.
The scans share the same table and carry the best score forward. -/
def execute (P : Prepared n m) (D : ℕ) : ℕ → Finset (Pair n) → WorkResult (Pair n)
  | 0, H => ⟨H, 0, 0, 0⟩
  | fuel+1, H =>
    if stopped P D H then ⟨H, 0, 1, 0⟩ else
      let A := cache P H
      let scan := scanWithWork (score P A) P.choices
      let next := match scan.1 with
        | none => H
        | some (e, _) => insert e H
      let rest := execute P D fuel next
      ⟨rest.edges, rest.scoreCalls + scan.2, rest.stopCalls + 1, rest.activeSteps + 1⟩

def result (P : Prepared n m) (D : ℕ) :=
  execute P D P.choices.toFinset.card ∅

variable (T : ChainDistance.Context (Fin n) (Fin m)) (edge : Fin n → Fin n → Bool)
  (he : ∀ u v, edge u v = true ↔ T.G u v)
  (ho : ∀ u v, u ≠ v → edge u v = true → u < v) (D : ℕ) (hD : 2 ≤ D)

include he ho hD
theorem execute_eq (fuel : ℕ) (H : Finset (Pair n)) (hH : H ⊆ candidates T.G) :
    let P := prepare T edge
    execute P D fuel H = runWithWork P.choices (potential P) (stopped P D) fuel H := by
  let P := prepare T edge
  let R := represents T edge ho he D hD
  induction fuel generalizing H with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : stopped P D H = true
    · simp only [execute,runWithWork,hs,↓reduceIte,P] at *
    let f := fun e => potential P (insert e H)
    have hx : select (score P (cache P H)) P.choices = select f P.choices := by
      apply select_congr_on
      intro e he'
      have hc : e ∈ candidates T.G := (R.choices_iff _).mp he'
      exact (score_eq T edge he ho H hH e hc).trans
        (potential_eq T edge ho he _ (Finset.insert_subset hc hH)).symm
    have hl := R.step_legal H hH
    change execute P D (fuel+1) H = runWithWork P.choices (potential P) (stopped P D) (fuel+1) H
    simp only [execute,runWithWork,hs,Bool.false_eq_true,↓reduceIte,scanWithWork_calls,scanWithWork_value,hx]
    change step P.choices (potential P) (stopped P D) H ⊆ candidates T.G at hl
    simp only [step,hs,Bool.false_eq_true,↓reduceIte] at hl
    unfold f at *
    change ∀ J ⊆ candidates T.G, execute P D fuel J = runWithWork P.choices (potential P) (stopped P D) fuel J at ih
    cases hh : select (fun e => potential P (insert e H)) P.choices with
    | none => simp only [Option.map_none,ih H hH]
    | some e =>
      rw [hh] at hl
      simp only [Option.map_some,ih _ hl]

theorem result_eq : result (prepare T edge) D = outputWithWork (prepare T edge) D :=
  execute_eq T edge he ho D hD _ _ (Finset.empty_subset _)

/-- Upper budget of dense relaxation slots plus (candidate, source, target)
cells. Includes reachability and stopping, excludes table assembly and output. -/
def slots (r : WorkResult (Pair n)) : ℕ :=
  (r.stopCalls + 1) * n^3 + r.activeSteps * n^4 + r.scoreCalls * n^2

theorem certified_run :
    let B := 2*(ChainDistance.Context.rankPopulationDecayFactor m*(n*m)/D^2+1)
    let r := result (prepare T edge) D
    r.edges = ChainExecutableGreedy.output T edge D ∧
    r.edges ⊆ candidates T.G ∧ T.stopped D r.edges ∧
    r.activeSteps = r.edges.card ∧ r.activeSteps ≤ B ∧
    slots r ≤ (B+2)*n^3 + 2*B*n^4 := by
  rw [result_eq T edge he ho D hD]
  let P := prepare T edge
  let r := outputWithWork P D
  let B := 2*(ChainDistance.Context.rankPopulationDecayFactor m*(n*m)/D^2+1)
  have hOld : r.edges = ChainExecutableGreedy.output T edge D :=
    outputWithWork_eq_legacy T edge he ho D hD
  obtain ⟨hLegal,hStop,_⟩ := outputWithWork_spec T edge he ho D hD
  have hActive : r.activeSteps = r.edges.card := outputWithWork_activeSteps_eq_card T edge he ho D hD
  have hb : r.activeSteps ≤ B := by
    rw [hActive,hOld]
    exact ChainExecutableGreedy.output_card_population_halving T edge he D hD
  refine ⟨hOld,hLegal,hStop,hActive,hb,?_⟩
  have hCalls : r.scoreCalls = r.activeSteps * P.choices.length := (outputWithWork_calls T edge D).1
  have hs : r.stopCalls ≤ r.activeSteps+1 :=
    runWithWork_stopCalls_le P.choices (potential P) (stopped P D) P.choices.toFinset.card ∅
  have hc : r.scoreCalls ≤ B*(n*n) := by
    rw [hCalls]
    exact Nat.mul_le_mul hb (choices_length_le T edge)
  calc
    slots r ≤ (B+2)*n^3 + B*n^4 + B*(n*n)*n^2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hb))
        (Nat.mul_le_mul_right _ hc)
    _ = _ := by ring
end GreedyShortcuts.AnchoredCache
