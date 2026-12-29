import AnchoredRun
import ActiveCubic
import GreedyShortcuts.ChainHopCorrectness

namespace GreedyShortcuts.AnchoredCache
open Finset DirectedPaths ChainForwardScore FiniteExecutableGreedy ChainCover
open LinearDistancePreservers.ConsistentTiebreaking
variable {n m : ℕ}
variable (T : ChainDistance.Context (Fin n) (Fin m)) (edge : Fin n → Fin n → Bool)
  (he : ∀ u v, edge u v = true ↔ T.G u v)
  (ho : ∀ u v, u ≠ v → edge u v = true → u < v) (D : ℕ) (hD : 2 ≤ D)

include he ho hD in
theorem original_output (hN : n ≤ (D+1)^3) :
    let r := result (prepare T edge) D
    r.activeSteps ≤ 2*(2^126*T.important.card/D^2+1) := by
  have h := certified_run T edge he ho D hD
  dsimp only
  rw [h.2.2.2.1, h.1,ChainExecutableGreedy.output]
  exact (ChainExecutableGreedy.represents T edge he D hD).final_card_of_cubic_budget
    _ D _ (by omega) (by decide)
    (T.step_cubic_bounds_of_candidate D hD _ (T.active_candidate D hD (by simpa using hN)))

/- Direct bound on executable original greedy rounds, all output
edges, dense evaluation slots, and ordinary hops. The loose cover
factor permits integer rounding at the cube-root cutoff. -/
include he ho hD in
theorem original_algorithm (hN : n ≤ (D+1)^3) (hm : m ≤ 8*D^2)
    {U : ℕ} (hcover : IsCover T U) :
    let r := result (prepare T edge) D
    let B := 2^130*n+2
    r.edges = ChainExecutableGreedy.output T edge D ∧
    r.edges ⊆ candidates T.G ∧ T.stopped D r.edges ∧ r.activeSteps ≤ B ∧
    (T.base ∪ r.edges).card ≤ T.K*n+B ∧
    slots r ≤ (B+2)*n^3 + 2*B*n^4 ∧
    ∀ s t, Reachable T.G s t → ∃ p : DWalk s t,
      Allowed (augment T.G (T.base ∪ r.edges)) p ∧ p.length ≤ 2*U+5*D+4 := by
  let P := prepare T edge
  let r := result P D
  let B := 2^130*n+2
  obtain ⟨hold,hl,hs,hcard,_,_⟩ := certified_run T edge he ho D hD
  have hcount : T.important.card ≤ n*(8*D^2) :=
    (show T.important.card ≤ n*m from by simpa using T.important_card).trans
      (Nat.mul_le_mul_left n hm)
  have hb : r.activeSteps ≤ B := by
    apply (original_output T edge he ho D hD hN).trans
    have hdiv := Nat.div_le_div_right (c:=D^2) (Nat.mul_le_mul_left (2^126) hcount)
    rw [show 2^126*(n*(8*D^2)) = (2^129*n)*D^2 by ring,
      Nat.mul_div_cancel _ (pow_pos (by omega) _)] at hdiv
    dsimp only [B]
    omega
  refine ⟨hold,hl,hs,hb,?_,?_,fun _ _ hr => T.stopped_hop_bound hcover hl hs hr⟩
  · apply (Finset.card_union_le _ _).trans
    have hbase : T.base.card ≤ T.K*n := by
      simpa only [ChainDistance.Context.base,Fintype.card_fin] using ChainNormalization.union_card_le T.chains T.disjoint T.witnesses
    exact Nat.add_le_add hbase (hcard.symm.trans_le hb)
  · have heq : r = outputWithWork P D := result_eq T edge he ho D hD
    have hcalls : r.scoreCalls = r.activeSteps*P.choices.length := by
      rw [heq]; exact (outputWithWork_calls T edge D).1
    have hc : r.scoreCalls ≤ B*(n*n) := hcalls.trans_le
      (Nat.mul_le_mul hb (choices_length_le T edge))
    have ht : r.stopCalls ≤ r.activeSteps+1 := by
      rw [heq]
      exact runWithWork_stopCalls_le P.choices (potential P) (stopped P D) P.choices.toFinset.card ∅
    calc
      slots r ≤ (B+2)*n^3+B*n^4+B*(n*n)*n^2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_right _ hb)) (Nat.mul_le_mul_right _ hc)
      _ = _ := by ring
end GreedyShortcuts.AnchoredCache
