import DirectedFlowCutGap.PotentialBandBreaks
import DirectedFlowCutGap.FloorFrequencyFamily

/-! The cutovers of a single potential give a short uniform edge family.
Thin integer frequencies down before selecting a uniform index. -/
namespace DirectedFlowCutGap.PotentialBandCut

open BinaryFractionalWalkOracle (graph)

variable {n period : Nat}
open scoped NNReal BigOperators

def shortShifts (potential : Fin n → Nat) (period : Nat) : List Nat :=
  FloorFrequencyFamily.family (breaks potential period) period (frequency potential period)

def shortFamily (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (period : Nat) :
    List (Finset (Fin n × Fin n)) :=
  (shortShifts potential period).map (cut A potential period)

theorem short_horizon (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) :
    0 < (shortFamily A potential period).length ∧
      (shortFamily A potential period).length ≤ 2*(n+1) := by
  have length := FloorFrequencyFamily.horizon (breaks potential period) (frequency potential period)
    positive (frequency_total potential period)
  have nonempty : 0 < (breaks potential period).card :=
    Finset.card_pos.mpr ⟨0,Finset.mem_insert_self ..⟩
  have capped := breaks_card potential period
  simpa only [shortFamily,shortShifts,List.length_map] using
    And.intro (nonempty.trans_le length.1) (length.2.trans (Nat.mul_le_mul_left 2 capped))

theorem short_cuts_demands (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (demands : Set (Fin n × Fin n))
    (separated : ∀ s t, (s,t) ∈ demands → Nonempty (SimplePath (graph A) s t) →
      potential s+period ≤ potential t)
    {X : Finset (Fin n × Fin n)} (included : X ∈ shortFamily A potential period) :
    X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X demands := by
  obtain ⟨shift,_,rfl⟩ := List.mem_map.mp included
  exact ⟨cut_edges A potential period shift,cut_demands A potential positive shift demands separated⟩

theorem short_edge_count (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (u v : Fin n) (mono : potential u ≤ potential v) :
    period*(shortFamily A potential period).countP (fun X => decide ((u,v) ∈ X)) ≤
      2*(shortFamily A potential period).length*(potential v-potential u) := by
  have quota := FloorFrequencyFamily.event_bound (breaks potential period) (frequency potential period)
    positive (frequency_total potential period) (fun shift => decide ((u,v) ∈ cut A potential period shift))
  simp only [decide_eq_true_eq] at quota
  rw [frequency_cut A potential positive u v] at quota
  unfold shortFamily
  simp only [List.countP_map,Function.comp_def,List.length_map,shortShifts]
  exact quota.trans (Nat.mul_le_mul_left _ (edge_count A potential positive u v mono))

theorem short_marginal (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (u v : Fin n) (mono : potential u ≤ potential v) (w : ℝ≥0)
    (step : ((potential v-potential u : Nat) : ℝ≥0) ≤ period*w) :
    let family := shortFamily A potential period
    ((family.countP (fun X => decide ((u,v) ∈ X)) : Nat) : ℝ≥0) ≤
      2*(family.length : ℝ≥0)*w := by
  dsimp only
  have count : (period : ℝ≥0)*
      ((shortFamily A potential period).countP (fun X => decide ((u,v) ∈ X)) : Nat) ≤
        2*((shortFamily A potential period).length : ℝ≥0)*(potential v-potential u : Nat) := by
    exact_mod_cast short_edge_count A potential positive u v mono
  have hp : (0 : ℝ≥0) < period := by exact_mod_cast positive
  apply (mul_le_mul_iff_right₀ hp).mp
  refine count.trans ((mul_le_mul_of_nonneg_left step (by positivity)).trans_eq ?_)
  ring

end DirectedFlowCutGap.PotentialBandCut
