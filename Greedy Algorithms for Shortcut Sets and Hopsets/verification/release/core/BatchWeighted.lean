import BatchRun
import GreedyShortcuts.WeightedGreedy
set_option synthInstance.maxSize 512
namespace GreedyShortcuts.Batch
open Finset DirectedPaths WeightedPaths
open LinearDistancePreservers.ConsistentTiebreaking
open scoped NNReal
variable {k : ℕ} {H : State k}
noncomputable def unitW (k : ℕ) : Node k → Node k → ℝ≥0 := fun _ _ => 1

theorem cost_rank (hH : H ⊆ candidates (graph k)) {x y : Node k} (p : DWalk x y)
    (hp : Allowed (augment (graph k) H) p) :
    (rank x : ℝ) + cost (augmentWeight (graph k) (unitW k) H) p = rank y := by
  induction p with
  | nil => simp
  | @cons x z y a p ih =>
    obtain ⟨h1,h2⟩ := (allowed_cons _ a p).mp hp
    have h : (rank x : ℝ) + augmentWeight (graph k) (unitW k) H x z = rank z := by
      by_cases hm : (x,z) ∈ H
      · have hr : Reachable (graph k) x z := ((mem_candidates _ _).mp (hH hm)).2
        rw [augmentWeight_of_mem _ _ hm,distance_eq _ _ hr]
        have hx := (graph_walk _ (minHopPath_spec _ (unitW k) _ _ hr).1.1).1
        unfold unitW at *
        rw [cost_unit]
        exact_mod_cast hx
      · have hg : graph k x z := h1.resolve_right hm
        rw [augmentWeight_of_not_mem _ _ hm]
        simp only [unitW,NNReal.coe_one]
        exact_mod_cast hg.1
    rw [cost_cons,← add_assoc,h]
    exact ih h2

theorem same_hops (hH : H ⊆ candidates (graph k)) {x y : Node k}
    (hr : Reachable (graph k) x y) :
    hopDistance (augment (graph k) H) (augmentWeight (graph k) (unitW k) H) x y =
      hopDist (augment (graph k) H) x y := by
  have h := reachable_augment _ H hr
  rw [hopDist_eq _ h]
  apply le_antisymm
  · apply hopDistance_le_of_shortest
    refine ⟨(canonical_optimal _ _ _ h).1,fun q hq => ?_⟩
    have h1 := cost_rank hH _ (canonical_optimal _ _ _ h).1
    have h2 := cost_rank hH q hq
    exact le_of_eq (add_left_cancel (h1.trans h2.symm))
  · rw [hopDistance_eq _ _ h]
    exact canonical_min_length _ h _ (minHopPath_spec _ _ _ _ h).1.1

theorem weighted_size (k : ℕ) :
    (WeightedGreedy.output (graph k) (unitW k) (beta k) (by unfold beta; omega)).card = k := by
  apply count (k:=k) (WeightedGreedy.system (graph k) (unitW k) (beta k)
    (by unfold beta; omega)) rfl
  intro H hH
  apply sum_congr rfl
  intro e he
  exact congrArg (GraphGreedy.contribution (beta k))
    (same_hops hH ((mem_candidates _ _).mp he).2)

theorem weighted_no_constant (C n₀ : ℕ) :
    ∃ k, n₀ ≤ Fintype.card (Node k) ∧ C * (Fintype.card (Node k))^2 <
      (WeightedGreedy.output (graph k) (unitW k) (beta k)
        (by unfold beta; omega)).card * (beta k)^2 := by
  obtain ⟨k,h1,h2⟩ := no_constant C n₀
  refine ⟨k,h1,?_⟩
  rw [weighted_size]
  rw [output_size] at h2
  exact h2
end GreedyShortcuts.Batch
