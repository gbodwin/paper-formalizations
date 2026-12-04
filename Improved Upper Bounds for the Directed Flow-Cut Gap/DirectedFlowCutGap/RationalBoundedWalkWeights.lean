import DirectedFlowCutGap.RationalDemandLightLayerGuard
import DirectedFlowCutGap.BoundedWalkLabels

/-! Rational bounded-walk labels for checking the amount of discarded length
on original demanded simple paths. -/

namespace DirectedFlowCutGap.RationalBoundedWalkWeights

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)

variable {n : ℕ}

/-- One row of upper labels for the given source and exact walk length. -/
def labels (A : Adjacency n) (w : Fin n × Fin n → ℚ≥0) (s : Fin n) : ℕ → Vector ℚ n :=
  BoundedWalkLabels.labels (fun e => A[e.1.val][e.2.val]) (fun e => (w e : ℚ)) (-(n : ℚ)) s

@[simp] theorem labels_source (A : Adjacency n) (w : Fin n × Fin n → ℚ≥0) (s : Fin n) :
    (labels A w s 0)[s.val] = 0 :=
  BoundedWalkLabels.labels_source ..

theorem labels_step (A : Adjacency n) (w : Fin n × Fin n → ℚ≥0)
    (s u v : Fin n) (i : ℕ) (edge : A[u.val][v.val] = true) :
    (labels A w s i)[u.val] + (w (u,v) : ℚ) ≤ (labels A w s (i+1))[v.val] :=
  BoundedWalkLabels.labels_step _ _ _ s u v i edge

/-- Check rational accumulated lengths at the designated target cells. -/
def accepts (A : Adjacency n) (w : Fin n × Fin n → ℚ≥0)
    (targets : Fin n → List (Fin n)) (budget : ℚ≥0) : Bool :=
  BoundedWalkLabels.accepts (fun e => A[e.1.val][e.2.val]) (fun e => (w e : ℚ)) targets (-(n : ℚ)) budget

theorem accepts_spec (A : Adjacency n) (w : Fin n × Fin n → ℚ≥0)
    (targets : Fin n → List (Fin n)) (budget : ℚ≥0) :
    accepts A w targets budget = true ↔
      ∀ s t, t ∈ targets s → ∀ i, i < n → (labels A w s i)[t.val] ≤ (budget : ℚ) :=
  BoundedWalkLabels.accepts_spec ..

/-- Acceptance bounds the actual sum along any simple path for a listed
source and target. The program may test additional walks with repetitions. -/
theorem path_weight_le_of_accepts (A : Adjacency n) (w : Fin n × Fin n → ℚ≥0)
    (targets : Fin n → List (Fin n)) (budget : ℚ≥0)
    (accepted : accepts A w targets budget = true)
    {s t : Fin n} (listed : t ∈ targets s) (p : SimplePath (graph A) s t) :
    p.edgeWeight (fun e => (w e : ℝ≥0)) ≤ (budget : ℝ≥0) := by
  let label (i : Fin (p.edgeLength+1)) : ℚ := (labels A w s i)[(p.vertex i).val]
  have length : p.edgeLength < n := by simpa using p.edgeLength_lt_card
  have step (i : Fin p.edgeLength) : (w (p.edgeAt i) : ℚ) ≤ label i.succ - label i.castSucc := by
    have localStep := labels_step A w s (p.vertex i.castSucc) (p.vertex i.succ) i (p.adjacent i)
    exact le_sub_iff_add_le.mpr (by simpa only [label, SimplePath.edgeAt, Fin.val_succ, Fin.val_castSucc,
      add_comm] using localStep)
  have bound : (∑ i : Fin p.edgeLength, (w (p.edgeAt i) : ℚ)) ≤
      ∑ i : Fin p.edgeLength, (label i.succ - label i.castSucc) :=
    Finset.sum_le_sum fun i _ => step i
  rw [Finset.sum_sub_distrib] at bound
  have start : label 0 = 0 := by simp [label, p.source_eq]
  have finish : label (Fin.last p.edgeLength) ≤ (budget : ℚ) := by
    simpa only [label, Fin.val_last, p.target_eq] using
      (accepts_spec A w targets budget).mp accepted s t listed p.edgeLength length
  have head := Fin.sum_univ_succ label
  have tail := Fin.sum_univ_castSucc label
  have total : (∑ i : Fin p.edgeLength, (w (p.edgeAt i) : ℚ)) ≤ (budget : ℚ) := by linarith
  rw [p.edgeWeight_eq_sum, ← NNRat.cast_sum]
  apply (NNRat.cast_le (K := ℝ≥0)).mpr
  exact_mod_cast total

end DirectedFlowCutGap.RationalBoundedWalkWeights
