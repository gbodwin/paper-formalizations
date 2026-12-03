import DirectedFlowCutGap.FastPotentialBandFamily
import DirectedFlowCutGap.PotentialFactorOne

/-! With exact nonnegative potential increments on the actual arcs, every
path length telescopes. Consequently endpoint separation alone certifies
all reachable threshold demands. -/
namespace DirectedFlowCutGap.PotentialBandCut

open BinaryFractionalWalkOracle (graph)

open scoped NNReal ENNReal BigOperators

variable {n period : Nat}

theorem path_weight (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (w : Fin n × Fin n → ℝ≥0)
    (monotone : ∀ e ∈ graphEdges (graph A), potential e.1 ≤ potential e.2)
    (exactLength : ∀ e ∈ graphEdges (graph A),
      (period : ℝ≥0)*w e = ((potential e.2-potential e.1 : Nat) : ℝ≥0))
    {s t : Fin n} (path : SimplePath (graph A) s t) :
    (period : ℝ)*(path.edgeWeight w : ℝ) = (potential t : ℝ)-(potential s : ℝ) := by
  have scaled : (period : ℝ≥0)*path.edgeWeight w =
      ∑ i : Fin path.edgeLength, ((potential (path.vertex i.succ)-potential (path.vertex i.castSucc) : Nat) : ℝ≥0) := by
    rw [path.edgeWeight_eq_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact exactLength _ (path.edges_subset_graphEdges (path.edgeAt_mem_edges i))
  have slide (i : Fin path.edgeLength) :
      (↑(potential (path.vertex i.succ)-potential (path.vertex i.castSucc)) : ℝ) =
        (potential (path.vertex i.succ) : ℝ)-(potential (path.vertex i.castSucc) : ℝ) :=
    Nat.cast_sub (monotone _ (path.edges_subset_graphEdges (path.edgeAt_mem_edges i)))
  have cast := congrArg (fun x : ℝ≥0 => (x : ℝ)) scaled
  simp only [NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_sum,slide,Finset.sum_sub_distrib] at cast
  have head := Fin.sum_univ_succ (fun i : Fin (path.edgeLength+1) => (potential (path.vertex i) : ℝ))
  have tail := Fin.sum_univ_castSucc (fun i : Fin (path.edgeLength+1) => (potential (path.vertex i) : ℝ))
  simp only [path.source_eq,path.target_eq] at head tail
  linarith

theorem threshold_pair_iff (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (w : Fin n × Fin n → ℝ≥0)
    (monotone : ∀ e ∈ graphEdges (graph A), potential e.1 ≤ potential e.2)
    (exactLength : ∀ e ∈ graphEdges (graph A),
      (period : ℝ≥0)*w e = ((potential e.2-potential e.1 : Nat) : ℝ≥0))
    {s t : Fin n} (reachable : Nonempty (SimplePath (graph A) s t)) :
    (s,t) ∈ edgeThresholdDemands (graph A) w ↔ potential s+period ≤ potential t := by
  change 1 ≤ edgeDistance (graph A) w s t ↔ _
  rw [← ENNReal.coe_one,coe_le_edgeDistance_iff]
  have hp : (0 : ℝ) < period := by exact_mod_cast positive
  constructor
  · intro far
    obtain ⟨path⟩ := reachable
    have distance : (1 : ℝ) ≤ (path.edgeWeight w : ℝ) := by exact_mod_cast far path
    have cost := path_weight (period := period) A potential w monotone exactLength path
    have bound := mul_le_mul_of_nonneg_left distance hp.le
    exact_mod_cast (show (potential s : ℝ)+(period : ℝ) ≤ (potential t : ℝ) by linarith)
  · intro separated path
    have gap : (potential s : ℝ)+(period : ℝ) ≤ (potential t : ℝ) := by exact_mod_cast separated
    have cost := path_weight (period := period) A potential w monotone exactLength path
    have bound : (period : ℝ)*1 ≤ (period : ℝ)*(path.edgeWeight w : ℝ) := by linarith
    exact_mod_cast (mul_le_mul_iff_right₀ hp).mp bound

end DirectedFlowCutGap.PotentialBandCut
