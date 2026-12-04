import DirectedFlowCutGap.CertifiedPaidCorridorMask

/-! An executable degree certificate for the existing short-residual-path
condition. No reachability call is needed to check the certificate. -/
namespace DirectedFlowCutGap.CertifiedResidualNeighborGuard

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalCheckedCorridorFamily (lowerFactor)
open ExactFlowCutGap (efg)

def residual {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) (s t : Fin n) : Bool :=
  (A.get s).get t && !decide ((s,t) ∈ paid)

theorem residual_iff {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) (s t : Fin n) :
    residual A paid s t = true ↔ (edgeDeletedGraph (graph A) paid).Adj s t := by
  change residual A paid s t = true ↔ ((A.get s).get t = true ∧ (s,t) ∉ paid)
  simp [residual]

def outgoing {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) (s : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => residual A paid s u = true

def incoming {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => residual A paid u t = true

/-- Every pair gets two residual hops if the supplied lower bounds on all
out-degrees and in-degrees add up to more than the vertex count. -/
def checkDegrees {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) (outMin inMin : ℕ) : Bool :=
  decide (n < outMin + inMin ∧
    ∀ v : Fin n, outMin ≤ (outgoing A paid v).card ∧ inMin ≤ (incoming A paid v).card)

theorem checkDegrees_short {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) {outMin inMin : ℕ}
    (accepted : checkDegrees A paid outMin inMin = true) (s t : Fin n) :
    ∃ p : SimplePath (edgeDeletedGraph (graph A) paid) s t, p.edges.card ≤ 2 := by
  obtain ⟨enough, degrees⟩ := of_decide_eq_true accepted
  let out := outgoing A paid s
  let inn := incoming A paid t
  have unionFits : (out ∪ inn).card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (out ∪ inn)
  have overlap := Finset.card_union_add_card_inter out inn
  have outLarge : outMin ≤ out.card := (degrees s).1
  have inLarge : inMin ≤ inn.card := (degrees t).2
  have common : (out ∩ inn).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨via, both⟩ := common
  obtain ⟨left, right⟩ := Finset.mem_inter.mp both
  have forward : residual A paid s via = true := (Finset.mem_filter.mp left).2
  have backward : residual A paid via t = true := (Finset.mem_filter.mp right).2
  exact ExactFlowCutGap.exists_simple_path_of_two_hops _ (Or.inr ⟨via,
    (residual_iff A paid s via).mp forward, (residual_iff A paid via t).mp backward⟩)

private theorem short_residual {n : ℕ} (A : Adjacency n) (w : Weights n) {outMin inMin : ℕ}
    (factor : 0 < lowerFactor n (originalTotal A w))
    (accepted : checkDegrees A (RationalFactorTunedResidual.paidEdges A w
      (lowerFactor n (originalTotal A w))) outMin inMin = true) :
    let k := lowerFactor n (originalTotal A w)
    let H := edgeDeletedGraph (graph A) (ExactFlowCutGap.heavyEdges (graph A) (weights w) (8 * (k : ℝ)))
    ∀ s t, Nonempty (SimplePath H s t) → ∃ p : SimplePath H s t, (p.edges.card : ℝ) ≤ 8 * (k : ℝ) := by
  let k := lowerFactor n (originalTotal A w)
  dsimp only
  rw [← CertifiedPaidCorridorMask.paidEdges_eq_heavy A w k]
  intro s t _
  obtain ⟨path, bound⟩ := checkDegrees_short A _ accepted s t
  have size : (2 : ℝ) ≤ 8 * (k : ℝ) := by
    have one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast factor
    linarith
  exact ⟨path, (by exact_mod_cast bound : (path.edges.card : ℝ) ≤ 2).trans size⟩

/-- A positive certified factor and the degree certificate suffice for
the original paid-mask checker to accept. -/
theorem tryMask_accepts {n : ℕ} (A : Adjacency n) (w : Weights n) (outMin inMin : ℕ)
    (factor : 0 < lowerFactor n (originalTotal A w))
    (accepted : checkDegrees A (RationalFactorTunedResidual.paidEdges A w
      (lowerFactor n (originalTotal A w))) outMin inMin = true) :
    (CertifiedPaidCorridorMask.tryMask A w).1.isSome = true :=
  CertifiedPaidCorridorMask.tryMask_complete_of_short_paths A w (short_residual A w factor accepted)

/-- Select the certified paid cut directly. The degree test uses residual
neighbors and skips the original demand and reachability checks. -/
def tryCut {n : ℕ} (A : Adjacency n) (w : Weights n) (outMin inMin : ℕ) : Option (Finset (Edge n)) :=
  let factor := lowerFactor n (originalTotal A w)
  let paid := RationalFactorTunedResidual.paidEdges A w factor
  if 0 < factor ∧ checkDegrees A paid outMin inMin = true then some paid else none

theorem paidEdges_sound_of_short {n : ℕ} (A : Adjacency n) (w : Weights n)
    (short : let k := lowerFactor n (originalTotal A w)
      let H := edgeDeletedGraph (graph A) (RationalFactorTunedResidual.paidEdges A w k)
      ∀ s t, Nonempty (SimplePath H s t) → ∃ p : SimplePath H s t, (p.edges.card : ℝ) ≤ 8 * (k : ℝ)) :
    let paid := RationalFactorTunedResidual.paidEdges A w (lowerFactor n (originalTotal A w))
    Good A w paid ∧ ∀ e ∈ paid, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let k := lowerFactor n (originalTotal A w)
  let paid := RationalFactorTunedResidual.paidEdges A w k
  have agrees := CertifiedPaidCorridorMask.paidEdges_eq_heavy A w k
  have valid : Good A w paid := by
    rw [show paid = _ from agrees]
    refine ⟨fun e member => ((ExactFlowCutGap.mem_heavyEdges _ _ _ _).mp member).1, fun s t far => ?_⟩
    exact ExactFlowCutGap.heavyEdges_cut_of_short_residual_paths (graph A) (weights w) _ (by positivity)
      (by rw [← agrees]; exact short) s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp far)
  refine ⟨valid, fun e member => ?_⟩
  have threshold : (1 : ℝ) ≤ 8 * (k : ℝ) * (originalWeight A w e : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp member).2
  have lower : k ≤ efg n (totalEdgeWeight (graph A) (weights w)) := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
    exact RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)
  refine threshold.trans ?_
  rw [mul_right_comm 8]
  gcongr

theorem tryCut_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (outMin inMin : ℕ)
    {cut : Finset (Edge n)} (result : tryCut A w outMin inMin = some cut) :
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  unfold tryCut at result
  dsimp only at result
  split at result
  · rename_i accepts
    cases result
    apply paidEdges_sound_of_short A w
    dsimp only
    rw [CertifiedPaidCorridorMask.paidEdges_eq_heavy]
    exact short_residual A w accepts.1 accepts.2
  · simp at result

end DirectedFlowCutGap.CertifiedResidualNeighborGuard
