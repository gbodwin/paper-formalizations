import DirectedFlowCutGap.UniformCycleOrbitFactor
import DirectedFlowCutGap.UniformRationalCycleFactor

/-! Recognize a positive uniform rational cycle in its original labeling and
lift the ordered rotation family through the checked cyclic permutation. -/
namespace DirectedFlowCutGap.UniformRationalCycleOrbit

open scoped NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalInstanceEdgeFactor (least least_le_of_factor)

private abbrev Cut (n : ℕ) := Finset (Fin n × Fin n)

private def relabelAdjacency {n : ℕ} (A : Adjacency n) (place : Fin n → Fin n) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => A[(place s).val][(place t).val]

private def relabelWeights {n : ℕ} (w : Weights n) (place : Fin n → Fin n) : Weights n :=
  Vector.ofFn fun s => Vector.ofFn fun t => w[(place s).val][(place t).val]

private theorem relabel_weights {n : ℕ} (w : Weights n) (place : Fin n → Fin n) (e : Fin n × Fin n) :
    weights (relabelWeights w place) e = weights w (place e.1,place e.2) := by
  simp only [weights,RationalEdgeThresholds.cost,BinaryFractionalWalkOracle.decodeCost,relabelWeights,
    Vector.getElem_ofFn,Fin.eta]

private def lift {n : ℕ} (place : Fin n ↪ Fin n) (cuts : Fin n → Cut n) : Fin n → Cut n :=
  fun i => (cuts i).map (place.prodMap place)

private def buildWithOrder {n : ℕ} (A : Adjacency n) (w : Weights n) (place : Fin n → Fin n) :
    Option (Fin n → Cut n) :=
  if checked : ∀ s t, place s = place t → s=t then
    (UniformRationalCycleFactor.build n (relabelAdjacency A place) (relabelWeights w place)).map
      (lift ⟨place,checked⟩)
  else none

def build : (n : ℕ) → Adjacency n → Weights n → Option (Fin n → Cut n)
  | 0,_,_ => none
  | _+1,A,w => buildWithOrder A w (UniformCycleOrbitFactor.order A).get

theorem build_positive {n : ℕ} {A : Adjacency n} {w : Weights n} {cuts : Fin n → Cut n}
    (found : build n A w = some cuts) : 0 < n := by
  cases n with
  | zero => contradiction
  | succ => exact Nat.zero_lt_succ _

private theorem lift_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (place : Fin n → Fin n)
    (checked : Function.Injective place) {cuts : Fin n → Cut n}
    (found : UniformRationalCycleFactor.build n (relabelAdjacency A place) (relabelWeights w place) = some cuts) :
    let G := graph A
    let q := weights w
    let α := ExactFlowCutGap.efg n (totalEdgeWeight G q)
    let output := lift ⟨place,checked⟩ cuts
    (∀ i, output i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (output i) (edgeThresholdDemands G q)) ∧
    ∀ e ∈ graphEdges G,
      (((Finset.univ.filter fun i => e ∈ output i).card : ℕ) : ℝ≥0) / n ≤ (α : ℝ≥0)*q e := by
  let E := Equiv.ofBijective place ⟨checked,Finite.surjective_of_injective checked⟩
  let pairs := Equiv.prodCongr E E
  let H := EdgeFactorDegreeOrder.relabel E A
  let adjusted := relabelWeights w place
  have adjacency : relabelAdjacency A place = H := rfl
  have lengths : weights adjusted = fun p => weights w (pairs p) := by
    funext e
    exact relabel_weights w place e
  have restored (i : Fin n) : lift ⟨place,checked⟩ cuts i = (cuts i).map pairs.toEmbedding := rfl
  have sourceTotal : totalEdgeWeight (graph H) (weights adjusted) = totalEdgeWeight (graph A) (weights w) := by
    rw [lengths]
    exact EdgeFactorDegreeOrder.relabel_total E A (weights w)
  let α := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
  have validAlpha : HasEdgeRoundingFactor (graph H) (weights adjusted) (α : ℝ) :=
    ExactFlowCutGap.efg_bound n _ _ _ sourceTotal
  have factor : least H adjusted ≤ α := least_le_of_factor H adjusted _ validAlpha
  have checkedCuts := UniformRationalCycleFactor.build_sound _ _ found
  dsimp only at checkedCuts ⊢
  change (∀ i, cuts i ⊆ graphEdges (graph (relabelAdjacency A place)) ∧
      IsIntegralEdgeCut (graph (relabelAdjacency A place)) (cuts i)
        (edgeThresholdDemands (graph (relabelAdjacency A place)) (weights adjusted))) ∧
    ∀ e ∈ graphEdges (graph (relabelAdjacency A place)), _ ≤ (least (relabelAdjacency A place) adjusted : ℝ≥0)*weights adjusted e at checkedCuts
  rw [adjacency,lengths] at checkedCuts
  have edges := EdgeFactorDegreeOrder.relabel_edges E A
  constructor
  · intro i
    rw [restored]
    obtain ⟨actual,valid⟩ := checkedCuts.1 i
    exact ⟨edges ▸ Finset.map_subset_map.mpr actual,EdgeFactorDegreeOrder.transfer_cut E A (weights w) valid⟩
  · intro e actual
    have preimage : pairs.symm e ∈ graphEdges (graph H) :=
      Finset.mem_map_equiv.mp (edges.symm ▸ actual)
    have indexed : (Finset.univ.filter fun i => e ∈ lift ⟨place,checked⟩ cuts i) =
        Finset.univ.filter fun i => pairs.symm e ∈ cuts i := by
      apply Finset.filter_congr
      intro i _
      rw [restored,Finset.mem_map_equiv]
    rw [indexed]
    have bound := checkedCuts.2 (pairs.symm e) preimage
    simp only [Equiv.apply_symm_apply] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast factor) bot_le)

theorem build_sound {n : ℕ} (A : Adjacency n) (w : Weights n) {cuts : Fin n → Cut n}
    (found : build n A w = some cuts) :
    let G := graph A
    let lengths := weights w
    let α := ExactFlowCutGap.efg n (totalEdgeWeight G lengths)
    (∀ i, cuts i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (cuts i) (edgeThresholdDemands G lengths)) ∧
    ∀ e ∈ graphEdges G,
      (((Finset.univ.filter fun i => e ∈ cuts i).card : ℕ) : ℝ≥0) / n ≤ (α : ℝ≥0)*lengths e := by
  cases n with
  | zero => contradiction
  | succ k =>
    let place := (UniformCycleOrbitFactor.order A).get
    change buildWithOrder A w place = some cuts at found
    unfold buildWithOrder at found
    split at found
    · rename_i checked
      cases ordered : UniformRationalCycleFactor.build (k+1) (relabelAdjacency A place) (relabelWeights w place) with
      | none => simp [ordered] at found
      | some rows =>
        simp only [ordered,Option.map_some,Option.some.injEq] at found
        subst cuts
        exact lift_sound A w place checked ordered
    · contradiction

end DirectedFlowCutGap.UniformRationalCycleOrbit
