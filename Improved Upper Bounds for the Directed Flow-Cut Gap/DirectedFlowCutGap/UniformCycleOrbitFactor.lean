import DirectedFlowCutGap.UniformCycleEdgeFactor
import DirectedFlowCutGap.ExactEdgeFactorVertexCount
import DirectedFlowCutGap.EdgeFactorDegreeOrder

/-! Recover a cyclic vertex order from the adjacency table. Check that it
is a permutation and verify the exact labeled cycle in that order. -/
namespace DirectedFlowCutGap.UniformCycleOrbitFactor

open scoped NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalInstanceEdgeFactor (least least_valid least_le_of_factor)

private def nextTable {n : ℕ} (A : Adjacency n) : Vector (Fin n) n :=
  Vector.ofFn fun s => ((List.finRange n).find? fun t => A[s.val][t.val]).getD s

private def follow {n : ℕ} (next : Vector (Fin n) n) : ℕ → Fin n → Fin n
  | 0,s => s
  | steps+1,s => follow next steps next[s.val]

def order {n : ℕ} (A : Adjacency (n+1)) : Vector (Fin (n+1)) (n+1) :=
  let next := nextTable A
  Vector.ofFn fun i => follow next i.val 0

private def relabelAdjacency {n : ℕ} (A : Adjacency n) (place : Fin n → Fin n) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => A[(place s).val][(place t).val]

private def relabelWeights {n : ℕ} (w : Weights n) (place : Fin n → Fin n) : Weights n :=
  Vector.ofFn fun s => Vector.ofFn fun t => w[(place s).val][(place t).val]

private theorem relabel_adjacency {n : ℕ} (A : Adjacency n) (place : Fin n → Fin n) (s t : Fin n) :
    (graph (relabelAdjacency A place)).Adj s t ↔ (graph A).Adj (place s) (place t) := by
  change (relabelAdjacency A place)[s.val][t.val] = true ↔ A[(place s).val][(place t).val] = true
  simp only [relabelAdjacency,Vector.getElem_ofFn,Fin.eta]

private theorem relabel_weights {n : ℕ} (w : Weights n) (place : Fin n → Fin n) (e : Fin n × Fin n) :
    weights (relabelWeights w place) e = weights w (place e.1,place e.2) := by
  simp only [weights,RationalEdgeThresholds.cost,BinaryFractionalWalkOracle.decodeCost,relabelWeights,
    Vector.getElem_ofFn,Fin.eta]

private theorem relabel_factor {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1))
    (place : Fin (n+1) → Fin (n+1)) (injective : Function.Injective place) :
    least A w = least (relabelAdjacency A place) (relabelWeights w place) := by
  let embedding : Fin (n+1) ↪ Fin (n+1) := ⟨place,injective⟩
  have surjective := Finite.surjective_of_injective injective
  have transport (s t : Fin (n+1)) :
      (graph A).Adj s t ↔ ∃ a b, embedding a = s ∧ embedding b = t ∧
        (graph (relabelAdjacency A place)).Adj a b := by
    constructor
    · intro actual
      obtain ⟨u,hu⟩ := surjective s
      obtain ⟨v,hv⟩ := surjective t
      refine ⟨u,v,hu,hv,(relabel_adjacency A place u v).mpr ?_⟩
      simpa only [hu,hv] using actual
    · rintro ⟨u,v,hu,hv,actual⟩
      have edge := (relabel_adjacency A place u v).mp actual
      change place u = s at hu
      change place v = t at hv
      simpa only [hu,hv] using edge
  have weight : weights (relabelWeights w place) = fun e => weights w (embedding e.1,embedding e.2) := by
    funext e
    exact relabel_weights w place e
  have factor (α : ℝ) : HasEdgeRoundingFactor (graph A) (weights w) α ↔
      HasEdgeRoundingFactor (graph (relabelAdjacency A place)) (weights (relabelWeights w place)) α := by
    rw [weight]
    exact ExactFlowCutGap.edge_factor_embedding_iff embedding _ _ transport (weights w) α
  exact le_antisymm
    (least_le_of_factor A w _ ((factor _).mpr (least_valid _ _)))
    (least_le_of_factor _ _ _ ((factor _).mp (least_valid A w)))

private def recognizesPositive {n : ℕ} (A : Adjacency (n+1)) (w : Weights (n+1)) : Bool :=
  let place := (order A).get
  decide (∀ s t, place s = place t → s=t) &&
    UniformCycleEdgeFactor.recognizes (relabelAdjacency A place) (relabelWeights w place)

def recognizes : (n : ℕ) → Adjacency n → Weights n → Bool
  | 0,_,_ => false
  | _+1,A,w => recognizesPositive A w

theorem recognizes_factor {n : ℕ} (A : Adjacency n) (w : Weights n)
    (checked : recognizes n A w = true) : least A w = 2 := by
  cases n with
  | zero => contradiction
  | succ k =>
    simp only [recognizes,recognizesPositive,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact (relabel_factor A w _ checked.1).trans
      (UniformCycleEdgeFactor.recognizes_factor _ _ checked.2)

private abbrev Cut (n : ℕ) := Finset (Fin n × Fin n)

private def liftFamily {n : ℕ} (place : Fin n ↪ Fin n) (cuts : Fin n → Cut n) : Fin n → Cut n :=
  fun i => (cuts i).map (place.prodMap place)

private def buildWithOrder {n : ℕ} (A : Adjacency n) (w : Weights n) (place : Fin n → Fin n) :
    Option (Fin n → Cut n) :=
  if checked : ∀ s t, place s = place t → s=t then
    (UniformCycleEdgeFactor.build n (relabelAdjacency A place) (relabelWeights w place)).map
      (liftFamily ⟨place,checked⟩)
  else none

/-- Compute the ordered cycle family and return its cuts in the original labels. -/
def build : (n : ℕ) → Adjacency n → Weights n → Option (Fin n → Cut n)
  | 0,_,_ => none
  | _+1,A,w => buildWithOrder A w (order A).get

private theorem liftFamily_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (place : Fin n → Fin n)
    (checked : Function.Injective place) {cuts : Fin n → Cut n}
    (found : UniformCycleEdgeFactor.build n (relabelAdjacency A place) (relabelWeights w place) = some cuts) :
    let G := graph A
    let lengths := weights w
    let α := ExactFlowCutGap.efg n (totalEdgeWeight G lengths)
    let lifted := liftFamily ⟨place,checked⟩ cuts
    (∀ i, lifted i ⊆ graphEdges G ∧
      IsIntegralEdgeCut G (lifted i) (edgeThresholdDemands G lengths)) ∧
      ∀ e ∈ graphEdges G,
        (((Finset.univ.filter fun i => e ∈ lifted i).card : ℕ) : ℝ≥0) / (n : ℝ≥0) ≤ (α : ℝ≥0)*lengths e := by
  let E := Equiv.ofBijective place ⟨checked,Finite.surjective_of_injective checked⟩
  let pairs := Equiv.prodCongr E E
  have adjacency : relabelAdjacency A place = EdgeFactorDegreeOrder.relabel E A := rfl
  have lengths : weights (relabelWeights w place) = fun p => weights w (pairs p) := by
    funext p
    exact relabel_weights w place p
  have lifted (i : Fin n) : liftFamily ⟨place,checked⟩ cuts i = (cuts i).map pairs.toEmbedding := rfl
  have cert := UniformCycleEdgeFactor.build_sound _ _ found
  dsimp only at cert ⊢
  rw [adjacency,lengths,EdgeFactorDegreeOrder.relabel_total] at cert
  have edges := EdgeFactorDegreeOrder.relabel_edges E A
  constructor
  · intro i
    rw [lifted]
    obtain ⟨actual,valid⟩ := cert.1 i
    exact ⟨edges ▸ Finset.map_subset_map.mpr actual,EdgeFactorDegreeOrder.transfer_cut E A (weights w) valid⟩
  · intro e actual
    have preimage : pairs.symm e ∈ graphEdges (graph (EdgeFactorDegreeOrder.relabel E A)) :=
      Finset.mem_map_equiv.mp (edges.symm ▸ actual)
    have indexed : (Finset.univ.filter fun i => e ∈ liftFamily ⟨place,checked⟩ cuts i) =
        Finset.univ.filter fun i => pairs.symm e ∈ cuts i := by
      apply Finset.filter_congr
      intro i _
      rw [lifted,Finset.mem_map_equiv]
    rw [indexed]
    simpa only [Equiv.apply_symm_apply] using cert.2 (pairs.symm e) preimage

theorem build_sound {n : ℕ} (A : Adjacency n) (w : Weights n)
    {cuts : Fin n → Cut n} (found : build n A w = some cuts) :
    let G := graph A
    let lengths := weights w
    let α := ExactFlowCutGap.efg n (totalEdgeWeight G lengths)
    (∀ i, cuts i ⊆ graphEdges G ∧
      IsIntegralEdgeCut G (cuts i) (edgeThresholdDemands G lengths)) ∧
      ∀ e ∈ graphEdges G,
        (((Finset.univ.filter fun i => e ∈ cuts i).card : ℕ) : ℝ≥0) / (n : ℝ≥0) ≤ (α : ℝ≥0)*lengths e := by
  cases n with
  | zero => contradiction
  | succ k =>
    let place := (order A).get
    change buildWithOrder A w place = some cuts at found
    unfold buildWithOrder at found
    split at found
    · rename_i checked
      cases ordered : UniformCycleEdgeFactor.build (k+1) (relabelAdjacency A place) (relabelWeights w place) with
      | none => simp [ordered] at found
      | some rows =>
        simp only [ordered,Option.map_some,Option.some.injEq] at found
        subst cuts
        exact liftFamily_sound A w place checked ordered
    · contradiction

end DirectedFlowCutGap.UniformCycleOrbitFactor
