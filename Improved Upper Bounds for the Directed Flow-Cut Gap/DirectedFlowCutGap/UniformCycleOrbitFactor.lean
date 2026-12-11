import DirectedFlowCutGap.UniformCycleEdgeFactor
import DirectedFlowCutGap.ExactEdgeFactorVertexCount

/-! Recover a cyclic vertex order from the adjacency table. Check that it
is a permutation and verify the exact labeled cycle in that order. -/
namespace DirectedFlowCutGap.UniformCycleOrbitFactor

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

end DirectedFlowCutGap.UniformCycleOrbitFactor
