import DirectedFlowCutGap.EdgeFactorDegreeOrder
import DirectedFlowCutGap.EdgeFactorReversal

/-! Use the squared outdegrees and indegrees to filter transposed graph
representatives. An equal moment keeps both orientations. -/
namespace DirectedFlowCutGap.EdgeFactorOrientation

open scoped BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open EdgeFactorDegreeOrder (relabel relabel_adj graph_injective outDegree degree_relabel)
open EdgeFactorReversal (reverseGraph reverseGraph_reverse)

def transpose {n : ℕ} (A : Adjacency n) : Adjacency n :=
  Vector.ofFn fun a => Vector.ofFn fun b => A[b.val][a.val]

theorem graph_transpose {n : ℕ} (A : Adjacency n) : graph (transpose A) = reverseGraph (graph A) := by
  ext a b
  change (transpose A)[a.val][b.val] = true ↔ A[b.val][a.val] = true
  simp only [transpose,Vector.getElem_ofFn]

@[simp] theorem transpose_transpose {n : ℕ} (A : Adjacency n) : transpose (transpose A) = A := by
  apply graph_injective
  rw [graph_transpose,graph_transpose,reverseGraph_reverse]

theorem transpose_relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) :
    transpose (relabel e A) = relabel e (transpose A) := by
  apply graph_injective
  ext a b
  simp only [graph_transpose,reverseGraph,relabel_adj]

def outDegreeMoment {n : ℕ} (A : Adjacency n) : ℕ := ∑ v : Fin n, (outDegree A v)^2

theorem moment_relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) :
    outDegreeMoment (relabel e A) = outDegreeMoment A := by
  simp only [outDegreeMoment,degree_relabel]
  exact Equiv.sum_comp e (fun v => (outDegree A v)^2)

def preferred {n : ℕ} (A : Adjacency n) : Bool :=
  decide (outDegreeMoment A ≤ outDegreeMoment (transpose A))

theorem preferred_relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) :
    preferred (relabel e A) = preferred A := by
  simp only [preferred,transpose_relabel,moment_relabel]

theorem preferred_or_transpose {n : ℕ} (A : Adjacency n) :
    preferred A = true ∨ preferred (transpose A) = true := by
  simp only [preferred,transpose_transpose,decide_eq_true_eq]
  exact le_total _ _

end DirectedFlowCutGap.EdgeFactorOrientation
