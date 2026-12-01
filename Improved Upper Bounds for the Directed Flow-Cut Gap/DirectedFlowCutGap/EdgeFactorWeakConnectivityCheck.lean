import DirectedFlowCutGap.BinaryFractionalWalkOracle
import DirectedFlowCutGap.EdgeFactorWeakConnectivity
import DirectedFlowCutGap.EncodedShortcutReachability
import DirectedFlowCutGap.WeakCutExactMarginal

/-! Check connectivity of the undirected support by one counted search from
a fixed root to each vertex. Symmetric adjacency is read from the original
Boolean matrix. -/
namespace DirectedFlowCutGap.EdgeFactorWeakConnectivity

open BinaryFractionalWalkOracle (Adjacency graph)
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated
open scoped NNReal

def symmetricGraph {V : Type*} (G : Digraph V) : Digraph V where
  Adj a b := G.Adj a b ∨ G.Adj b a

private def oppositeWalk {V : Type*} {G : Digraph V} :
    {s t : V} → DirectedWalk (symmetricGraph G) s t → DirectedWalk (symmetricGraph G) t s
  | _,_,.refl v => .refl v
  | _,_,.cons edge tail => (oppositeWalk tail).append (.cons (edge.elim Or.inr Or.inl) (.refl _))

theorem component_iff_walk {V : Type*} (G : Digraph V) (s t : V) :
    SameComponent G s t ↔ Nonempty (DirectedWalk (symmetricGraph G) s t) := by
  constructor
  · intro connected
    induction connected with
    | rel _ _ edge => exact ⟨.cons (Or.inl edge) (.refl _)⟩
    | refl => exact ⟨.refl _⟩
    | symm _ _ _ path => exact ⟨oppositeWalk path.some⟩
    | trans _ _ _ _ _ before after => exact ⟨before.some.append after.some⟩
  · rintro ⟨walk⟩
    induction walk with
    | refl => exact .refl _
    | cons edge _ rest =>
      have each : SameComponent G _ _ := edge.elim
        (fun before => .rel _ _ before) (fun after => .symm _ _ (.rel _ _ after))
      exact .trans _ _ _ each rest

theorem component_iff_path {V : Type*} [DecidableEq V] (G : Digraph V) (s t : V) :
    SameComponent G s t ↔ Nonempty (SimplePath (symmetricGraph G) s t) :=
  (component_iff_walk G s t).trans nonempty_simplePath_iff_directedWalk.symm

private def adjacencyTest {n : ℕ} (A : Adjacency n) (u v : Fin n) :
    Decidable ((symmetricGraph (graph A)).Adj u v) × ℕ :=
  (inferInstanceAs (Decidable (A[u.val][v.val] = true ∨ A[v.val][u.val] = true)),8)

private instance {n : ℕ} (A : Adjacency n) : DecidableRel (symmetricGraph (graph A)).Adj :=
  fun u v => (adjacencyTest A u v).1

private def search {n : ℕ} (A : Adjacency n) (source target : Fin n) : Bool × ℕ :=
  let result := CountedSearch.search (ResidualSearch.Enumeration.fin n) (adjacencyTest A) source target
  (EncodedShortcutReachability.Input.found result.1,result.2)

private theorem search_true {n : ℕ} (A : Adjacency n) (s t : Fin n) :
    (search A s t).1 = true ↔ SameComponent (graph A) s t :=
  (EncodedShortcutReachability.Input.found_iff _).trans (component_iff_path (graph A) s t).symm

/-- Disconnected graphs can be excluded before any exact rational region work. -/
def check {n : ℕ} (A : Adjacency n) : Bool :=
  if positive : 0 < n then
    (List.finRange n).all fun target => (search A ⟨0,positive⟩ target).1
  else true

theorem check_iff {n : ℕ} (A : Adjacency n) :
    check A = true ↔ WeaklyConnected (graph A) := by
  unfold check
  split
  · rename_i positive
    simp only [List.all_eq_true,List.mem_finRange,true_implies,search_true]
    refine ⟨fun reached s t => .trans _ _ _ (.symm _ _ (reached s)) (reached t),fun links vertex => links _ vertex⟩
  · rename_i impossible
    have zero : n = 0 := by omega
    subst n
    exact ⟨fun _ s => Fin.elim0 s,fun _ => rfl⟩

/-- Weakly connected supports determine the original universal exact factor.
The added arcs have zero fractional weight, and loops can be removed before
the construction when the oracle varies over weight budgets. -/
theorem edgeBound_iff_weak_connected {n : ℕ} (positive : 0 < n) (W : ℝ≥0) (k : ℕ) :
    ExactFlowCutGap.EdgeBound n W k ↔
      ∀ (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0), WeaklyConnected G →
        totalEdgeWeight G w = W → HasEdgeRoundingFactor G w (k : ℝ) := by
  refine ⟨fun all G w _ total => all G w total,?_⟩
  intro connected G w total
  let center : Fin n := ⟨0,positive⟩
  apply transfer_factor G center w
  exact connected _ _ (bridged_connected G center) ((total_same G center w).trans total)

end DirectedFlowCutGap.EdgeFactorWeakConnectivity
