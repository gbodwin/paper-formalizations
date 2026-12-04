import DirectedFlowCutGap.WeakDecompositionDemandPathSupport
import DirectedFlowCutGap.EdgeFactorSearchDomain
import DirectedFlowCutGap.RationalEdgeThresholds

/-! A shared reachability closure bounds the arcs of the original
rational threshold paths. The checker accepts the larger walk corridor. -/
namespace DirectedFlowCutGap.RationalDemandPathCorridor

open scoped NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands demands_iff weights)
open ExactFlowCutGap
open WeakDecomposition

private def canReach {n : Nat} (reachable : Finset (Fin n × Fin n)) (s t : Fin n) : Bool :=
  decide (s = t ∨ (s,t) ∈ reachable)

private theorem canReach_iff {n : Nat} (A : Adjacency n) (s t : Fin n) :
    canReach (EdgeFactorSearchDomain.reachablePairs A).toFinset s t = true ↔
      Nonempty (DirectedWalk (graph A) s t) := by
  simp only [canReach, decide_eq_true_eq, List.mem_toFinset, EdgeFactorSearchDomain.mem_reachablePairs,
    nonempty_simplePath_iff_directedWalk]
  constructor
  · rintro (rfl | ⟨_, q⟩)
    · exact ⟨.refl s⟩
    · exact q
  · intro walk
    by_cases same : s = t
    · exact Or.inl same
    · exact Or.inr ⟨same,walk⟩

/-- Keep an actual arc when it can be reached from a listed source and
can reach the corresponding target. The closure is shared for all arcs. -/
def corridor {n : Nat} (A : Adjacency n) (D : List (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  let reach := (EdgeFactorSearchDomain.reachablePairs A).toFinset
  Finset.univ.filter fun e =>
    A[e.1.val][e.2.val] && D.any (fun (s,t) => canReach reach s e.1 && canReach reach e.2 t)

private theorem prefixWalk {n : Nat} {G : Digraph (Fin n)} {s t : Fin n}
    (p : SimplePath G s t) : ∀ i, Nonempty (DirectedWalk G s (p.vertex i)) := by
  apply Fin.induction
  · rw [p.source_eq]
    exact ⟨.refl s⟩
  · intro i ih
    obtain ⟨q⟩ := ih
    exact ⟨q.append (.cons (p.adjacent i) (.refl _))⟩

theorem corridor_covers {n : Nat} (A : Adjacency n) (D : List (Fin n × Fin n))
    {s t : Fin n} (listed : (s,t) ∈ D) (p : SimplePath (graph A) s t) :
    p.edges ⊆ corridor A D := by
  intro e he
  obtain ⟨i,rfl⟩ := (p.mem_edges e).mp he
  simp only [corridor, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
  refine ⟨p.adjacent i,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨(s,t),listed,?_⟩
  simp only [Bool.and_eq_true]
  constructor
  · exact (canReach_iff A _ _).mpr (prefixWalk p i.castSucc)
  · have right := (nonempty_simplePath_iff_directedWalk (G := graph A)
        (s := p.vertex i.succ) (t := t)).mp ⟨p.suffix i.succ⟩
    exact (canReach_iff A _ _).mpr right

def thresholdCorridor {n : Nat} (A : Adjacency n) (w : Weights n) :
    Finset (Fin n × Fin n) :=
  corridor A (demands A w)

theorem demandPathArcs_subset_thresholdCorridor {n : Nat} (A : Adjacency n) (w : Weights n) :
    demandPathArcs (graph A) (weights w) ⊆ thresholdCorridor A w := by
  classical
  intro e member
  obtain ⟨_,s,t,far,p,inside⟩ := Finset.mem_filter.mp member
  exact corridor_covers A (demands A w) ((demands_iff A w (s,t)).mpr far) p inside

/-- The corridor is computed from the original input. The uniform
family retains the original total weight and least universal factor. -/
theorem thresholdCorridor_uniform {n : Nat} (hn : 0 < n) (A : Adjacency n) (w : Weights n) :
    let G := graph A
    let original := weights w
    let kept := thresholdCorridor A w
    let W := totalEdgeWeight G original
    let α : ℝ := efg n W
    let k := max 1 (positiveArcs (restrictEdges G kept) original).card
    let T := smallMassHorizon n k W α
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges (restrictEdges G kept) ∧
        IsIntegralEdgeCut G (X i) (edgeThresholdDemands G original)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 8*α*(original e : ℝ) :=
  edge_uniform_on_covering_arcs hn (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (graph A) (weights w) (thresholdCorridor A w)
    (fun s t far p => corridor_covers A (demands A w) ((demands_iff A w (s,t)).mpr far) p)
    (le_max_right _ _)

end DirectedFlowCutGap.RationalDemandPathCorridor
