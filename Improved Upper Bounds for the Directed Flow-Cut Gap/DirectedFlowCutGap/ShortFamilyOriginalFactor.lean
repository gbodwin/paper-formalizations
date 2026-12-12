import DirectedFlowCutGap.ShortFamilySearch
import DirectedFlowCutGap.ShortUniformConstrainedMarginal

/-! Apply the comparison to the original-budget factor. The executable
needs no factor and no short witness. A proof of the existence of a
short witness suffices for the stronger loss guarantee. -/
namespace DirectedFlowCutGap.ShortFamilyOriginalFactor

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open ShortListPrices (freq Witness)
open ShortListPlay (rounds)
open ShortFamilyBenchmark (target)
open ShortFamilySearch (run compete)
open ExactFlowCutGap (efg)
open ShortUniformConstrainedMarginal (constrainedArcs edge_uniform_at_original_constrained_arc_count)

variable {n : ℕ}

noncomputable def factor (A : Adjacency n) (w : Weights n) :=
  efg n (totalEdgeWeight (graph A) (weights w))

theorem translate (A : Adjacency n) (w : Weights n) {a T : ℕ} {R : List (Finset (Edge n))}
    (pos : 0 < R.length) (len : R.length ≤ T)
    (good : ∀ X ∈ R, X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)))
    (bound : ∀ e, freq R e ≤ (a : ℝ)*(weights w e : ℝ)) :
    Witness (Good A w) (target A w a) T R := by
  refine ⟨pos,len,?_,?_⟩
  · exact fun X hx => ⟨(good X hx).1,fun s t d => (good X hx).2 s t ((demands_iff A w (s,t)).mp d)⟩
  · intro e
    by_cases actual : e ∈ graphEdges (graph A)
    · have val := (originalWeight_eq A w e).trans
        (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual))
      have same : (originalWeight A w e : ℝ) = (weights w e : ℝ) :=
        congrArg (fun r : ℝ≥0 => (r : ℝ)) val
      rw [target,NNRat.cast_mul,NNRat.cast_natCast,same]
      exact bound e
    · have absent : R.countP (fun X => decide (e ∈ X)) = 0 := by
        apply List.countP_eq_zero.mpr
        exact fun X listed present => actual ((good X listed).1 (of_decide_eq_true present))
      rw [freq,absent,Nat.cast_zero,zero_div]
      exact NNRat.cast_nonneg _

theorem at_constraint_count (A : Adjacency n) (w : Weights n) {T : ℕ} (size : n ≤ T)
    (enough : (constrainedArcs (graph A) (weights w)).card+1 ≤ T) :
    let z := run A w T
    z.calls ≤ n.size ∧ 0 < z.value.length ∧ z.value.length ≤ rounds T ∧
    (∀ X ∈ z.value, Good A w X) ∧
    ∀ e, freq z.value e ≤ 8*(factor A w : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨R,pos,len,good,bound⟩ := edge_uniform_at_original_constrained_arc_count (graph A) (weights w)
  have h : Witness (Good A w) (target A w (2*factor A w)) T R := by
    refine translate A w pos (len.trans enough) (fun X hx => ⟨?_,(good X hx).2⟩) ?_
    · exact fun e he => (Finset.mem_filter.mp ((good X hx).1 he)).1
    · intro e
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact bound e
  obtain ⟨calls,nonempty,short,valid,law⟩ := compete size h
  refine ⟨calls,nonempty,short,valid,fun e => (law e).trans_eq ?_⟩
  push_cast
  ring

theorem all_graphs (A : Adjacency n) (w : Weights n) :
    let T := n*n+1
    let z := run A w T
    z.calls ≤ n.size ∧ 0 < z.value.length ∧ z.value.length ≤ rounds T ∧
    (∀ X ∈ z.value, Good A w X) ∧
    ∀ e, freq z.value e ≤ 8*(factor A w : ℝ)*(originalWeight A w e : ℝ) := by
  apply at_constraint_count
  · cases n with
    | zero => simp
    | succ k => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans (Nat.le_succ _)
  · apply Nat.add_le_add_right
    simpa using Finset.card_le_univ (constrainedArcs (graph A) (weights w))

end DirectedFlowCutGap.ShortFamilyOriginalFactor
