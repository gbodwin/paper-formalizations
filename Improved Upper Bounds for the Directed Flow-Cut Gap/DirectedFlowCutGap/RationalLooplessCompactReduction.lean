import DirectedFlowCutGap.MeasuredFallbackOffDiagonal
import DirectedFlowCutGap.RationalOriginalEdgeSampler

/-! A compact family on the same vertices after removing all self-loops
lifts to the original graph. Both the original-factor cap and the
vertex-count horizon increase with the original mass. -/
namespace DirectedFlowCutGap.RationalLooplessCompactReduction

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open MeasuredFallbackOffDiagonal (offDiagonal)
open EdgeFactorSearchDomain (withoutLoops threshold_eq)
open RationalGuardedLargeBudgetEdgeFamily (originalTotal_cast)
open RationalWeakFamily (edgeRounds edgeMagnitude)
open ExactFlowCutGap (efg efg_mono_weight)

theorem graph_offDiagonal {n : Nat} (A : Adjacency n) :
    graph (offDiagonal A) = withoutLoops (graph A) := by
  ext s t
  change (offDiagonal A)[s.val][t.val] = true ↔ (graph A).Adj s t ∧
    (s,t) ∈ (Finset.univ : Finset (Edge n)).filter (fun e => e.1 ≠ e.2)
  change (offDiagonal A)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ _
  by_cases loop : s = t <;> simp [offDiagonal,loop]

theorem originalTotal_le {n : Nat} (A : Adjacency n) (w : Weights n) :
    originalTotal (offDiagonal A) w ≤ originalTotal A w := by
  apply (NNRat.cast_le (K := ℝ≥0)).mp
  rw [originalTotal_cast,originalTotal_cast,graph_offDiagonal]
  exact EdgeFactorSearchDomain.total_le (graph A) (weights w)

theorem rounds_mono (n : Nat) {small large : ℚ≥0} (fits : small ≤ large) :
    edgeRounds n small ≤ edgeRounds n large := by
  have magnitude : edgeMagnitude n small ≤ edgeMagnitude n large := by
    unfold edgeMagnitude
    gcongr
  unfold edgeRounds
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.ceil_mono magnitude))) _

theorem good_lift {n : Nat} (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (valid : Good (offDiagonal A) w X) :
    Good A w X := by
  refine ⟨fun e member => ?_,fun s t required path => ?_⟩
  · have arc := (mem_graphEdges _ _).mp (valid.1 member)
    rw [graph_offDiagonal] at arc
    exact (mem_graphEdges _ _).mpr arc.1
  · have target := (demands_iff A w (s,t)).mp required
    rw [← threshold_eq (graph A) (weights w),← graph_offDiagonal] at target
    have cleanRequired := (demands_iff (offDiagonal A) w (s,t)).mpr target
    let loopless : SimplePath (withoutLoops (graph A)) s t :=
      path.restrictTo ((Finset.univ : Finset (Edge n)).filter (fun e => e.1 ≠ e.2))
        (fun e present => Finset.mem_filter.mpr ⟨Finset.mem_univ _,path.edge_ne present⟩)
    have cut := valid.2 s t cleanRequired
    rw [graph_offDiagonal] at cut
    exact cut loopless

def Compact {n : Nat} (A : Adjacency n) (w : Weights n) (L : List (Finset (Edge n))) : Prop :=
  0 < L.length ∧ L.length ≤ edgeRounds n (originalTotal A w) ∧
    (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)

theorem compact_lift {n : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    {L : List (Finset (Edge n))} (compact : Compact (offDiagonal A) w L) : Compact A w L := by
  obtain ⟨nonempty,horizon,good,marginal⟩ := compact
  have budget : originalTotal (offDiagonal A) w ≤ originalTotal A w := originalTotal_le A w
  have factor : efg n (totalEdgeWeight (graph (offDiagonal A)) (weights w)) ≤
      efg n (totalEdgeWeight (graph A) (weights w)) := by
    apply efg_mono_weight positive
    rw [← originalTotal_cast,← originalTotal_cast]
    exact NNRat.cast_le.mpr budget
  have fields (e : Edge n) : originalWeight (offDiagonal A) w e ≤ originalWeight A w e := by
    by_cases loop : e.1 = e.2
    · simp only [originalWeight,offDiagonal,Vector.getElem_ofFn,Fin.eta,ite_eq_left loop,
        Bool.false_eq_true,ite_false]
      exact bot_le
    · simp only [originalWeight,offDiagonal,Vector.getElem_ofFn,Fin.eta,ite_eq_right loop,le_refl]
  refine ⟨nonempty,horizon.trans (rounds_mono n budget),fun X seen => good_lift A w (good X seen),fun e => ?_⟩
  have realFactor : (efg n (totalEdgeWeight (graph (offDiagonal A)) (weights w)) : ℝ) ≤
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := Nat.cast_le.mpr factor
  have realWeight : (originalWeight (offDiagonal A) w e : ℝ) ≤ (originalWeight A w e : ℝ) :=
    NNRat.cast_le.mpr (fields e)
  refine (marginal e).trans ?_
  gcongr

theorem reduce_to_loopless
    (solve : ∀ {n : Nat} (_ : 0 < n) (A : Adjacency n) (w : Weights n),
      (∀ v : Fin n, ¬ (graph A).Adj v v) → ∃ L, Compact A w L)
    {n : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n) :
    ∃ L, Compact A w L := by
  have loopless (v : Fin n) : ¬ (graph (offDiagonal A)).Adj v v := by
    rw [graph_offDiagonal]
    exact EdgeFactorSearchDomain.no_self_edge (graph A) v
  obtain ⟨L,compact⟩ := solve positive (offDiagonal A) w loopless
  exact ⟨L,compact_lift positive A w compact⟩

end DirectedFlowCutGap.RationalLooplessCompactReduction
