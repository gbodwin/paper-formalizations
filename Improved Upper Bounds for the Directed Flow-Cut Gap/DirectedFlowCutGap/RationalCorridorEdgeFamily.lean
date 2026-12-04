import DirectedFlowCutGap.RationalDemandPathCorridor
import DirectedFlowCutGap.RationalPositiveArcEdgeFamily

/-! Build and sample the original rational cut family on a graph
restricted to the original threshold-demand corridor. -/
namespace DirectedFlowCutGap.RationalCorridorEdgeFamily

open scoped NNRat NNReal ENNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands demands_iff weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalDemandPathCorridor (thresholdCorridor corridor_covers)
open ExactFlowCutGap (efg efg_mono_weight)

variable {n : Nat}

/-- Restrict the actual arc matrix using one computed corridor. -/
def restricted (A : Adjacency n) (w : Weights n) : Adjacency n :=
  let kept := thresholdCorridor A w
  Vector.ofFn fun s => Vector.ofFn fun t =>
    A[s.val][t.val] && decide ((s,t) ∈ kept)

theorem graph_restricted (A : Adjacency n) (w : Weights n) :
    graph (restricted A w) = restrictEdges (graph A) (thresholdCorridor A w) := by
  ext s t
  change (restricted A w)[s.val][t.val] = true ↔
    A[s.val][t.val] = true ∧ (s,t) ∈ thresholdCorridor A w
  simp [restricted]

theorem restricted_weight_le (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight (restricted A w) w e ≤ originalWeight A w e := by
  obtain ⟨s,t⟩ := e
  by_cases kept : (s,t) ∈ thresholdCorridor A w <;>
    cases arc : A[s.val][t.val] <;> simp [originalWeight,restricted,kept,arc]

private theorem factor_le (A : Adjacency n) (w : Weights n) :
    efg n (totalEdgeWeight (graph (restricted A w)) (weights w)) ≤
      efg n (totalEdgeWeight (graph A) (weights w)) := by
  by_cases hn : 0 < n
  · apply efg_mono_weight hn
    apply Finset.sum_le_sum_of_subset
    rw [graph_restricted]
    intro e present
    exact (mem_graphEdges (graph A) e).mpr ((mem_graphEdges _ e).mp present).1
  · have zero : n = 0 := by omega
    subst n
    have total (G : Digraph (Fin 0)) : totalEdgeWeight G (weights w) = 0 := by
      have arcs : graphEdges G = ∅ := by
        ext e
        exact Fin.elim0 e.1
      simp [totalEdgeWeight,arcs]
    rw [total, total]

private theorem marginal_le (A : Adjacency n) (w : Weights n) (e : Edge n) :
    8*(originalWeight (restricted A w) w e : ℝ)*
        (efg n (totalEdgeWeight (graph (restricted A w)) (weights w)) : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have weight : (originalWeight (restricted A w) w e : ℝ) ≤ (originalWeight A w e : ℝ) :=
    (NNRat.cast_le (K := ℝ)).mpr (restricted_weight_le A w e)
  have factor : (efg n (totalEdgeWeight (graph (restricted A w)) (weights w)) : ℝ) ≤
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := Nat.cast_le.mpr (factor_le A w)
  gcongr

/-- Validity lifts because the restriction keeps every original simple
demand path, and each path in the restriction is an original path. -/
theorem good_of_restricted (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (valid : Good (restricted A w) w X) : Good A w X := by
  have graphEq := graph_restricted A w
  constructor
  · intro e present
    have actual : (graph (restricted A w)).Adj e.1 e.2 :=
      (mem_graphEdges _ e).mp (valid.1 present)
    rw [graphEq] at actual
    exact (mem_graphEdges (graph A) e).mpr actual.1
  · intro s t listed path
    have far := (demands_iff A w (s,t)).mp listed
    have kept : path.edges ⊆ thresholdCorridor A w :=
      corridor_covers A (demands A w) listed path
    have localFar : (s,t) ∈ edgeThresholdDemands (graph (restricted A w)) (weights w) := by
      rw [graphEq]
      apply (coe_le_edgeDistance_iff _ _ s t 1).mpr
      intro p
      exact (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp far p.forgetRestriction
    have hits := valid.2 s t ((demands_iff (restricted A w) w (s,t)).mpr localFar)
    rw [graphEq] at hits
    obtain ⟨e,onPath,selected⟩ := hits (path.restrictTo (thresholdCorridor A w) kept)
    exact ⟨e,onPath,selected⟩

/-- Compute the restricted instance factor and build the existing
positive-arc family on the corridor. -/
def family (A : Adjacency n) (w : Weights n) : RationalWeakFamily.History (Edge n) :=
  RationalPositiveArcEdgeFamily.family (restricted A w) w

theorem family_length_le (A : Adjacency n) (w : Weights n) :
    let k := RationalPositiveArcEdgeFamily.count (restricted A w) w
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    (family A w).cuts.length ≤ RationalOriginalEdgeFamily.horizon A w (α : ℚ≥0) k := by
  let H := restricted A w
  let k := RationalPositiveArcEdgeFamily.count H w
  have budget : originalTotal H w ≤ originalTotal A w := Finset.sum_le_sum (fun e _ => restricted_weight_le A w e)
  have atMost : (efg n (totalEdgeWeight (graph H) (weights w)) : ℚ≥0) ≤
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℚ≥0) :=
    Nat.cast_le.mpr (factor_le A w)
  refine (RationalPositiveArcEdgeFamily.length_le_original_factor H w).trans ?_
  unfold RationalOriginalEdgeFamily.horizon RationalWeakFamily.edgeRounds RationalWeakFamily.edgeMagnitude
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.size_le_size
  apply Nat.ceil_mono
  gcongr

theorem family_spec (A : Adjacency n) (w : Weights n) :
    let L := (family A w).cuts
    (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have good := RationalPositiveArcEdgeFamily.family_spec (restricted A w) w
  refine ⟨fun X member => good_of_restricted A w (good.1 X member),fun e => (good.2 e).trans (marginal_le A w e)⟩

def draw (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool) :
    Option ((Option (Finset (Edge n)) × Nat) × EncodedSolverBits.Tape) :=
  RationalPositiveArcEdgeFamily.draw (restricted A w) w trials tape

theorem draw_used (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool)
    (enough : trials*FairBitWords.width (family A w).cuts.length ≤ tape.length) :
    ∃ cut paid used, draw A w trials tape = some ((cut,paid),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width (family A w).cuts.length :=
  RationalPositiveArcEdgeFamily.draw_used (restricted A w) w trials tape enough

theorem draw_valid (A : Adjacency n) (w : Weights n) {trials : Nat} {tape rest : List Bool}
    {cut : Finset (Edge n)} {paid used : Nat}
    (played : draw A w trials tape = some ((some cut,paid),(rest,used))) : Good A w cut :=
  good_of_restricted A w (RationalPositiveArcEdgeFamily.draw_valid (restricted A w) w played)

theorem draw_law (A : Adjacency n) (w : Weights n) (trials : Nat) :
    let L := (family A w).cuts
    let q := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have spec := RationalPositiveArcEdgeFamily.draw_law (restricted A w) w trials
  refine ⟨spec.1,fun e => (spec.2 e).trans (marginal_le A w e)⟩

end DirectedFlowCutGap.RationalCorridorEdgeFamily
