import DirectedFlowCutGap.RationalDemandLightLayerGuard
import DirectedFlowCutGap.RationalWeightedTriangleFactor
import DirectedFlowCutGap.ExactSmallEdgeFactors

open DirectedFlowCutGap
open DirectedFlowCutGap.ExactFlowCutGap
open DirectedFlowCutGap.WeakDecomposition
open scoped NNReal NNRat
open RationalWeightedTriangleFactor (triangle)
open RationalDemandLightLayerGuard (accepts)
open RationalEdgeThresholds (Weights)

private def cycle (e : Fin 3 × Fin 3) : Bool := triangle[e.1.val][e.2.val]

private def light (e : Fin 3 × Fin 3) : Bool := decide (e = (0, 1))

private def targets (_ : Fin 3) : List (Fin 3) := List.finRange 3

private def sixtyFourth : BinaryRational.Fraction :=
  ⟨[true], [false, false, false, false, false, false, true], by decide⟩

private def cycleWeights : Weights 3 :=
  let z := BinaryRational.zero
  let unit := BinaryRational.one
  #v[#v[z,sixtyFourth,z],#v[z,z,unit],#v[unit,z,z]]

def main : IO Unit := do
  let rows (s : Fin 3) := (List.range 3).map fun i => (lightLabelRow cycle light s i).toList
  unless rows 0 == [[0, -3, -3], [-3, 1, -3], [-3, -2, 1]] do
    throw (IO.userError s!"unexpected forward cyclic rows: {rows 0}")
  IO.println "PASS cyclic source zero propagates one marked arc"
  unless rows 2 == [[-3, -3, 0], [0, -2, -3], [-3, 1, -2]] do
    throw (IO.userError s!"unexpected backward cyclic rows: {rows 2}")
  IO.println "PASS cyclic source two reaches the marked arc on step two"
  unless lightLabelGuard cycle light targets 1 do
    throw (IO.userError "cyclic graph should pass the bound of one light arc")
  IO.println "PASS cyclic rows satisfy the bound of one for all targets"
  if lightLabelGuard cycle light targets 0 then
    throw (IO.userError "cyclic graph should fail the bound of zero light arcs")
  IO.println "PASS cyclic rows reject the bound of zero"

  unless accepts triangle cycleWeights 3 1 2 do
    throw (IO.userError "original rational demands and exact cutoff should pass")
  IO.println "PASS rational cycle accepts the bound of one at supplied factor two"
  if accepts triangle cycleWeights 3 0 2 then
    throw (IO.userError "an original rational demand needs a positive light arc on a path")
  IO.println "PASS rational cycle declines an insufficient light-count bound"

namespace DirectedFlowCutGap.ExactFlowCutGap.LightLayerExample

private def G : Digraph (Fin 3) where
  Adj u v := cycle (u,v) = true

private noncomputable def w (e : Fin 3 × Fin 3) : ℝ≥0 :=
  if light e then 1/64 else 1

private theorem flatEdges :
    graphEdges G = ({(0,1), (1,2), (2,0)} : Finset (Fin 3 × Fin 3)) := by
  classical
  ext ⟨u,v⟩
  rw [mem_graphEdges]
  fin_cases u <;> fin_cases v <;> norm_num [G, cycle, Fin.ext_iff, triangle]

private theorem weightSum : totalEdgeWeight G w = 129/64 := by
  classical
  rw [totalEdgeWeight, flatEdges]
  norm_num [Finset.sum_insert, w, light]

private theorem clip (e : Fin 3 × Fin 3) : min 1 (w e) = w e := by
  apply min_eq_right
  unfold w
  split
  · apply NNReal.coe_le_coe.mp
    push_cast
    norm_num
  · exact le_rfl

private theorem gap : efg 3 (totalEdgeWeight G w) = 2 :=
  efg_three_eq_two (by
    rw [weightSum]
    apply NNReal.coe_le_coe.mp
    push_cast
    norm_num)

private theorem cutoff : originalLightCutoff 3 (efg 3 (totalEdgeWeight G w)) = 1/24 := by
  rw [gap]
  norm_num [originalLightCutoff]

theorem cyclicLightFamily :
    let W := totalEdgeWeight G w
    ∃ T ≤ smallMassHorizon 3 3 W 2, 0 < T ∧
      ∃ X : Fin T → Finset (Fin 3 × Fin 3),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 32 * (w e : ℝ) := by
  classical
  have result := edge_uniform_of_checked_light_layers_at_scale
    (n := 3) (k := 3) (j := 1) (by decide) (by decide) (by decide) G w cycle light targets
    (by
      simp only [clip, Nat.cast_one, one_mul, weightSum]
      apply NNReal.coe_le_coe.mp
      push_cast
      norm_num)
    (fun e he => (mem_graphEdges G _).mp he) ?_
    (fun _ t _ => List.mem_finRange t) (by decide)
  · norm_num [gap] at result
    simpa using result
  · dsimp only
    rw [cutoff]
    simp_rw [clip]
    intro e he positive
    have adjacency := (mem_graphEdges G _).mp he
    rw [flatEdges] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    have heavy : ¬(1 : ℝ≥0) ≤ 1/24 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num
    rcases he with rfl | rfl | rfl
    · decide
    · rw [lightWeight, actualEdgeWeight_of_adj G w adjacency] at positive
      norm_num [w, light, heavy] at positive
    · rw [lightWeight, actualEdgeWeight_of_adj G w adjacency] at positive
      norm_num [w, light, heavy] at positive

end DirectedFlowCutGap.ExactFlowCutGap.LightLayerExample
