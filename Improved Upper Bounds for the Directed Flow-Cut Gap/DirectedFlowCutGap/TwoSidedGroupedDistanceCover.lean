import DirectedFlowCutGap.DistancePotentialCover
import DirectedFlowCutGap.EdgeFactorOrientation

/-! A family can be built from source or destination distances, using the
smaller number of distinct nonempty reachable threshold target lists. -/
namespace DirectedFlowCutGap.TwoSidedGroupedDistanceCover

open scoped NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open DistancePotentialCover.Grouped (groupCount)
open EdgeFactorOrientation (transpose graph_transpose)
open EdgeFactorReversal (reverseGraph reversePath reversePath_edges threshold_reverse)
variable {n : Nat}

private def flip (w : Weights n) : Weights n :=
  Vector.ofFn fun u => Vector.ofFn fun v => w[v.val][u.val]

private theorem flip_weights (w : Weights n) : weights (flip w) = fun e => weights w e.swap := by
  funext e
  rcases e with ⟨u,v⟩
  simp only [weights,BinaryFractionalWalkOracle.decodeCost,RationalEdgeThresholds.cost,flip,
    Vector.getElem_ofFn,Prod.swap_prod_mk]

private def restore (X : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  X.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

private theorem restore_mem (X : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    e ∈ restore X ↔ e.swap ∈ X := by
  rw [restore,Finset.mem_map]
  constructor
  · rintro ⟨p,member,rfl⟩
    simpa only [Equiv.toEmbedding_apply,Equiv.prodComm_apply,Prod.swap_swap] using member
  · exact fun member => ⟨e.swap,member,Prod.swap_swap e⟩

private theorem restore_valid {A : Adjacency n} {w : Weights n} {X : Finset (Fin n × Fin n)}
    (arcs : X ⊆ graphEdges (graph (transpose A)))
    (cut : IsIntegralEdgeCut (graph (transpose A)) X (edgeThresholdDemands (graph (transpose A)) (weights (flip w)))) :
    restore X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) (restore X) (edgeThresholdDemands (graph A) (weights w)) := by
  rw [graph_transpose] at arcs cut
  rw [flip_weights] at cut
  constructor
  · unfold restore
    rw [← EdgeFactorReversal.graphEdges_reverse (graph A)]
    exact Finset.map_subset_map.mpr arcs
  · intro s t demand path
    obtain ⟨e,found,picked⟩ := cut t s ((threshold_reverse (graph A) (weights w) s t).mpr demand) (reversePath path)
    rw [reversePath_edges,Finset.mem_map] at found
    obtain ⟨original,listed,rfl⟩ := found
    exact ⟨original,listed,(restore_mem X original).mpr picked⟩

private theorem least_flip (A : Adjacency n) (w : Weights n) :
    RationalInstanceEdgeFactor.least (transpose A) (flip w) = RationalInstanceEdgeFactor.least A w := by
  have forward := RationalInstanceEdgeFactor.least_valid A w
  have backward := RationalInstanceEdgeFactor.least_valid (transpose A) (flip w)
  apply le_antisymm
  · apply RationalInstanceEdgeFactor.least_le_of_factor
    rw [graph_transpose,flip_weights]
    exact (EdgeFactorReversal.factor_reverse_iff (graph A) (weights w) _).mpr forward
  · apply RationalInstanceEdgeFactor.least_le_of_factor
    rw [graph_transpose,flip_weights] at backward
    exact EdgeFactorReversal.transfer_factor (graph A) (weights w) backward

def orientationCount (A : Adjacency n) (w : Weights n) : Nat :=
  min (groupCount A w) (groupCount (transpose A) (flip w))

theorem orientationCount_le_endpoints (A : Adjacency n) (w : Weights n) :
    orientationCount A w ≤ min (DistancePotentialCover.sourceCount A w)
      (DistancePotentialCover.sourceCount (transpose A) (flip w)) :=
  min_le_min (DistancePotentialCover.Grouped.groupCount_le_sourceCount A w)
    (DistancePotentialCover.Grouped.groupCount_le_sourceCount (transpose A) (flip w))

def family (A : Adjacency n) (w : Weights n) : List (Finset (Fin n × Fin n)) :=
  let reversed := transpose A
  let lengths := flip w
  if groupCount A w ≤ groupCount reversed lengths then DistancePotentialCover.Grouped.family A w
  else (DistancePotentialCover.Grouped.family reversed lengths).map restore

def exactFactor (A : Adjacency n) (w : Weights n) : Option Nat :=
  match DistancePotentialCover.Grouped.checkedExactFactor A w with
  | some k => some k
  | none => DistancePotentialCover.Grouped.checkedExactFactor (transpose A) (flip w)

theorem exactFactor_value (A : Adjacency n) (w : Weights n) {k : Nat}
    (returned : exactFactor A w = some k) : k = RationalInstanceEdgeFactor.least A w := by
  unfold exactFactor at returned
  split at returned
  · rename_i success
    obtain rfl := Option.some.inj returned
    exact DistancePotentialCover.Grouped.checkedExactFactor_value A w success
  · exact (DistancePotentialCover.Grouped.checkedExactFactor_value _ _ returned).trans (least_flip A w)

private theorem restore_count (X : List (Finset (Fin n × Fin n))) (e : Fin n × Fin n) :
    (X.map restore).countP (fun C => decide (e ∈ C)) = X.countP (fun C => decide (e.swap ∈ C)) := by
  rw [List.countP_map]
  congr 1
  funext C
  simp only [Function.comp_apply,restore_mem]

private theorem reverse_arc {A : Adjacency n} {e : Fin n × Fin n}
    (actual : e ∈ graphEdges (graph A)) : e.swap ∈ graphEdges (graph (transpose A)) := by
  rw [graph_transpose]
  apply (mem_graphEdges _ _).mpr
  change (graph A).Adj e.1 e.2
  exact (mem_graphEdges (graph A) e).mp actual

theorem family_spec (A : Adjacency n) (w : Weights n) :
    0 < (family A w).length ∧ (family A w).length ≤ 2*(orientationCount A w*n+1) ∧
      (∀ X ∈ family A w, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (family A w).length*(2*(orientationCount A w : ℝ≥0))*weights w e := by
  unfold family orientationCount
  dsimp only
  split
  · rename_i forward
    rw [min_eq_left forward]
    exact DistancePotentialCover.Grouped.family_spec A w
  · rename_i backward
    rw [min_eq_right (le_of_not_ge backward)]
    simp only [List.length_map]
    obtain ⟨positive,size,cuts,cap⟩ := DistancePotentialCover.Grouped.family_spec (transpose A) (flip w)
    refine ⟨positive,size,?_,?_⟩
    · intro X member
      obtain ⟨Y,listed,rfl⟩ := List.mem_map.mp member
      exact restore_valid (cuts Y listed).1 (cuts Y listed).2
    · intro e actual
      rw [restore_count]
      simpa only [flip_weights,Prod.swap_swap] using cap e.swap (reverse_arc actual)

theorem family_original_factor (A : Adjacency n) (w : Weights n)
    (enough : 2*orientationCount A w ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  intro e actual
  apply ((family_spec A w).2.2.2 e actual).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast enough) bot_le) bot_le

theorem exactFactor_complete (A : Adjacency n) (w : Weights n)
    (small : orientationCount A w ≤ 1) :
    exactFactor A w = some (RationalInstanceEdgeFactor.least A w) := by
  unfold orientationCount at small
  unfold exactFactor
  split
  · rename_i returned
    rw [DistancePotentialCover.Grouped.checkedExactFactor_value A w returned]
  · rename_i noForward
    have noSmall : ¬groupCount A w ≤ 1 := by
      intro h
      have someForward := DistancePotentialCover.Grouped.checkedExactFactor_complete_single A w h
      rw [noForward] at someForward
      contradiction
    have smallReverse : groupCount (transpose A) (flip w) ≤ 1 :=
      (min_le_iff.mp small).resolve_left noSmall
    rw [DistancePotentialCover.Grouped.checkedExactFactor_complete_single _ _ smallReverse,least_flip]

/-- Check the increments in the orientation that supplies the returned cuts. -/
def arcBudgetCheck (A : Adjacency n) (w : Weights n) (allowance : Nat) : Bool :=
  let reversed := transpose A
  let lengths := flip w
  if groupCount A w ≤ groupCount reversed lengths then
    DistancePotentialCover.Grouped.arcBudgetCheck A w allowance
  else DistancePotentialCover.Grouped.arcBudgetCheck reversed lengths allowance

theorem family_checked_marginal (A : Adjacency n) (w : Weights n) {allowance : Nat}
    (checked : arcBudgetCheck A w allowance = true) :
    ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (family A w).length*(2*(allowance : ℝ≥0))*weights w e := by
  intro e actual
  unfold family
  dsimp only
  unfold arcBudgetCheck at checked
  dsimp only at checked
  split
  · rename_i forward
    simp only [forward,ite_true] at checked
    exact DistancePotentialCover.Grouped.family_checked_marginal A w checked e actual
  · rename_i reverse
    simp only [reverse,ite_false] at checked
    rw [restore_count,List.length_map]
    simpa only [flip_weights,Prod.swap_swap] using
      DistancePotentialCover.Grouped.family_checked_marginal _ _ checked e.swap (reverse_arc actual)

theorem family_checked_original_factor (A : Adjacency n) (w : Weights n) {allowance : Nat}
    (checked : arcBudgetCheck A w allowance = true)
    (enough : 2*allowance ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
      (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  intro e actual
  apply (family_checked_marginal A w checked e actual).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast enough) bot_le) bot_le

theorem family_single_group {A : Adjacency n} {w : Weights n}
    (vertices : 4 ≤ n) (large : 1 < totalEdgeWeight (graph A) (weights w))
    (single : orientationCount A w ≤ 1) :
    (family A w).length ≤ 2*(n+1) ∧
      ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  have size := (family_spec A w).2.1
  have fit : orientationCount A w*n ≤ n := by simpa using Nat.mul_le_mul_right n single
  have factor := ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt vertices large
  exact ⟨size.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right fit 1)),
    family_original_factor A w (by omega)⟩

/-- The two automatic candidates give a certified integer upper bound for
the ideal factor, independently of which one yields the shorter list. -/
def bestAllowance (A : Adjacency n) (w : Weights n) : Nat :=
  min (DistancePotentialCover.Grouped.allowance A w)
    (DistancePotentialCover.Grouped.allowance (transpose A) (flip w))

theorem least_le_bestAllowance (A : Adjacency n) (w : Weights n) :
    RationalInstanceEdgeFactor.least A w ≤ bestAllowance A w := by
  unfold bestAllowance
  apply le_min (DistancePotentialCover.Grouped.least_le_allowance A w)
  rw [← least_flip A w]
  exact DistancePotentialCover.Grouped.least_le_allowance (transpose A) (flip w)

/-- The old checker and the automatic least-allowance test accept exactly
the same instances at a given integer threshold. -/
theorem bestAllowance_iff (A : Adjacency n) (w : Weights n) (b : Nat) :
    bestAllowance A w ≤ b ↔
      DistancePotentialCover.Grouped.arcBudgetCheck A w b = true ∨
        DistancePotentialCover.Grouped.arcBudgetCheck (transpose A) (flip w) b = true := by
  simp only [bestAllowance,min_le_iff,DistancePotentialCover.Grouped.arcBudgetCheck_iff_allowance]

end DirectedFlowCutGap.TwoSidedGroupedDistanceCover
