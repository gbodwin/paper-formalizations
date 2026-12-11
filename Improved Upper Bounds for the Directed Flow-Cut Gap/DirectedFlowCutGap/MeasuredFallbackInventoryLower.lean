import DirectedFlowCutGap.MeasuredFallbackCutEnumeration

/-! The exhaustive mask inventory has an exponential recorded-work
lower bound whenever this stage is reached with many eligible arcs. -/
namespace DirectedFlowCutGap.MeasuredFallbackInventoryLower

open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open MeasuredFallbackCutMasks (enumerate enumerate_length)
open MeasuredFallbackCutEnumeration (buildPreparedMasks)

theorem enumerate_work_lower {n : Nat} (edges : List (Edge n)) :
    2^edges.length ≤ (enumerate edges).2 := by
  cases edges with
  | nil => simp [enumerate]
  | cons edge tail =>
    simp only [List.length_cons,Nat.pow_succ,enumerate,enumerate_length]
    omega

private def eligible {n : Nat} (A : Adjacency n) (avoid : Finset (Edge n)) : List (Edge n) :=
  ((RetainedTapeInput.allPairs n).filter fun e => A[e.1.val][e.2.val]).filter fun e => e ∉ avoid

private theorem eligible_length {n : Nat} (A : Adjacency n) (avoid : Finset (Edge n)) :
    (eligible A avoid).length = (arcSet A \ avoid).card := by
  have distinct : (eligible A avoid).Nodup :=
    ((RetainedTapeInput.allPairs_nodup n).filter _).filter _
  have contents : (eligible A avoid).toFinset = arcSet A \ avoid := by
    ext e
    simp only [eligible,List.mem_toFinset,List.mem_filter,RetainedTapeInput.mem_allPairs,true_and,
      decide_eq_true_eq,Finset.mem_sdiff,arcSet_value,mem_graphEdges]
    rfl
  rw [← contents,List.toFinset_card_of_nodup distinct]

theorem buildPreparedMasks_work_lower {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) :
    2^(arcSet A \ avoid).card ≤ (buildPreparedMasks A D avoid).2 := by
  have work := enumerate_work_lower (eligible A avoid).reverse
  rw [List.length_reverse,eligible_length] at work
  refine work.trans ?_
  unfold buildPreparedMasks
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

def complete {n : Nat} : Adjacency n := Vector.replicate n (Vector.replicate n true)

theorem complete_build_work_lower (n : Nat) (D : List (Edge n)) :
    2^(n*n) ≤ (buildPreparedMasks (complete (n := n)) D ∅).2 := by
  have arcs : arcSet (complete (n := n)) = Finset.univ := by
    ext e
    simp only [arcSet_value,mem_graphEdges,Finset.mem_univ,iff_true]
    change (complete (n := n))[e.1.val][e.2.val] = true
    simp [complete]
  simpa only [arcs,Finset.sdiff_empty,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
    buildPreparedMasks_work_lower complete D ∅

def completeLoopless {n : Nat} : Adjacency n :=
  Vector.ofFn fun row => Vector.ofFn fun column => decide (row ≠ column)

theorem completeLoopless_build_work_lower (n : Nat) (D : List (Edge n)) :
    2^(n*(n-1)) ≤ (buildPreparedMasks (completeLoopless (n := n)) D ∅).2 := by
  have arcs : arcSet (completeLoopless (n := n)) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext e
    simp only [arcSet_value,mem_graphEdges,Finset.mem_offDiag,Finset.mem_univ,true_and]
    change ((completeLoopless (n := n))[e.1.val][e.2.val] = true) ↔ _
    simp [completeLoopless]
  simpa only [arcs,Finset.sdiff_empty,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,
    Nat.mul_sub_left_distrib,Nat.mul_one] using buildPreparedMasks_work_lower completeLoopless D ∅

end DirectedFlowCutGap.MeasuredFallbackInventoryLower
