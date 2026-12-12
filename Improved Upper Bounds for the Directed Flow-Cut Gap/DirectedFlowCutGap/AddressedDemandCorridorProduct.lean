import DirectedFlowCutGap.AddressedBooleanMatrix
import DirectedFlowCutGap.RationalQuadraticCorridorGuard

/-! With supplied reachability and threshold demand matrices, compute
the conservative corridor as the actual arc mask intersected with
two Boolean products. -/
namespace DirectedFlowCutGap.AddressedDemandCorridorProduct

open BinaryFractionalWalkOracle (Adjacency)
open AddressedBooleanMatrix

def build {n : ℕ} (light reachable demands : Adjacency n) : Adjacency n × ℕ :=
  let incoming := transpose reachable
  let fromSources := product incoming.1 demands
  let toTargets := product fromSources.1 incoming.1
  let retained := intersection light toTargets.1
  (retained.1,incoming.2+fromSources.2+toTargets.2+retained.2+6)

theorem build_cell {n : ℕ} (light reachable demands : Adjacency n) (u v : Fin n) :
    (build light reachable demands).1[u.val][v.val] = true ↔
      light[u.val][v.val] = true ∧ ∃ s t : Fin n,
        reachable[s.val][u.val] = true ∧ demands[s.val][t.val] = true ∧ reachable[v.val][t.val] = true := by
  simp only [build,intersection_cell,product_cell,transpose_cell]
  exact and_congr_right fun _ => ⟨
    fun ⟨t,⟨s,left,listed⟩,right⟩ => ⟨s,t,left,listed,right⟩,
    fun ⟨s,t,left,listed,right⟩ => ⟨t,⟨s,left,listed⟩,right⟩⟩

def budget (n : ℕ) : ℕ :=
  transposeBudget n + productBudget n + productBudget n + intersectionBudget n + 6

theorem build_paid {n : ℕ} (light reachable demands : Adjacency n) :
    (build light reachable demands).2 ≤ budget n := by
  let incoming := transpose reachable
  let fromSources := product incoming.1 demands
  let toTargets := product fromSources.1 incoming.1
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (transpose_paid reachable) (product_paid incoming.1 demands))
      (product_paid fromSources.1 incoming.1)) (intersection_paid light toTargets.1)) 6

private theorem refines_cell {n : ℕ} (light reachable demands : Adjacency n)
    (ordered : List (Fin n × Fin n))
    (reachExact : ∀ s t : Fin n, reachable[s.val][t.val] = true ↔
      s = t ∨ (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs light).toFinset)
    (demandExact : ∀ s t : Fin n, demands[s.val][t.val] = true ↔ (s,t) ∈ ordered)
    (u v : Fin n) :
    (build light reachable demands).1[u.val][v.val] =
      (RationalQuadraticCorridorGuard.adjacencyFromArcs
        (RationalDemandPathCorridor.corridor light ordered))[u.val][v.val] := by
  apply Bool.eq_iff_iff.mpr
  rw [build_cell]
  simp only [RationalQuadraticCorridorGuard.adjacencyFromArcs,Vector.getElem_ofFn,
    Fin.eta,decide_eq_true_eq,RationalDemandPathCorridor.corridor,Finset.mem_filter,Finset.mem_univ,
    true_and,Bool.and_eq_true,List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s,t,left,listed,right⟩
    exact ⟨(s,t),(demandExact s t).mp listed,
      decide_eq_true_eq.mpr ((reachExact s u).mp left),
      decide_eq_true_eq.mpr ((reachExact v t).mp right)⟩
  · rintro ⟨⟨s,t⟩,listed,left,right⟩
    exact ⟨s,t,(reachExact s u).mpr (decide_eq_true_eq.mp left),
      (demandExact s t).mpr listed,(reachExact v t).mpr (decide_eq_true_eq.mp right)⟩

theorem build_refines {n : ℕ} (light reachable demands : Adjacency n)
    (ordered : List (Fin n × Fin n))
    (reachExact : ∀ s t : Fin n, reachable[s.val][t.val] = true ↔
      s = t ∨ (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs light).toFinset)
    (demandExact : ∀ s t : Fin n, demands[s.val][t.val] = true ↔ (s,t) ∈ ordered) :
    (build light reachable demands).1 =
      RationalQuadraticCorridorGuard.adjacencyFromArcs
        (RationalDemandPathCorridor.corridor light ordered) := by
  apply Vector.ext
  intro u inside
  apply Vector.ext
  intro v reached
  exact refines_cell light reachable demands ordered reachExact demandExact ⟨u,inside⟩ ⟨v,reached⟩

end DirectedFlowCutGap.AddressedDemandCorridorProduct
