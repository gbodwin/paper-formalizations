import DirectedFlowCutGap.AddressedQuadraticLightGraph
import DirectedFlowCutGap.AddressedDemandCorridorProduct
import DirectedFlowCutGap.AddressedCorridorDistanceFlags
import DirectedFlowCutGap.AddressedTunableSupportSearch

/-! Verify the modeled preparation of the full quadratic corridor and
its connection to the optimized support test at a supplied factor. -/
namespace DirectedFlowCutGap.AddressedQuadraticCorridor

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)

def build {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : Bits) : Adjacency n × ℕ :=
  let light := AddressedQuadraticLightGraph.build A w factor
  let demand := AddressedCorridorDistanceFlags.demand A w
  let reach := AddressedCorridorDistanceFlags.reach light.1 w
  let corridor := AddressedDemandCorridorProduct.build light.1 reach.1 demand.1
  (corridor.1,light.2+demand.2+reach.2+corridor.2+5)

theorem build_refines {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor : Bits)
    (dimension : n.size ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (build A w factor).1 = RationalQuadraticCorridorGuard.corridorAdjacency A w (value factor) := by
  let light := RationalQuadraticCorridorGuard.lightAdjacency A w (value factor)
  simp only [build,AddressedQuadraticLightGraph.build_refines]
  exact AddressedDemandCorridorProduct.build_refines light
    (AddressedCorridorDistanceFlags.reach light w).1 (AddressedCorridorDistanceFlags.demand A w).1
    (RationalClippedThresholdDistance.thresholdDemands A w)
    (AddressedCorridorDistanceFlags.reach_exact light w dimension fits)
    (AddressedCorridorDistanceFlags.demand_exact A w dimension fits)

def preparationBudget (n width : ℕ) : ℕ :=
  AddressedQuadraticLightGraph.budget n width + AddressedCorridorDistanceFlags.demandBudget n width +
    AddressedCorridorDistanceFlags.reachBudget n width + AddressedDemandCorridorProduct.budget n + 5

theorem build_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor : Bits)
    (dimension : n.size ≤ width) (inputFits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (factorFits : factor.length ≤ width) :
    (build A w factor).2 ≤ preparationBudget n width := by
  let light := AddressedQuadraticLightGraph.build A w factor
  let demand := AddressedCorridorDistanceFlags.demand A w
  let reach := AddressedCorridorDistanceFlags.reach light.1 w
  have first := AddressedQuadraticLightGraph.build_paid A w factor factorFits inputFits
  have second := AddressedCorridorDistanceFlags.demand_paid A w dimension inputFits
  have third := AddressedCorridorDistanceFlags.reach_paid light.1 w dimension inputFits
  have last := AddressedDemandCorridorProduct.build_paid light.1 reach.1 demand.1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add first second) third) last) 5

def search {n : ℕ} (A : Adjacency n) (w : Weights n)
    (vertices : Bits) (total : Fraction) (factor multiplier : Bits) : Bool × ℕ :=
  let corridor := build A w factor
  let guard := AddressedTunableSupportSearch.search corridor.1 w vertices total factor multiplier
  (guard.1,corridor.2+guard.2+4)

def searchBudget (n width : ℕ) : ℕ :=
  preparationBudget n width + AddressedTunableSupportSearch.budget n width + 4

theorem search_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (vertices : Bits) (total : Fraction) (factor multiplier : Bits)
    (dimension : n.size ≤ width) (verticesFit : vertices.length ≤ width)
    (inputFits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (totalFits : StoredBounded total width) (factorFits : factor.length ≤ width)
    (multiplierFits : multiplier.length ≤ width) :
    (search A w vertices total factor multiplier).2 ≤ searchBudget n width := by
  let corridor := build A w factor
  exact Nat.add_le_add_right (Nat.add_le_add (build_paid A w factor dimension inputFits factorFits)
    (AddressedTunableSupportSearch.search_paid corridor.1 w vertices total factor multiplier
      dimension verticesFit inputFits totalFits factorFits multiplierFits)) 4

theorem admits_clipped {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (vertices : Bits) (total : Fraction) (factor multiplier : Bits)
    (dimension : n.size ≤ width) (inputFits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (verticesExact : value vertices = n) (totalExact : (decode total).value = originalTotal A w)
    (enoughVertices : 2 ≤ n) (positiveFactor : 0 < value factor)
    (positiveMultiplier : 0 < value multiplier) (unit : 1 ≤ originalTotal A w)
    (positiveSpan : 0 < RationalOptimalPositiveSupport.spanBound (originalTotal A w)
      (value factor) (value multiplier))
    (passed : (search A w vertices total factor multiplier).1 = true) :
    RationalQuadraticCorridorGuard.clippedGuard A w (value factor) (value multiplier) = true := by
  simp only [search,build_refines A w factor dimension inputFits] at passed
  exact AddressedTunableSupportSearch.admits_clipped A w vertices total factor multiplier verticesExact
    totalExact enoughVertices positiveFactor positiveMultiplier unit positiveSpan passed

end DirectedFlowCutGap.AddressedQuadraticCorridor
