import DirectedFlowCutGap.AddressedQuadraticGuardWire
import DirectedFlowCutGap.AddressedResidualHopSourcePolynomial

/-! Bound the recorded literal guard work by one polynomial in the total
length of the source, factor and multiplier. -/
namespace DirectedFlowCutGap.AddressedQuadraticGuardSourcePolynomial

open BinaryArithmetic (Bits)
open RationalExactEdgeOracle (arcSet)
open AddressedResidualHopSourcePolynomial (tableEnvelope table_exact table_eval table_mono)
open Polynomial

private def arrayCost {R : Type*} [Semiring R] (n : R) : R :=
  n^2+15*n+2

private def matrixCost {R : Type*} [Semiring R] (n row cell : R) : R :=
  n*(row+(n*cell+arrayCost n))+arrayCost n

private def lightCell {R : Type*} [Semiring R] (width : R) : R :=
  512*(width+1)^2+16*(2*width+1)+4

private def lightCost {R : Type*} [Semiring R] (n width : R) : R :=
  512*(width+7)^2 + matrixCost n 17 (18+lightCell (width+6))+3

private def comparisonCost {R : Type*} [Semiring R] (width : R) : R :=
  2048*(width+1)^2+2

private def demandCost {R : Type*} [Semiring R] (n width : R) : R :=
  let cell := 17+comparisonCost (n*(width+2)+1)
  let projection := n*(n*cell+arrayCost n+2)+arrayCost n
  tableEnvelope n width + projection + 3

private def reachCost {R : Type*} [Semiring R] (n : R) : R :=
  AddressedClosureRows.budget n+
    MeasuredDirectDemandMask.tableBudget n (MeasuredDirectDemandMask.comparisonCap n+21)+3

private def productCost {R : Type*} [Semiring R] (n : R) : R :=
  matrixCost n 2 16 + matrixCost n 9 (n*27+1) + matrixCost n 9 (n*27+1) +
    matrixCost n 17 17 + 6

private def spanWidth {R : Type*} [Semiring R] (width : R) : R := 4*width+2

private def spanCost {R : Type*} [Semiring R] (width : R) : R :=
  32*(width+2)+2560*(spanWidth width+1)^2+12

private def cutoffWidth {R : Type*} [Semiring R] (width : R) : R := 2*width+2

private def cutoffCost {R : Type*} [Semiring R] (width : R) : R :=
  32*(width+4)+512*(cutoffWidth width+1)^2+12*(cutoffWidth width+1)+6

private def supportDistanceCost {R : Type*} [Semiring R] (n width comparison : R) : R :=
  matrixCost n 9 (9+4*(width+1)) + tableEnvelope n width + tableEnvelope n (n+1) +
    (n*n*(31+2*comparisonCost comparison)+arrayCost (n*n)) + 10*(n*n)+5

private def searchCostWith {R : Type*} [Semiring R] (n width comparison : R) : R :=
  (lightCost n width + demandCost n width + reachCost n + productCost n + 5) +
    (512*(width+1)^2 + (cutoffCost (2*width) +
      matrixCost n 9 (9+2048*(cutoffWidth (2*width)+1)^2)+3) +
      (spanCost (width+1)+supportDistanceCost n (width+1) comparison+4)+4) + 4

private def comparisonWidth {R : Type*} [Semiring R] (n width : R) : R :=
  (n*(width+3)+1)+(n*3+1)+spanWidth (width+1)

private theorem searchCost_le {n width : ℕ} :
    AddressedReflexiveCorridor.searchRowsBudget n width ≤ searchCostWith n width (comparisonWidth n width) := by
  let cmp := max (n*(width+1+2)+1) (max (n*3+1) (spanWidth (width+1)))
  change searchCostWith n width cmp ≤ _
  have cap : cmp ≤ comparisonWidth n width := by
    unfold cmp comparisonWidth
    apply max_le
    · have dimensions : n*(width+1+2) = n*(width+3) := by ring
      omega
    · exact max_le (by omega) (by omega)
  unfold searchCostWith supportDistanceCost comparisonCost
  gcongr

private theorem reachCost_mono {n m : ℕ} (dim : n ≤ m) : reachCost n ≤ reachCost m := by
  unfold reachCost AddressedClosureRows.budget MeasuredDirectDemandMask.tableBudget
    MeasuredDirectDemandMask.comparisonCap BinaryArrayBatch.childCeiling
  have flagPack := AddressedFlagVector.packBudget_mono dim
  have flagRead := AddressedFlagVector.readBudget_mono dim
  change AddressedFlagVector.packBudget n+
    ClosedShortcutMatrix.budgetWithFlags n (n*AddressedFlagVector.packBudget n+(n^2+15*n+2))
      (AddressedFlagVector.readBudget n+8) (AddressedFlagVector.readBudget n) + 4 + _ + 3 ≤
    AddressedFlagVector.packBudget m+
    ClosedShortcutMatrix.budgetWithFlags m (m*AddressedFlagVector.packBudget m+(m^2+15*m+2))
      (AddressedFlagVector.readBudget m+8) (AddressedFlagVector.readBudget m) + 4 + _ + 3
  have rowsPack : n*AddressedFlagVector.packBudget n+(n^2+15*n+2) ≤
      m*AddressedFlagVector.packBudget m+(m^2+15*m+2) := by gcongr
  have closure := ClosedShortcutMatrix.budgetWithFlags_mono dim rowsPack
    (Nat.add_le_add_right flagRead 8) flagRead
  gcongr

private theorem searchCost_mono {n m width bound : ℕ} (dim : n ≤ m) (fields : width ≤ bound) :
    searchCostWith n width (comparisonWidth n width) ≤ searchCostWith m bound (comparisonWidth m bound) := by
  have reachable := reachCost_mono dim
  have first := table_mono dim fields
  have second := table_mono dim (Nat.add_le_add_right fields 1)
  have third := table_mono dim (Nat.add_le_add_right dim 1)
  simp only [table_exact] at first second third
  dsimp only [searchCostWith,lightCost,lightCell,demandCost,productCost,cutoffCost,cutoffWidth,
    spanCost,supportDistanceCost,comparisonWidth,spanWidth,comparisonCost,matrixCost,arrayCost]
  gcongr

private def controlsCost {R : Type*} [Semiring R] (width compared : R) : R :=
  17*(compared+1)+8*(width+1)+4

private def massCost {R : Type*} [Semiring R] (n arcs width terms : R) : R :=
  n*n*(6*BinaryVectorAccess.budget width+9)+3 + 16384*(width+3)^2*terms^2+8*arcs+4

private def thresholdCost {R : Type*} [Semiring R] (width : R) : R :=
  2048*(width+1)^2+spanCost width+4*(spanWidth width+1)+5

private def checkedWidth {R : Type*} [Semiring R] (n width : R) : R :=
  width + n*n*(width+1)+1

private def graphCost {R : Type*} [Semiring R] (n arcs width : R) : R :=
  let B := checkedWidth n width
  16*(width+1)^2 + controlsCost width (width+2) + massCost n arcs width (arcs+1) +
    thresholdCost B + searchCostWith n B (comparisonWidth n B)+6

private theorem graphCost_le {n arcs width : ℕ} :
    AddressedQuadraticGraphSearch.reflexiveBudget n arcs width ≤ graphCost n arcs width := by
  let W := max width (n*n*(width+1)+1)
  let B := checkedWidth n width
  change 16*(width+1)^2 + controlsCost width (max 2 width) + massCost n arcs width (max 1 arcs) +
    thresholdCost W + AddressedReflexiveCorridor.searchRowsBudget n W + 6 ≤ _
  have widthLe : W ≤ B := max_le (by unfold B checkedWidth; omega) (by unfold B checkedWidth; omega)
  have controls : max 2 width ≤ width+2 := max_le (by omega) (by omega)
  have terms : max 1 arcs ≤ arcs+1 := max_le (by omega) (by omega)
  have search := searchCost_le.trans (searchCost_mono (n := n) le_rfl widthLe)
  dsimp only [graphCost,controlsCost,massCost,thresholdCost,spanCost,spanWidth]
  gcongr

private theorem graphCost_mono {n m arcs count width bound : ℕ}
    (dim : n ≤ m) (amount : arcs ≤ count) (fields : width ≤ bound) :
    graphCost n arcs width ≤ graphCost m count bound := by
  have check : checkedWidth n width ≤ checkedWidth m bound := by
    unfold checkedWidth
    gcongr
  have search := searchCost_mono dim check
  dsimp only [graphCost,controlsCost,massCost,thresholdCost,spanCost,spanWidth,BinaryVectorAccess.budget]
  gcongr

private def extra {R : Type*} [Semiring R] (length : R) : R :=
  20*length*length+12*length+8+5 + graphCost length (length*length) length+4

noncomputable def sourcePolynomial : Polynomial ℕ :=
  ChargedSourceAssembly.parsePolynomial + extra X

private theorem sourcePolynomial_eval (length : ℕ) :
    sourcePolynomial.eval length = ChargedSourceAssembly.parseBudget length + extra length := by
  simp only [sourcePolynomial,ChargedSourceAssembly.parsePolynomial_eval,extra,graphCost,thresholdCost,
    controlsCost,massCost,BinaryVectorAccess.budget,checkedWidth,searchCostWith,spanCost,spanWidth,
    cutoffCost,cutoffWidth,comparisonWidth,supportDistanceCost,table_eval,comparisonCost,lightCost,
    lightCell,demandCost,reachCost,AddressedClosureRows.budget_eval,MeasuredDirectDemandMask.tableBudget,
    MeasuredDirectDemandMask.comparisonCap,BinaryArrayBatch.childCeiling,productCost,matrixCost,arrayCost,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,
    Polynomial.eval_zero,Polynomial.eval_one]

private theorem sourceBudget_le {n arcs width length sourceLength : ℕ}
    (dim : n ≤ length) (count : arcs ≤ length*length) (fields : width ≤ length)
    (parse : sourceLength ≤ length) :
    MeasuredRescaleWire.unpackBudget n sourceLength+
      AddressedQuadraticGraphSearch.reflexiveBudget n arcs width+4 ≤ sourcePolynomial.eval length := by
  have search := graphCost_le.trans (graphCost_mono dim count fields)
  have parser : ChargedSourceAssembly.parseBudget sourceLength ≤ ChargedSourceAssembly.parseBudget length := by
    rw [← ChargedSourceAssembly.parsePolynomial_eval,← ChargedSourceAssembly.parsePolynomial_eval]
    simp only [ChargedSourceAssembly.parsePolynomial,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one]
    gcongr
  rw [sourcePolynomial_eval]
  change ChargedSourceAssembly.parseBudget sourceLength+(20*n*n+12*n+8)+5+
    AddressedQuadraticGraphSearch.reflexiveBudget n arcs width+4 ≤ _
  unfold extra
  have layout : 20*n*n+12*n+8 ≤ 20*length*length+12*length+8 := by gcongr
  omega

theorem runReflexive_polynomial (source factor multiplier : Bits) :
    (AddressedQuadraticGuardWire.runReflexive source factor multiplier).2 ≤
      sourcePolynomial.eval (source.length+factor.length+multiplier.length) := by
  let length := source.length+factor.length+multiplier.length
  have sourceFits : source.length ≤ length := by unfold length; omega
  have stored : AddressedQuadraticGuardWire.width source factor multiplier ≤ length := by
    unfold AddressedQuadraticGuardWire.width length
    exact max_le (by omega) (max_le (by omega) (by omega))
  apply (AddressedQuadraticGuardWire.runReflexive_paid source factor multiplier).trans
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    change MeasuredRescaleWire.unpackBudget (((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0)
      source.length + ((MeasuredRescaleWire.unpack source).map fun ⟨n,(A,_)⟩ =>
        AddressedQuadraticGraphSearch.reflexiveBudget n (arcSet A).card
          (AddressedQuadraticGuardWire.width source factor multiplier)).getD 0 + 4 ≤ _
    simp only [parsed,Option.map_none,Option.getD_none,Nat.add_zero]
    have total := sourceBudget_le (n := 0) (arcs := 0) (Nat.zero_le length)
      (Nat.zero_le _) stored sourceFits
    exact (Nat.add_le_add_right (Nat.le_add_right _ _) 4).trans total
  | some data =>
    obtain ⟨n,A,w⟩ := data
    have dimension := (MeasuredRescaleWire.unpack_fields parsed).1.trans sourceFits
    have arcs : (arcSet A).card ≤ length*length := by
      refine (Finset.card_le_univ (arcSet A)).trans ?_
      rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul dimension dimension
    change MeasuredRescaleWire.unpackBudget (((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0)
      source.length + ((MeasuredRescaleWire.unpack source).map fun ⟨n,(A,_)⟩ =>
        AddressedQuadraticGraphSearch.reflexiveBudget n (arcSet A).card
          (AddressedQuadraticGuardWire.width source factor multiplier)).getD 0 + 4 ≤ _
    simp only [parsed,Option.map_some,Option.getD_some]
    exact sourceBudget_le dimension arcs stored sourceFits

end DirectedFlowCutGap.AddressedQuadraticGuardSourcePolynomial
