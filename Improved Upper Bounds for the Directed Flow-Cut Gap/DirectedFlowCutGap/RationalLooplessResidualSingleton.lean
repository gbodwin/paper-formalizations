import DirectedFlowCutGap.RationalLooplessResidualBudget
import DirectedFlowCutGap.MeasuredRescaleWire

/-! A subunit off-diagonal residual has no threshold path. The paid
off-diagonal arcs alone form an original-demand cut. -/
namespace DirectedFlowCutGap.RationalLooplessResidualSingleton

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalWeight modifiedWeight modifiedWeight_eq)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalResidualBudgetEdgeFamily (heavy)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le)
open BinaryArithmetic (Bits)
open RationalLooplessResidualBudget (residualTotal)
open EdgeFactorSearchDomain (withoutLoops threshold_eq)
open ExactFlowCutGap (efg heavy_cut_of_small_residual)

def cut {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) : Finset (Edge n) :=
  (heavy A w lower).filter (fun e => e.1 ≠ e.2)

private theorem cut_on_loopless_graph {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    cut A w lower = heavy A w lower ∩ graphEdges (withoutLoops (graph A)) := by
  ext e
  simp only [cut,Finset.mem_filter,Finset.mem_inter,mem_graphEdges]
  apply and_congr_right
  intro paid
  have arc := (mem_graphEdges (graph A) e).mp
    (arcSet_value A ▸ (Finset.mem_filter.mp paid).1)
  change e.1 ≠ e.2 ↔ (graph A).Adj e.1 e.2 ∧
    e ∈ (Finset.univ : Finset (Edge n)).filter (fun x => x.1 ≠ x.2)
  simp [arc]

theorem cut_valid {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat)
    (small : residualTotal A w lower < 1) :
    Good A w (cut A w lower) := by
  let H := cut A w lower
  let G := withoutLoops (graph A)
  let q := TinyEdgePreprocessing.weight (weights w)
  have mass := RationalLooplessResidualBudget.residualTotal_value A w lower
  change (residualTotal A w lower : ℝ≥0) =
    totalEdgeWeight (edgeDeletedGraph G (heavy A w lower ∩ graphEdges G)) q at mass
  have remaining : totalEdgeWeight (edgeDeletedGraph G H) q < 1 := by
    rw [show H = heavy A w lower ∩ graphEdges G from cut_on_loopless_graph A w lower,← mass]
    exact_mod_cast small
  have cutSolves := heavy_cut_of_small_residual G q H remaining
  refine ⟨?_,?_⟩
  · intro e member
    rw [← arcSet_value]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1
  · intro s t required path
    have target := TinyEdgePreprocessing.thresholdDemands_subset (graph A) (weights w)
      ((demands_iff A w (s,t)).mp required)
    rw [← threshold_eq (graph A) q] at target
    let loopless : SimplePath G s t :=
      path.restrictTo ((Finset.univ : Finset (Edge n)).filter (fun e => e.1 ≠ e.2))
        (fun e present => Finset.mem_filter.mpr ⟨Finset.mem_univ _,path.edge_ne present⟩)
    exact cutSolves s t target loopless

theorem singleton_marginal {n : Nat} (A : Adjacency n) (w : Weights n) {lower : Nat}
    (known : lower ≤ efg n (totalEdgeWeight (graph A) (weights w))) (e : Edge n) :
    (if e ∈ cut A w lower then (1 : ℝ) else 0) ≤
      2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  by_cases picked : e ∈ cut A w lower
  · have paid := (Finset.mem_filter.mp (Finset.mem_filter.mp picked).1).2
    have payment : (1 : ℝ) ≤ (lower : ℝ)*(modifiedWeight A w e : ℝ) := by exact_mod_cast paid
    have upper : modifiedWeight A w e ≤ 2*originalWeight A w e := by
      change (if originalWeight A w e ≤ (2*(n : ℚ≥0))⁻¹ then 0 else 2*originalWeight A w e) ≤ _
      split
      · exact bot_le
      · exact le_rfl
    have castUpper : (modifiedWeight A w e : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by exact_mod_cast upper
    have factor : (lower : ℝ) ≤ (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := Nat.cast_le.mpr known
    rw [ite_eq_left picked]
    calc
      _ ≤ (lower : ℝ)*(modifiedWeight A w e : ℝ) := payment
      _ ≤ (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(2*(originalWeight A w e : ℝ)) :=
        mul_le_mul factor castUpper (NNRat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by ring
  · rw [ite_eq_right picked]
    positivity

def choose {n : Nat} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  let lower := certifiedLower A w
  if residualTotal A w lower < 1 then some (cut A w lower) else none

theorem choose_spec {n : Nat} (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (selected : choose A w = some X) :
    Good A w X ∧ ∀ e, (if e ∈ X then (1 : ℝ) else 0) ≤
      2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  by_cases small : residualTotal A w (certifiedLower A w) < 1
  · have eq : cut A w (certifiedLower A w) = X := by
      simpa only [choose,ite_eq_left small,Option.some.injEq] using selected
    rw [← eq]
    exact ⟨cut_valid A w _ small,singleton_marginal A w (certifiedLower_le A w)⟩
  · simp only [choose,ite_eq_right small,reduceCtorEq] at selected

def drawSource (source tape : Bits) : Option (Σ n, Finset (Edge n) × Bits) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    (choose A w).map fun X => ⟨n,X,tape⟩

theorem drawSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    drawSource source tape = none := by
  simp [drawSource,invalid]

theorem drawSource_spec {source tape rest : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {X : Finset (Edge n)} (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (found : drawSource source tape = some ⟨n,X,rest⟩) :
    rest = tape ∧ Good A w X ∧ ∀ e, (if e ∈ X then (1 : ℝ) else 0) ≤
      2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  cases selected : choose A w with
  | none => simp [drawSource,decoded,selected] at found
  | some cut =>
    have same : cut = X ∧ tape = rest := by simpa [drawSource,decoded,selected] using found
    rw [← same.1]
    exact ⟨same.2.symm,choose_spec A w selected⟩

end DirectedFlowCutGap.RationalLooplessResidualSingleton
