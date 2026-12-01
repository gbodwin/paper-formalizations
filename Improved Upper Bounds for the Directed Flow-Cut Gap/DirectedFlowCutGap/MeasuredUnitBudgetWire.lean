import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.RationalUnitBudgetEdgeWire

/-! An original graph-frame entry with charged parsing, weight checking and
family preparation. The selected family still uses the checked literal fair
bit sampler. -/
namespace DirectedFlowCutGap.MeasuredUnitBudgetWire

open BinaryArithmetic (Bits)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)

private def weights {n : ℕ} (D : EncodedEdgeInput.Input n) : Weights n :=
  Vector.ofFn fun s => Vector.ofFn fun t => D.costs[(finProdFinEquiv (s,t)).val]

private def matrixWork (n : ℕ) : ℕ := 20*n*n+12*n+8

private def drawTyped {n : ℕ} (cuts : List (Finset (Edge n))) (trials : ℕ) (tape : Bits) : Draw n :=
  EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape

/-- Prepare the ordered family and retain the original parsing and preparation fee. -/
def prepare (source : Bits) : Option (Σ n, List (Finset (Edge n))) × ℕ :=
  let parsed := ChargedSourceAssembly.edge source
  match parsed.1 with
  | none => (none,parsed.2+4)
  | some ⟨n,D⟩ =>
    if D.demands.isEmpty then
      let ready := MeasuredUnitBudgetPreparation.prepare D.adjacency (weights D)
      (ready.1.map (fun cuts => ⟨n,cuts⟩),parsed.2+ready.2+matrixWork n)
    else (none,parsed.2+6)

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) × ℕ :=
  let ready := prepare source
  (ready.1.map (fun ⟨n,cuts⟩ => ⟨n,drawTyped cuts trials tape⟩),ready.2)

def budget (n width : ℕ) : ℕ :=
  ChargedSourceAssembly.parseBudget width+MeasuredUnitBudgetPreparation.budget n (width+1)+matrixWork n+6

theorem prepare_spec (source : Bits) :
    (prepare source).1 = ((MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
      if 0<n ∧ RationalEdgeDecomposition.originalTotal A w=1 then
        some ⟨n,RationalUnitBudgetEdgeFamily.cuts A w⟩ else none) ∧
      (prepare source).2 ≤ budget
        (((ChargedSourceAssembly.edge source).1.map Sigma.fst).getD 0) source.length := by
  have parsePaid := ChargedSourceAssembly.edge_paid source
  unfold prepare MeasuredRescaleWire.unpack MeasuredRescaleWire.parse
  rw [← ChargedSourceAssembly.edge_value]
  dsimp only
  cases parse : (ChargedSourceAssembly.edge source).1 with
  | none =>
    refine ⟨rfl,?_⟩
    change (ChargedSourceAssembly.edge source).2+4 ≤ budget 0 source.length
    unfold budget
    omega
  | some frame =>
    obtain ⟨n,D⟩ := frame
    by_cases noDemands : D.demands.isEmpty = true
    · have size := ChargedSourceAssembly.edge_dimensions parse
      have width : n.size ≤ source.length+1 := by
        have small : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
        omega
      have fit (e : Edge n) : BinaryRational.StoredBounded (weights D)[e.1.val][e.2.val] (source.length+1) := by
        simp only [weights,Vector.getElem_ofFn,Fin.eta]
        have membership : D.costs[(finProdFinEquiv e).val] ∈ D.costs.toList :=
          Vector.mem_toList_iff.mpr (Vector.getElem_mem (finProdFinEquiv e).isLt)
        exact BinaryFractionalWalkBounds.stored_mono (size.2.2 _ membership) (Nat.le_succ _)
      have ready := MeasuredUnitBudgetPreparation.prepare_spec D.adjacency (weights D)
        (Nat.succ_pos _) width fit
      simp only [noDemands,ite_true,Option.filter_some,Option.map_some,Option.bind_some,Option.getD_some]
      refine ⟨?_,?_⟩
      · rw [ready.1]
        change (if 0<n ∧ RationalEdgeDecomposition.originalTotal D.adjacency (weights D)=1 then
            some (RationalUnitBudgetEdgeFamily.cuts D.adjacency (weights D)) else none).map
              (fun cuts => (⟨n,cuts⟩ : Σ k, List (Finset (Edge k)))) =
          if 0<n ∧ RationalEdgeDecomposition.originalTotal D.adjacency (weights D)=1 then
            some ⟨n,RationalUnitBudgetEdgeFamily.cuts D.adjacency (weights D)⟩
          else none
        split <;> rfl
      · unfold budget
        have charged : (MeasuredUnitBudgetPreparation.prepare D.adjacency (weights D)).2 ≤
            MeasuredUnitBudgetPreparation.budget n (source.length+1) := ready.2
        omega
    · have refused : D.demands.isEmpty=false := Bool.eq_false_of_not_eq_true noDemands
      simp [refused,Option.filter_some]
      unfold budget
      omega

theorem draw_spec (source : Bits) (trials : ℕ) (tape : Bits) :
    (draw source trials tape).1=RationalUnitBudgetEdgeWire.draw source trials tape ∧
      (draw source trials tape).2 ≤ budget
        (((ChargedSourceAssembly.edge source).1.map Sigma.fst).getD 0) source.length := by
  have measured := prepare_spec source
  refine ⟨?_,measured.2⟩
  unfold draw RationalUnitBudgetEdgeWire.draw
  dsimp only
  rw [measured.1]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some found =>
    obtain ⟨n,A,w⟩ := found
    simp only [Option.bind_some]
    split <;> rfl

theorem denied_paid {source : Bits} (rejected : MeasuredRescaleWire.parse source=none)
    (trials : ℕ) (tape : Bits) :
    (draw source trials tape).1=none ∧ (draw source trials tape).2 ≤ ChargedSourceAssembly.parseBudget source.length+6 := by
  have fee := ChargedSourceAssembly.edge_paid source
  unfold MeasuredRescaleWire.parse at rejected
  rw [← ChargedSourceAssembly.edge_value] at rejected
  unfold draw prepare
  dsimp only
  cases raw : (ChargedSourceAssembly.edge source).1 with
  | none =>
    refine ⟨rfl,?_⟩
    change (ChargedSourceAssembly.edge source).2+4 ≤ _
    omega
  | some frame =>
    obtain ⟨n,D⟩ := frame
    have absent : D.demands.isEmpty ≠ true := by
      intro openFrame
      have accepted : ((ChargedSourceAssembly.edge source).1.filter fun p => p.2.demands.isEmpty)=some ⟨n,D⟩ :=
        Option.filter_eq_some_iff.mpr ⟨raw,openFrame⟩
      rw [rejected] at accepted
      cases accepted
    have refused : D.demands.isEmpty=false := Bool.eq_false_of_not_eq_true absent
    simp [refused]
    omega

end DirectedFlowCutGap.MeasuredUnitBudgetWire
