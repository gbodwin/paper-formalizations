import DirectedFlowCutGap.RationalCertifiedResidualUniform
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

/-! Sample the certified residual inventory directly from a literal source.
A zero-coordinate graph has a deterministic leaf. -/
namespace DirectedFlowCutGap.RationalResidualInventoryWire

open scoped ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalShortUniformSearch (eligible)
open RationalCertifiedResidualUniform (residualBound certifiedPaid inventorySearch inventorySearch_spec inventorySearch_empty_residual)

private theorem found {n : Nat} (A : Adjacency n) (w : Weights n) : (inventorySearch A w).isSome := by
  obtain ⟨L,result,_⟩ := inventorySearch_spec A w
  exact Option.isSome_of_eq_some result

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  (inventorySearch A w).get (found A w)

theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ (residualBound A w).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨L,selected,certificate⟩ := inventorySearch_spec A w
  have read : cuts A w = L := Option.get_of_eq_some _ selected
  simpa only [read] using certificate

private theorem cuts_zero {n : Nat} (A : Adjacency n) (w : Weights n) (empty : residualBound A w = ∅) :
    cuts A w = [certifiedPaid A w] := Option.get_of_eq_some _ (inventorySearch_empty_residual A w empty)

private def program {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) :
    FiniteDrawTrees.Tree (Option (Finset (Edge n)) × Nat) :=
  if residualBound A w = ∅ then .pure (some (certifiedPaid A w),0)
  else BinaryFamilySampler.choose (cuts A w) trials

def tapeBudget {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) : Nat :=
  if residualBound A w = ∅ then 0 else trials*FairBitWords.width (cuts A w).length

private theorem within {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) :
    FiniteDrawTrees.Within (tapeBudget A w trials) (program A w trials) := by
  by_cases empty : residualBound A w = ∅
  · simpa only [tapeBudget,program,ite_eq_left empty] using
      FiniteDrawTrees.Within.pure 0 (some (certifiedPaid A w),0)
  · simpa only [tapeBudget,program,ite_eq_right empty] using BinaryFamilySampler.choose_within (cuts A w) trials

private theorem binary {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) :
    LazyFairBitTrees.Binary (program A w trials) := by
  by_cases empty : residualBound A w = ∅
  · simpa only [program,ite_eq_left empty] using LazyFairBitTrees.Binary.pure (some (certifiedPaid A w),0)
  · simpa only [program,ite_eq_right empty] using BinaryFamilySampler.choose_binary (cuts A w) trials

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,EncodedSolverBits.run (program A w trials) tape⟩

theorem draw_invalid {source : Bits} (malformed : MeasuredRescaleWire.unpack source = none)
    (trials : Nat) (tape : Bits) : draw source trials tape = none := by
  simp only [draw,malformed,Option.map_none]

theorem draw_zero {source tape : Bits} {trials n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (empty : residualBound A w = ∅) :
    draw source trials tape = some ⟨n,some ((some (certifiedPaid A w),0),(tape,0))⟩ := by
  simp only [draw,decoded,Option.map_some,program,ite_eq_left empty]
  rfl

theorem draw_used {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (trials : Nat) (tape : Bits) (enough : tapeBudget A w trials ≤ tape.length) :
    ∃ result fee used, draw source trials tape = some ⟨n,some ((result,fee),(tape.drop used,used))⟩ ∧
      used ≤ tapeBudget A w trials := by
  obtain ⟨⟨result,fee⟩,used,observed,bounded⟩ :=
    EncodedSolverBits.complete (within A w trials) (binary A w trials) tape enough
  exact ⟨result,fee,used,by simp only [draw,decoded,Option.map_some,observed],bounded⟩

theorem draw_valid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    {trials fee used : Nat} {tape rest : Bits} {result : Option (Finset (Edge n))}
    (observed : draw source trials tape = some ⟨n,some ((result,fee),(rest,used))⟩) :
    ∀ X ∈ result, Good A w X ∧ X ⊆ eligible A w := by
  have safe := (cuts_spec A w).2.2.1
  by_cases empty : residualBound A w = ∅
  · have cut : result = some (certifiedPaid A w) := by
      simpa [cutOutput,draw_zero decoded empty] using congrArg (cutOutput n) observed.symm
    intro X member
    have present : X ∈ cuts A w := by
      rw [cuts_zero A w empty]
      exact List.mem_singleton.mpr (by simpa [cut] using member.symm)
    exact safe X present
  · have played : EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape =
        some ((result,fee),(rest,used)) := by simpa [draw,decoded,program,empty] using observed
    have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (cuts A w) trials) played
    obtain ⟨inside,_⟩ := BinaryFamilySampler.choose_supported (cuts A w) trials reached
    exact fun X selected => safe X (inside X selected)

noncomputable def rejection {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) : ℝ≥0∞ :=
  if residualBound A w = ∅ then 0 else BoundedBitRejection.law (cuts A w).length trials none

theorem draw_law {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (trials : Nat) :
    let p := (EncodedSolverBits.fairTape (tapeBudget A w trials)).map (fun tape => cutOutput n (draw source trials tape))
    p none = rejection A w trials ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  classical
  let L := cuts A w
  let p := (EncodedSolverBits.fairTape (tapeBudget A w trials)).map (fun tape => cutOutput n (draw source trials tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have spec := cuts_spec A w
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) => (o.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape (within A w trials) (binary A w trials))
  have visible (tape : Bits) : cutOutput n (draw source trials tape) =
      ((EncodedSolverBits.run (program A w trials) tape).map (fun result => result.1.1)).join := by
    simp [draw,decoded,cutOutput]
  have same : p = (FiniteDrawTrees.ideal (program A w trials)).map Prod.fst := by
    simpa only [p,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,visible] using law
  rw [same]
  by_cases empty : residualBound A w = ∅
  · have pure : (FiniteDrawTrees.ideal (program A w trials)).map Prod.fst = PMF.pure (some (certifiedPaid A w)) := by
      simp [program,empty,FiniteDrawTrees.ideal,FiniteDrawTrees.law,PMF.pure_map]
    rw [pure]
    refine ⟨by simp [rejection,empty,PMF.pure_apply],fun e => ?_⟩
    have atom : FiniteAmplification.probability (PMF.pure (some (certifiedPaid A w))) (fun o => ∃ X ∈ o, e ∈ X) =
        if e ∈ certifiedPaid A w then 1 else 0 := by
      rw [FiniteAmplification.probability_eq_sum,Finset.sum_eq_single (some (certifiedPaid A w))]
      · simp
      · intro other _ different
        simp [PMF.pure_apply,different]
      · simp
    rw [atom]
    have marginal := spec.2.2.2 e
    rw [cuts_zero A w empty] at marginal
    by_cases member : e ∈ certifiedPaid A w <;> simpa [member] using marginal
  · rw [program,ite_eq_right empty]
    refine ⟨by simpa only [rejection,ite_eq_right empty] using BinaryFamilySampler.choose_failure L spec.1 trials,
      fun e => ?_⟩
    rw [BinaryFamilySampler.choose_marginal L spec.1 trials (fun X => e ∈ X)]
    have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
    exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (spec.2.2.2 e)

end DirectedFlowCutGap.RationalResidualInventoryWire
