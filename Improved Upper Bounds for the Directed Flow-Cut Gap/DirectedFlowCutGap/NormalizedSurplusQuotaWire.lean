import DirectedFlowCutGap.NormalizedSurplusQuota
import DirectedFlowCutGap.RationalUnitBudgetEdgeWire

/-! The guarded original graph frame for the normalized surplus family. The
guard uses the original total and mandatory arc count. The draw uses the
same literal bounded-rejection sampler. -/
namespace DirectedFlowCutGap.NormalizedSurplusQuotaWire

open scoped NNRat NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open NormalizedSurplusQuota (Band cuts cuts_spec)
open RationalNearUnitEdgeFamily (mandatory)
open ExactFlowCutGap (efg)

private def drawTyped {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : Bits) : Draw n :=
  EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    if Band n (originalTotal A w) (mandatory A w).card then some ⟨n,drawTyped A w trials tape⟩ else none

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.parse source=none)
    (trials : ℕ) (tape : Bits) : draw source trials tape=none := by
  simp [draw,MeasuredRescaleWire.unpack,invalid]

theorem draw_wrong_budget {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source=some ⟨n,(A,w)⟩)
    (outside : ¬ Band n (originalTotal A w) (mandatory A w).card) (trials : ℕ) (tape : Bits) : draw source trials tape=none := by
  simp [draw,decoded,outside]

theorem draw_used {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source=some ⟨n,(A,w)⟩)
    (band : Band n (originalTotal A w) (mandatory A w).card) (trials : ℕ) (tape : Bits)
    (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ cut paid used, draw source trials tape=some ⟨n,some ((cut,paid),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width (cuts A w).length := by
  obtain ⟨cut,paid,used,result,length⟩ := BinaryFamilySampler.choose_used (cuts A w) trials tape enough
  exact ⟨cut,paid,used,by simp [draw,decoded,band,drawTyped,result],length⟩

theorem draw_valid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source=some ⟨n,(A,w)⟩)
    (band : Band n (originalTotal A w) (mandatory A w).card) {trials paid used : ℕ}
    {tape suffix : Bits} {cut : Finset (Edge n)}
    (found : draw source trials tape=some ⟨n,some ((some cut,paid),(suffix,used))⟩) : Good A w cut := by
  have result : drawTyped A w trials tape=some ((some cut,paid),(suffix,used)) := by
    simpa [draw,decoded,band] using found
  let L := cuts A w
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials) result
  exact (cuts_spec A w band).2.2.1 cut ((BinaryFamilySampler.choose_supported L trials seen).1 cut (by simp))

theorem draw_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source=some ⟨n,(A,w)⟩)
    (band : Band n (originalTotal A w) (mandatory A w).card) (trials : ℕ) :
    let L := cuts A w
    let q := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
    p none=BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        4 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let L := cuts A w
  let q := trials*FairBitWords.width L.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
      (BinaryFamilySampler.choose_binary L trials))
  have same : p=(FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    simpa [p,q,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,
      draw,decoded,band,cutOutput,drawTyped,L] using law
  rw [same]
  have spec := cuts_spec A w band
  refine ⟨BinaryFamilySampler.choose_failure L spec.1 trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L spec.1 trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (spec.2.2.2 e)

end DirectedFlowCutGap.NormalizedSurplusQuotaWire
