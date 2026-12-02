import DirectedFlowCutGap.SurplusExcess
import DirectedFlowCutGap.NormalizedSurplusQuotaWire

/-! Admit the original checked band and an additional surplus guard based
on a bound for the mass above a common weight ceiling. -/
namespace DirectedFlowCutGap.SurplusExcessWire

open scoped NNRat NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open NormalizedSurplusQuota (Band cuts)
open RationalNearUnitEdgeFamily (mandatory)
open ExactFlowCutGap (efg)

def ceiling (n : Nat) : ℚ≥0 := 1 / (2 * (n : ℚ≥0) + 2)

def Accepted {n : Nat} (A : Adjacency n) (w : Weights n) : Prop :=
  Band n (originalTotal A w) (mandatory A w).card ∨ SurplusExcess.admitted A w (ceiling n)

instance {n : Nat} (A : Adjacency n) (w : Weights n) : Decidable (Accepted A w) := by
  unfold Accepted
  infer_instance

theorem family_spec {n : Nat} (A : Adjacency n) (w : Weights n) (accepted : Accepted A w) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 2 * n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        4 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) :=
  accepted.elim (NormalizedSurplusQuota.cuts_spec A w) (SurplusExcess.cuts_spec A w (ceiling n))

private def drawTyped {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : Bits) : Draw n :=
  EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    if Accepted A w then some ⟨n,drawTyped A w trials tape⟩ else none

theorem draw_on_old_band {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A,w)⟩)
    (old : Band n (originalTotal A w) (mandatory A w).card) (trials : Nat) (tape : Bits) :
    draw source trials tape = NormalizedSurplusQuotaWire.draw source trials tape := by
  have accepted : Accepted A w := Or.inl old
  simp only [draw, NormalizedSurplusQuotaWire.draw, decoded, Option.bind_some, ite_eq_left accepted,
    ite_eq_left old]
  rfl

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.parse source=none)
    (trials : ℕ) (tape : Bits) : draw source trials tape=none := by
  simp [draw,MeasuredRescaleWire.unpack,invalid]

theorem draw_wrong_budget {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source=some ⟨n,(A,w)⟩)
    (outside : ¬ Accepted A w) (trials : ℕ) (tape : Bits) : draw source trials tape=none := by
  simp [draw,decoded,outside]

theorem draw_used {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source=some ⟨n,(A,w)⟩)
    (band : Accepted A w) (trials : ℕ) (tape : Bits)
    (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ cut paid used, draw source trials tape=some ⟨n,some ((cut,paid),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width (cuts A w).length := by
  obtain ⟨cut,paid,used,result,length⟩ := BinaryFamilySampler.choose_used (cuts A w) trials tape enough
  exact ⟨cut,paid,used,by simp [draw,decoded,band,drawTyped,result],length⟩

theorem draw_valid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source=some ⟨n,(A,w)⟩)
    (band : Accepted A w) {trials paid used : ℕ}
    {tape suffix : Bits} {cut : Finset (Edge n)}
    (found : draw source trials tape=some ⟨n,some ((some cut,paid),(suffix,used))⟩) : Good A w cut := by
  have result : drawTyped A w trials tape=some ((some cut,paid),(suffix,used)) := by
    simpa [draw,decoded,band] using found
  let L := cuts A w
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials) result
  exact (family_spec A w band).2.2.1 cut ((BinaryFamilySampler.choose_supported L trials seen).1 cut (by simp))

theorem draw_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source=some ⟨n,(A,w)⟩)
    (band : Accepted A w) (trials : ℕ) :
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
  have spec := family_spec A w band
  refine ⟨BinaryFamilySampler.choose_failure L spec.1 trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L spec.1 trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (spec.2.2.2 e)

end DirectedFlowCutGap.SurplusExcessWire
