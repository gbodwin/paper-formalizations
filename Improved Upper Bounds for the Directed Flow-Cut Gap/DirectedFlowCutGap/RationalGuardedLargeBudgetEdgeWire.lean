import DirectedFlowCutGap.MeasuredRescaleWire
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeFamily

/-! An original graph frame and literal tape entry for the guarded sampler.
The frame has an empty explicit demand list. The sampler derives its demands
from the original threshold-one distances. -/
namespace DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

open scoped NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeFamily (family)

abbrev Draw (n : ℕ) := Option ((Option (Finset (Edge n)) × ℕ) × EncodedSolverBits.Tape)

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,RationalGuardedLargeBudgetEdgeFamily.draw A w trials tape⟩

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.parse source = none)
    (trials : ℕ) (tape : Bits) : draw source trials tape = none := by
  simp only [draw,MeasuredRescaleWire.unpack,invalid,Option.map_none]

theorem draw_encode {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : Bits) :
    draw (MeasuredRescaleWire.encode A w) trials tape =
      some ⟨n,RationalGuardedLargeBudgetEdgeFamily.draw A w trials tape⟩ := by
  simp only [draw,MeasuredRescaleWire.unpack_encode,Option.map_some]

theorem draw_used {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : ℕ) (tape : Bits)
    (enough : trials*FairBitWords.width (family A w).cuts.length ≤ tape.length) :
    ∃ cut paid used, draw source trials tape = some ⟨n,some ((cut,paid),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width (family A w).cuts.length := by
  obtain ⟨cut,paid,used,result,length⟩ := RationalGuardedLargeBudgetEdgeFamily.draw_used A w trials tape enough
  exact ⟨cut,paid,used,by simp only [draw,decoded,Option.map_some,result],length⟩

theorem draw_valid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {trials paid used : ℕ} {tape suffix : Bits} {cut : Finset (Edge n)}
    (found : draw source trials tape = some ⟨n,some ((some cut,paid),(suffix,used))⟩) : Good A w cut := by
  apply RationalGuardedLargeBudgetEdgeFamily.draw_valid A w
  simpa [draw,decoded] using found

def cutOutput (n : ℕ) (result : Option (Σ k, Draw k)) : Option (Finset (Edge n)) :=
  result.bind fun ⟨k,sample⟩ =>
    if same : k=n then same ▸ (sample.map (fun r => r.1.1)).join else none

private theorem cutOutput_same {n : ℕ} (sample : Draw n) :
    cutOutput n (some ⟨n,sample⟩) = (sample.map (fun r => r.1.1)).join := by
  simp [cutOutput]

theorem draw_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (hn : 0<n) (trials : ℕ) :
    let cuts := (family A w).cuts
    let q := trials*FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  simpa only [draw,decoded,Option.map_some,cutOutput_same] using
    RationalGuardedLargeBudgetEdgeFamily.draw_law hn A w trials

end DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire
