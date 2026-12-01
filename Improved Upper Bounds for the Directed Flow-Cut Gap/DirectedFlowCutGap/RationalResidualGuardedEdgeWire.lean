import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire
import DirectedFlowCutGap.RationalResidualGuardedEdgeFamily

/-! Run the residual-budget choices on the original graph-only wire. -/
namespace DirectedFlowCutGap.RationalResidualGuardedEdgeWire

open scoped NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalResidualGuardedEdgeFamily (cuts)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open ExactFlowCutGap (efg)

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,RationalResidualGuardedEdgeFamily.draw A w trials tape⟩

def drawSingle (source tape : Bits) : Option (Σ n, Option (Finset (Edge n) × Bits)) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,RationalResidualGuardedEdgeFamily.drawSingle A w tape⟩

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.parse source = none)
    (trials : ℕ) (tape : Bits) :
    draw source trials tape = none ∧ drawSingle source tape = none := by
  simp only [draw,drawSingle,MeasuredRescaleWire.unpack,invalid,Option.map_none,and_self]

theorem draw_encode {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : Bits) :
    draw (MeasuredRescaleWire.encode A w) trials tape =
      some ⟨n,RationalResidualGuardedEdgeFamily.draw A w trials tape⟩ ∧
    drawSingle (MeasuredRescaleWire.encode A w) tape =
      some ⟨n,RationalResidualGuardedEdgeFamily.drawSingle A w tape⟩ := by
  simp only [draw,drawSingle,MeasuredRescaleWire.unpack_encode,Option.map_some,and_self]

theorem drawSingle_spec {source tape suffix : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    {X : Finset (Edge n)} (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (found : drawSingle source tape = some ⟨n,some (X,suffix)⟩) :
    suffix=tape ∧ Good A w X ∧ ∀ e, (if e ∈ X then (1 : ℝ) else 0) ≤
      2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  apply RationalResidualGuardedEdgeFamily.drawSingle_spec A w
  simpa [drawSingle,decoded] using found

theorem draw_used {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : ℕ) (tape : Bits)
    (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ cut paid used, draw source trials tape = some ⟨n,some ((cut,paid),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width (cuts A w).length := by
  obtain ⟨cut,paid,used,result,length⟩ := RationalResidualGuardedEdgeFamily.draw_used A w trials tape enough
  exact ⟨cut,paid,used,by simp only [draw,decoded,Option.map_some,result],length⟩

theorem draw_valid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {trials paid used : ℕ} {tape suffix : Bits} {cut : Finset (Edge n)}
    (found : draw source trials tape = some ⟨n,some ((some cut,paid),(suffix,used))⟩) : Good A w cut := by
  apply RationalResidualGuardedEdgeFamily.draw_valid A w
  simpa [draw,decoded] using found

theorem draw_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : ℕ) :
    let L := cuts A w
    let q := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  simpa [draw,decoded,cutOutput] using RationalResidualGuardedEdgeFamily.draw_law A w trials

end DirectedFlowCutGap.RationalResidualGuardedEdgeWire
