import DirectedFlowCutGap.RationalZeroConnectorFactor
import DirectedFlowCutGap.MeasuredRescaleWire

/-! A checked zero-connector draw from literal original graph bits. -/
namespace DirectedFlowCutGap.RationalZeroConnectorWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalZeroConnectorFactor (Family law)
open RationalInstanceEdgeFactor (least least_le_original_factor)
open ExactFlowCutGap (efg)

abbrev Output (n : ℕ) := Finset (Edge n) × Bits

/-- Decode the usual threshold frame. Reserve the prepared family for
later drawing without rechecking graph declarations or the two closures. -/
def prepare (source : Bits) : Option (Σ n, Family n) := do
  let ⟨n,(A,w)⟩ ← MeasuredRescaleWire.unpack source
  (RationalZeroConnectorFactor.prepare A w).map fun family => ⟨n,family⟩

def drawPrepared (result : Σ n, Family n) (tape : Bits) : Option (Σ n, Output n) :=
  (RationalZeroConnectorFactor.draw result.2 tape).map fun picked => ⟨result.1,picked⟩

def draw (source tape : Bits) : Option (Σ n, Output n) :=
  (prepare source).bind fun result => drawPrepared result tape

theorem prepare_value {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) :
    prepare source = (RationalZeroConnectorFactor.prepare A w).map (fun family => ⟨n,family⟩) := by
  simp [prepare,decoded]

theorem draw_invalid {source tape : Bits} (malformed : MeasuredRescaleWire.unpack source = none) :
    draw source tape = none := by
  simp [draw,prepare,malformed]

theorem draw_refused {source tape : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (refused : RationalZeroConnectorFactor.prepare A w = none) : draw source tape = none := by
  simp [draw,prepare_value decoded,refused]

theorem draw_empty (source : Bits) : draw source [] = none := by
  cases h : prepare source <;> simp [draw,drawPrepared,RationalZeroConnectorFactor.draw,h]

theorem draw_valid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {result : Family n} (ready : RationalZeroConnectorFactor.prepare A w = some result)
    (bit : Bool) (rest : Bits) :
    ∃ X ⊆ graphEdges (graph A), IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) ∧
      draw source (bit :: rest) = some ⟨n,(X,rest)⟩ := by
  obtain ⟨X,actual,valid,value⟩ := RationalZeroConnectorFactor.draw_valid A w ready bit rest
  exact ⟨X,actual,valid,by simp [draw,prepare_value decoded,ready,drawPrepared,value]⟩

def cutOutput (n : ℕ) : Option (Σ m, Output m) → Option (Finset (Edge n))
  | none => none
  | some ⟨m,output⟩ => if dims : m = n then some (dims ▸ output.1) else none

/-- On an accepted source, one fair bit gives exactly the prepared family
law and the cut is always present. -/
theorem draw_fair {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {result : Family n} (ready : RationalZeroConnectorFactor.prepare A w = some result) :
    (EncodedSolverBits.fairTape 1).map (fun tape => cutOutput n (draw source tape)) =
      (law result).map some := by
  rw [← RationalZeroConnectorFactor.draw_fair result]
  congr 1
  funext tape
  have input : draw source tape = drawPrepared ⟨n,result⟩ tape := by
    simp [draw,prepare_value decoded,ready]
  rw [input]
  cases h : RationalZeroConnectorFactor.draw result tape <;> simp [drawPrepared,h,cutOutput]

/-- The literal law inherits the original universal factor bound. -/
theorem draw_marginal {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {result : Family n} (ready : RationalZeroConnectorFactor.prepare A w = some result) (e : Edge n) :
    (((EncodedSolverBits.fairTape 1).map (fun tape => cutOutput n (draw source tape))).toOuterMeasure
        {picked | ∃ X ∈ picked, e ∈ X}).toReal ≤
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (originalWeight A w e : ℝ) := by
  rw [draw_fair decoded ready,PMF.toOuterMeasure_map_apply]
  have event : (some : Finset (Edge n) → Option (Finset (Edge n))) ⁻¹'
      {picked | ∃ X ∈ picked, e ∈ X} = {X | e ∈ X} := by ext X; simp
  rw [event,RationalZeroConnectorFactor.prepare_marginal A w ready e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast least_le_original_factor A w)
    (by exact_mod_cast (zero_le : 0 ≤ originalWeight A w e))

end DirectedFlowCutGap.RationalZeroConnectorWire
