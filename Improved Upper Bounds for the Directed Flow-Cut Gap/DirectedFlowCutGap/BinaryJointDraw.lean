import DirectedFlowCutGap.BinaryListSolver

/-! Use the same binary access with the joint short-list constructor. -/
namespace DirectedFlowCutGap.BinaryJointDraw
open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open ExactFlowCutGap (efg clippedWeight)
open ShortFamilyOriginalFactor (factor)
open JointShortCertificate (Certified)
open JointShortDraw (family bitsNeeded)
open SelectedResidualDraw (Cut)
open BinaryResidualDraw (drawCuts)
open FiniteAmplification (probability)

variable {n : ℕ}
def blank (n : ℕ) : Adjacency n := Vector.replicate n (Vector.replicate n false)

private theorem mask (X : Cut n) :
    (SelectedResidualMask.build (blank n) X).1 =
    (MeasuredDirectDemandMask.table (fun s t : Fin n => (decide ((s,t) ∈ X),2))).1 := by
  rw [SelectedResidualMask.build_eq]
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  rw [MeasuredDirectDemandMask.table_cell _ ⟨s,hs⟩ ⟨t,ht⟩]
  simp [DirectDemandWire.mask,MeasuredCommonArcs.mem_maskSupport,blank]

theorem cuts_eq (xs : List (Cut n)) (tape : Bits) :
    (drawCuts (blank n) xs tape).1 = (AddressedRationalCycleWire.drawCuts xs tape).1 := by
  rw [(BinaryResidualDraw.cuts_refine _ _ _).1]
  simp only [SelectedResidualDraw.drawCuts,AddressedRationalCycleWire.drawCuts]
  split
  · rename_i pos
    cases (MeasuredDefaultFamilySampler.draw xs pos tape).1 with
    | none => rfl
    | some answer =>
      simp only [SelectedResidualDraw.emit,mask]
      rfl
  · rfl

def draw (source tape : Bits) : Option Bits :=
  match unpack source with
  | none => none
  | some ⟨m,A,w⟩ => (drawCuts (blank m) (family A w) tape).1

theorem draw_eq (source tape : Bits) : draw source tape = JointShortDraw.draw source tape := by
  simp only [draw,JointShortDraw.draw,cuts_eq]
  cases unpack source with
  | none => rfl
  | some data => obtain ⟨m,A,w⟩ := data; rfl

variable {source : Bits} {A : Adjacency n} {w : Weights n}

theorem draw_enough (parsed : unpack source = some ⟨n,A,w⟩) (tape : Bits)
    (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (used : ℕ), draw source tape = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop used⟩ ∧
      used ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  rw [draw_eq]
  exact JointShortDraw.draw_enough parsed tape enough

noncomputable def deletion (source : Bits) (e : Edge n) : ℝ :=
  probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
    (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape)))
    (fun out => out.elim False (fun X => e ∈ X))

theorem fair (parsed : unpack source = some ⟨n,A,w⟩) (e : Edge n) :
    deletion source e ≤ 16*(efg n (totalEdgeWeight (graph A) (clippedWeight (weights w))) : ℝ)*
      (originalWeight A w e : ℝ) ∧
    (Certified A w → deletion source e ≤ 16*(factor A w : ℝ)*(originalWeight A w e : ℝ)) := by
  simp only [deletion,draw_eq]
  exact JointShortDraw.fair parsed e

end DirectedFlowCutGap.BinaryJointDraw
