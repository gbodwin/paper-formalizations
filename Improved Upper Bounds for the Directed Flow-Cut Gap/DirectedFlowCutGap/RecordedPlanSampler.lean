import DirectedFlowCutGap.RecordedPlanFrames
import DirectedFlowCutGap.DirectPlanGuarantee

/-! An alternative sampler: put a reversible dispatch record in front of
the confidence word. Read back the plan and that exact confidence word,
then pass the plan to the ordinary reference retry loop. -/
namespace DirectedFlowCutGap.RecordedPlanSampler
open BinaryArithmetic (Bits value)
open DirectPlanSampler (launch Answer)
open SourcePlanTrace (pack restored line)
open PlanStateWire (recover)
variable {M : Type → Type} [Monad M]

def vertex (bit : M Bool) (s k : Bits) : M Answer :=
  match (ChargedSourceAssembly.vertex s).1 with
  | none => pure ([],none)
  | some ⟨n,D⟩ =>
    match recover n (pack D k) with
    | none => pure ([],none)
    | some (p,j) => launch bit (DirectPlanVertex.frame (value j) D) p s j

def edge (bit : M Bool) (s k : Bits) : M Answer :=
  match (ChargedSourceAssembly.edge s).1 with
  | none => pure ([],none)
  | some ⟨n,D⟩ =>
    match recover (EncodedEdgeLineInput.lineSize n) (pack (line D) k) with
    | none => pure ([],none)
    | some (p,j) =>
      launch bit (DirectPlanEdge.frame (value j) (EncodedEdgeInput.decodeInput D)) p s j

theorem vertex_eq (bit : M Bool) (s k : Bits) :
    vertex bit s k = DirectPlanSampler.vertex bit s k := by
  unfold vertex DirectPlanSampler.vertex
  cases (ChargedSourceAssembly.vertex s).1 with
  | none => rfl
  | some a =>
    obtain ⟨n,D⟩ := a
    simp only [restored]

theorem edge_eq (bit : M Bool) (s k : Bits) :
    edge bit s k = DirectPlanSampler.edge bit s k := by
  unfold edge DirectPlanSampler.edge
  cases (ChargedSourceAssembly.edge s).1 with
  | none => rfl
  | some a =>
    obtain ⟨n,D⟩ := a
    have out : recover (EncodedEdgeLineInput.lineSize n) (pack (line D) k) =
        some (DirectPlanEdge.prepare (EncodedEdgeInput.decodeInput D),k) := restored (line D) k
    simp only [out]

open CompactFairWord (coin)
open CompactPrefixSuccess (GoodV GoodE)
open FiniteAmplification (probability)
open DirectPlanGuarantee (First)

theorem valid (s k : Bits) :
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (vertex coin s k).support,
        First (DirectPlanEntry.vertex s k) r ∧ ∃ f a, r.2 = some f ∧
        MeasuredPairedOutputCodec.readVertex f = some ⟨n,a,[]⟩ ∧
        EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) a) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (edge coin s k).support,
        First (DirectPlanEntry.edge s k) r ∧ ∃ f a, r.2 = some f ∧
        MeasuredPairedOutputCodec.readEdge f = some ⟨n,a,[]⟩ ∧
        EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) a) := by
  simpa only [vertex_eq,edge_eq] using DirectPlanGuarantee.valid s k

theorem paired (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ {n : ℕ} (k : Bits) (D : BinaryFractionalGuesses.Input n) (src : Bits),
      EncodedVertexInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) →
      probability (vertex coin src k) (fun r => ¬ GoodV ε C D r.2) ≤
        ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) ∧
    (∀ {n : ℕ} (k : Bits) (D : EncodedEdgeInput.Input n) (src : Bits),
      EncodedEdgeInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) →
      probability (edge coin src k)
        (fun r => ¬ GoodE ε C D r.2) ≤ ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) := by
  simpa only [vertex_eq,edge_eq] using DirectPlanGuarantee.paired ε positive

end DirectedFlowCutGap.RecordedPlanSampler
