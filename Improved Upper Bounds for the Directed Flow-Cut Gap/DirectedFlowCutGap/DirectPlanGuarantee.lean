import DirectedFlowCutGap.DirectPlanSampler

/-! A complete frame on the first successful prefix and a common
simultaneous price bound for both reference samplers. -/
namespace DirectedFlowCutGap.DirectPlanGuarantee
open BinaryArithmetic (Bits value)
open DirectPlanSampler (Answer observe vertex edge)
open CompactFairWord (coin)
open CompactPrefixSuccess (GoodV GoodE)
open FiniteAmplification (probability)

def First (probe : Bits → Option Bits) (r : Answer) : Prop :=
  r.2 = probe r.1 ∧ r.2 ≠ none ∧ ∀ m < r.1.length, probe (r.1.take m) = none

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

  obtain ⟨v,e⟩ := DirectPlanSampler.paired coin s k
  constructor
  · intro n D parsed r mem
    rw [v] at mem
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
    obtain ⟨first,legal⟩ := (CompactCheckedGuarantee.valid s k).1 D parsed a ha
    refine ⟨?_,legal⟩
    simp only [First,observe,DirectPlanEntry.vertex_eq]
    exact first
  · intro n D parsed r mem
    rw [e] at mem
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
    obtain ⟨first,legal⟩ := (CompactCheckedGuarantee.valid s k).2 D parsed a ha
    refine ⟨?_,legal⟩
    simp only [First,observe,DirectPlanEntry.edge_eq]
    exact first

private theorem event (p : PMF CompactFreshBits.Report) (bad : Option Bits → Prop) :
    probability (p.map observe) (fun r => bad r.2) = probability p (fun r => bad r.frame) := by
  unfold probability
  rw [PMF.toOuterMeasure_map_apply]
  rfl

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

  obtain ⟨C,h,v,e⟩ := CompactCheckedGuarantee.paired ε positive
  refine ⟨C,h,?_,?_⟩
  · intro n k D s parsed feasible
    rw [(DirectPlanSampler.paired coin s k).1]
    exact le_trans (event _ (fun f => ¬ GoodV ε C D f)).le (v k D s parsed feasible)
  · intro n k D s parsed feasible
    rw [(DirectPlanSampler.paired coin s k).2]
    exact le_trans (event _ (fun f => ¬ GoodE ε C D f)).le (e k D s parsed feasible)

end DirectedFlowCutGap.DirectPlanGuarantee
