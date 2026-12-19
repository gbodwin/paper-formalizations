import DirectedFlowCutGap.CompactCheckedPrefix

/-! For parsed sources the extra check preserves every observed frame,
the first prefix, and the simultaneous cut guarantee. -/
namespace DirectedFlowCutGap.CompactCheckedGuarantee
open BinaryArithmetic (Bits value)
open CompactPrefixSuccess (GoodV GoodE)
open CompactPrefixCost (First)
open CompactFreshBits (Report)
open CompactFairWord (coin)
open CompactCheckedPrefix (vertex edge addFee accept)
open FiniteAmplification (probability)

theorem valid (s k : Bits) :
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (vertex coin s k).support,
        First (CompactBinarySolver.vertex s k) r ∧ ∃ f a, r.frame = some f ∧
        MeasuredPairedOutputCodec.readVertex f = some ⟨n,a,[]⟩ ∧
        EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) a) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (edge coin s k).support,
        First (CompactBinarySolver.edge s k) r ∧ ∃ f a, r.frame = some f ∧
        MeasuredPairedOutputCodec.readEdge f = some ⟨n,a,[]⟩ ∧
        EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) a) := by
  obtain ⟨_,h⟩ := CompactPrefixBudget.paired
  constructor
  · intro n D parsed r mem
    rw [(accept s k).1 D parsed,PMF.mem_support_map_iff] at mem
    obtain ⟨a,ha,rfl⟩ := mem
    exact ⟨((h s k).1 D parsed a ha).1,(CompactPrefixValid.paired s k).1 D parsed a ha⟩
  · intro n D parsed r mem
    rw [(accept s k).2 D parsed,PMF.mem_support_map_iff] at mem
    obtain ⟨a,ha,rfl⟩ := mem
    exact ⟨((h s k).2 D parsed a ha).1,(CompactPrefixValid.paired s k).2 D parsed a ha⟩

private theorem event (p : PMF Report) (fee : ℕ) (bad : Option Bits → Prop) :
    probability (p.map (addFee fee)) (fun r => bad r.frame) =
      probability p (fun r => bad r.frame) := by
  unfold probability
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem paired (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ {n : ℕ} (k : Bits) (D : BinaryFractionalGuesses.Input n) (src : Bits),
      EncodedVertexInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) →
      probability (vertex coin src k) (fun r => ¬ GoodV ε C D r.frame) ≤
        ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) ∧
    (∀ {n : ℕ} (k : Bits) (D : EncodedEdgeInput.Input n) (src : Bits),
      EncodedEdgeInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) →
      probability (edge coin src k)
        (fun r => ¬ GoodE ε C D r.frame) ≤ ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) := by
  obtain ⟨C,h,v,e⟩ := CompactPrefixSuccess.paired ε positive
  refine ⟨C,h,?_,?_⟩
  · intro n k D s parsed feasible
    rw [(accept s k).1 D parsed,event _ _ (fun f => ¬ GoodV ε C D f)]
    exact v k D s parsed feasible
  · intro n k D s parsed feasible
    rw [(accept s k).2 D parsed,event _ _ (fun f => ¬ GoodE ε C D f)]
    exact e k D s parsed feasible

end DirectedFlowCutGap.CompactCheckedGuarantee
