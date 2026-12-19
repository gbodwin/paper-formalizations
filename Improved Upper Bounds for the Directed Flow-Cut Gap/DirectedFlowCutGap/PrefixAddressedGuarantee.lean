import DirectedFlowCutGap.PrefixAddressedOutcome

/-! The addressed source check and two-word retry interface preserve
validity, minimal consumption and simultaneous approximation. -/
namespace DirectedFlowCutGap.PrefixAddressedGuarantee
open BinaryArithmetic (Bits value)
open CompactPrefixSuccess (GoodV GoodE)
open CompactPrefixCost (First)
open CompactFairWord (coin)
open PrefixAddressedParser (vertex edge)
open PrefixAddressedOutcome (witness events answer result)
open FiniteAmplification (probability)

theorem valid (s k : Bits) :
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (vertex coin s k).support,
        First (CompactBinarySolver.vertex s k) r.report ∧ ∃ f a, r.report.frame = some f ∧
        MeasuredPairedOutputCodec.readVertex f = some ⟨n,a,[]⟩ ∧
        EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) a) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (edge coin s k).support,
        First (CompactBinarySolver.edge s k) r.report ∧ ∃ f a, r.report.frame = some f ∧
        MeasuredPairedOutputCodec.readEdge f = some ⟨n,a,[]⟩ ∧
        EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) a) := by

  constructor
  · intro n D parsed t mem
    obtain ⟨r,hr,eq⟩ := (witness s k).1 t mem
    have h := (CompactCheckedGuarantee.valid s k).1 D parsed r hr
    simp only [answer,result,Prod.mk.injEq] at eq
    unfold First at h ⊢
    rw [eq.1,eq.2]
    exact h
  · intro n D parsed t mem
    obtain ⟨r,hr,eq⟩ := (witness s k).2 t mem
    have h := (CompactCheckedGuarantee.valid s k).2 D parsed r hr
    simp only [answer,result,Prod.mk.injEq] at eq
    unfold First at h ⊢
    rw [eq.1,eq.2]
    exact h

theorem paired (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ {n : ℕ} (k : Bits) (D : BinaryFractionalGuesses.Input n) (src : Bits),
      EncodedVertexInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) →
      probability (vertex coin src k) (fun r => ¬ GoodV ε C D r.report.frame) ≤
        ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) ∧
    (∀ {n : ℕ} (k : Bits) (D : EncodedEdgeInput.Input n) (src : Bits),
      EncodedEdgeInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) →
      probability (edge coin src k)
        (fun r => ¬ GoodE ε C D r.report.frame) ≤ ((max 1 n : ℕ) : ℝ)^(-(value k : ℝ))) := by

  obtain ⟨C,h,v,e⟩ := CompactCheckedGuarantee.paired ε positive
  refine ⟨C,h,?_,?_⟩
  · intro n k D s parsed feasible
    exact le_trans (events s k (fun _ f => ¬ GoodV ε C D f)).1.le (v k D s parsed feasible)
  · intro n k D s parsed feasible
    exact le_trans (events s k (fun _ f => ¬ GoodE ε C D f)).2.le (e k D s parsed feasible)

end DirectedFlowCutGap.PrefixAddressedGuarantee
