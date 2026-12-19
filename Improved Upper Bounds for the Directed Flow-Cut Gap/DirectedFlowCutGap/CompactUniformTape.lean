import DirectedFlowCutGap.CompactTapeLaw

/-! Use one explicit polynomial in the source length plus κ.
This supplies a tape length for either model, without first parsing the input. Failure includes
any missing or malformed result, an invalid cut, a changed suffix or
exceeding any feasible comparator's cost threshold. -/
namespace DirectedFlowCutGap.CompactUniformTape
open CompactFairCut (GoodV GoodE)
open CompactTapeBudget (allowance)
open BinaryArithmetic (Bits)
open CompactPaidFrame (vertex edge)
open CompactPriceLaw (limit VertexBound EdgeBound vertexTrial edgeTrial)
open MeasuredPairedCutSearch (unpack_tag)
open EncodedSolverBits (fairTape)
open FiniteAmplification (probability)
open scoped NNReal

private theorem length_support {bits : ℕ} {tape : Bits}
    (supported : tape ∈ (fairTape bits).support) : tape.length = bits := by
  induction bits generalizing tape with
  | zero =>
    have empty : tape = [] := by simpa [fairTape] using supported
    simp [empty]
  | succ bits ih =>
    rw [fairTape, PMF.mem_support_bind_iff] at supported
    obtain ⟨_,_,tailSupported⟩ := supported
    obtain ⟨tail,inSupport,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp tailSupported
    simp [ih inSupport]

private theorem lift {A : Type} {bits : ℕ} {observe : Bits → A} {bad : A → Prop}
    {δ : ℝ} {good : Bits → Prop} (estimate : probability ((fairTape bits).map observe) bad ≤ δ)
    (ok : ∀ tape, bits ≤ tape.length → ¬ bad (observe tape) → good tape) :
    probability (fairTape bits) (fun t => ¬ good t) ≤ δ := by
  refine le_trans ?_ estimate
  unfold probability
  rw [PMF.toOuterMeasure_map_apply]
  have finite (s : Set Bits) : (fairTape bits).toOuterMeasure s ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact (fairTape bits).tsum_coe_indicator_ne_top _
  apply ENNReal.toReal_mono (finite _) (PMF.toOuterMeasure_mono _ ?_)
  intro tape h
  exact Classical.byContradiction fun outside => h.1 (ok tape (length_support h.2).ge outside)

theorem vertex_failure {ε C : ℝ} (bound : VertexBound ε C) {n : ℕ} (κ : ℕ)
    (D : BinaryFractionalGuesses.Input n) (src : Bits)
    (parsed : EncodedVertexInput.parse src = some ⟨n,D⟩)
    (feasible : ∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    probability (fairTape (allowance (src.length+κ))) (fun t => ¬ GoodV ε C κ D src t) ≤
      ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  have long := CompactTapeBudget.vertex κ D src parsed
  have estimate := bound n κ D src parsed
  rw [← CompactTapeLaw.vertex κ D src parsed long] at estimate
  apply lift estimate
  intro tape lenTape cheap
  have enough := long.trans lenTape
  obtain ⟨used,mask,ran,len,valid⟩ := AddressedPairedVertex.cut κ D src tape parsed enough feasible
  obtain ⟨frame,eq,read⟩ := Option.bind_eq_some_iff.mp ((CompactPaidFrame.outcomes κ src tape).1.trans ran)
  have selected : vertexTrial n κ src tape = some (.cut mask) := by
    rw [vertexTrial,(CompactPaidFrame.outcomes κ src tape).1,ran,Option.bind_some,unpack_tag,Option.map_some]
  rw [selected] at cheap
  refine ⟨frame,used,mask,eq,read,len,valid,fun w hw => le_of_not_gt fun costly => ?_⟩
  exact cheap ⟨w,hw,costly⟩

theorem edge_failure {ε C : ℝ} (bound : EdgeBound ε C) {n : ℕ} (κ : ℕ)
    (D : EncodedEdgeInput.Input n) (src : Bits)
    (parsed : EncodedEdgeInput.parse src = some ⟨n,D⟩)
    (feasible : ∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    probability (fairTape (allowance (src.length+κ)))
      (fun t => ¬ GoodE ε C κ D src t) ≤ ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  have long := CompactTapeBudget.edge κ D src parsed
  have estimate := bound n κ D src parsed
  dsimp only at estimate
  rw [← CompactTapeLaw.edge κ D src parsed long] at estimate
  apply lift estimate
  intro tape lenTape cheap
  have enough := long.trans lenTape
  obtain ⟨used,mask,ran,len,inside,valid⟩ := AddressedPairedEdge.cut κ D src tape parsed enough feasible
  obtain ⟨frame,eq,read⟩ := Option.bind_eq_some_iff.mp ((CompactPaidFrame.outcomes κ src tape).2.trans ran)
  have selected : edgeTrial n κ src tape = some (.cut mask) := by
    rw [edgeTrial,(CompactPaidFrame.outcomes κ src tape).2,ran,Option.bind_some,unpack_tag,Option.map_some]
  rw [selected] at cheap
  refine ⟨frame,used,mask,eq,read,len,inside,valid,fun w hw => le_of_not_gt fun costly => ?_⟩
  exact cheap ⟨w,hw,costly⟩

/-- For any feasible graph the probability that the corresponding solver
fails to return a correctly priced integral cut with the exact suffix is
bounded on the common length-based uniform tape. Both models use the same C. -/
theorem paired (ε : ℝ) (positive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (src : Bits),
      EncodedVertexInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) →
      probability (fairTape (allowance (src.length+κ))) (fun t => ¬ GoodV ε C κ D src t) ≤
        ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ))) ∧
    (∀ {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (src : Bits),
      EncodedEdgeInput.parse src = some ⟨n,D⟩ →
      (∃ w, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) →
      probability (fairTape (allowance (src.length+κ)))
        (fun t => ¬ GoodE ε C κ D src t) ≤ ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ))) := by
  obtain ⟨C,h,v,e⟩ := CompactPriceLaw.simultaneous ε positive
  exact ⟨C,h,fun κ D => vertex_failure v κ D,fun κ D => edge_failure e κ D⟩

end DirectedFlowCutGap.CompactUniformTape
