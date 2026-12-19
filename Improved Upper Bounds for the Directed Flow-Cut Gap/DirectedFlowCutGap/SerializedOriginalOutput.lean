import DirectedFlowCutGap.ValidatedOriginalWires
import DirectedFlowCutGap.MeasuredPairedOutputCodec

/-! Add the paid final binary output frame to both original solvers.
Decoding recovers the complete typed result and the untouched random tail. -/
namespace DirectedFlowCutGap.SerializedOriginalOutput

open BinaryArithmetic (Bits)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open PhysicalCoverAccess (Read)
open Polynomial

private def serialize {A : Type} (emit : A → Bits × Nat) (prior : Read A) : Read Bits :=
  match prior.1 with
  | none => (none, prior.2 + 4)
  | some result =>
    let body := emit result
    (some body.1, prior.2 + body.2 + 4)

private theorem serialize_value {A : Type} (emit : A → Bits × Nat) (read : Bits → Option A)
    (recovered : ∀ x, read (emit x).1 = some x) (prior : Read A) :
    (serialize emit prior).1.bind read = prior.1 := by
  cases h : prior.1 with
  | none => simp only [serialize, h, Option.bind_none]
  | some result => simp only [serialize, h, Option.bind_some, recovered]

private theorem serialize_paid {A : Type} (emit : A → Bits × Nat) (prior : Read A) (cap : Nat)
    (work : ∀ x, prior.1 = some x → (emit x).2 ≤ cap) :
    (serialize emit prior).2 ≤ prior.2 + cap + 4 := by
  cases h : prior.1 with
  | none => simp only [serialize, h]; omega
  | some result =>
    have fee := work result h
    simp only [serialize, h]
    omega

def vertex (confidence : Nat) (source tape : Bits) : Read Bits :=
  serialize MeasuredPairedOutputCodec.vertex
    (ValidatedOriginalWires.vertexWithWrittenInstructionRom confidence source tape)

def edge (confidence : Nat) (source tape : Bits) : Read Bits :=
  serialize MeasuredPairedOutputCodec.edge
    (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape)

theorem vertex_value (confidence : Nat) (source tape : Bits) :
    (vertex confidence source tape).1.bind MeasuredPairedOutputCodec.readVertex =
      (ValidatedOriginalWires.vertexWithWrittenInstructionRom confidence source tape).1 :=
  serialize_value _ _ MeasuredPairedOutputCodec.vertex_spec _

theorem edge_value (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape).1 :=
  serialize_value _ _ MeasuredPairedOutputCodec.edge_spec _

private theorem vertex_dimension (confidence : Nat) (source tape : Bits) {result : VertexOutput}
    (observed : (ValidatedOriginalWires.vertexWithWrittenInstructionRom confidence source tape).1 = some result) :
    result.1 ≤ source.length := by
  have picked := (((ValidatedOriginalWires.vertexWithWrittenInstructionRom_refines confidence source tape).1.trans
      (ValidatedOriginalWires.vertexWithInstructionRom_refines confidence source tape).1).trans
      (ValidatedOriginalWires.vertexWithMachineRows_value confidence source tape)).trans
      ((CheckedOriginalWires.vertex_value confidence source tape).trans
        (AddressedSharedPairedWires.vertex_refines confidence source tape).1)
  have whole : (AddressedPairedVertex.run confidence source tape).1 = some result := picked.symm.trans observed
  rw [AddressedPairedVertex.run, Read.bind_value, AddressedCompactSourceInput.vertex_value] at whole
  obtain ⟨⟨n,D⟩, parsed, agrees⟩ := Option.bind_eq_some_iff.mp whole
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp agrees
  have shape := (ChargedSourceAssembly.vertex_dimensions ((ChargedSourceAssembly.vertex_value source).trans parsed)).1
  rw [← congrArg Sigma.fst same]
  exact shape

private theorem edge_written_value (confidence : Nat) (source tape : Bits) :
    (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape).1 =
      (AddressedPairedEdge.run confidence source tape).1 :=
    (((ValidatedOriginalWires.edgeWithWrittenInstructionRom_refines confidence source tape).1.trans
        (ValidatedOriginalWires.edgeWithInstructionRom_refines confidence source tape).1).trans
        (ValidatedOriginalWires.edgeWithMachineRows_value confidence source tape)).trans
        ((CheckedOriginalWires.edge_value confidence source tape).trans
          (AddressedSharedPairedWires.edge_refines confidence source tape).1)

private theorem edge_dimension (confidence : Nat) (source tape : Bits) {result : EdgeOutput}
    (observed : (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape).1 = some result) :
    result.1 ≤ source.length := by
  have whole : (AddressedPairedEdge.run confidence source tape).1 = some result :=
    (edge_written_value confidence source tape).symm.trans observed
  rw [AddressedPairedEdge.run, Read.bind_value, AddressedCompactSourceInput.edge_value] at whole
  obtain ⟨⟨n,D⟩, parsed, agrees⟩ := Option.bind_eq_some_iff.mp whole
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp agrees
  have shape := (ChargedSourceAssembly.edge_dimensions ((ChargedSourceAssembly.edge_value source).trans parsed)).1
  rw [← congrArg Sigma.fst same]
  exact shape

private theorem vertex_serialized_paid (entry : Nat → Bits → Bits → Read VertexOutput)
    (agrees : ∀ confidence source tape, (entry confidence source tape).1 =
      (ValidatedOriginalWires.vertexWithWrittenInstructionRom confidence source tape).1)
    (bounded : ∃ p : Polynomial Nat, ∀ confidence source tape,
      (entry confidence source tape).2 ≤ p.eval (source.length + confidence)) :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (serialize MeasuredPairedOutputCodec.vertex (entry confidence source tape)).2 ≤
        p.eval (source.length + confidence) := by
  obtain ⟨p, work⟩ := bounded
  refine ⟨p + MeasuredPairedOutputCodec.budget X + C 4, fun confidence source tape => ?_⟩
  have emit : (serialize MeasuredPairedOutputCodec.vertex (entry confidence source tape)).2 ≤
      (entry confidence source tape).2 +
        MeasuredPairedOutputCodec.budget source.length + 4 :=
    serialize_paid _ _ _ fun result seen => (MeasuredPairedOutputCodec.vertex_paid result).trans
      (MeasuredPairedOutputCodec.budget_mono (vertex_dimension confidence source tape ((agrees confidence source tape).symm.trans seen)))
  have paid := work confidence source tape
  have larger := MeasuredPairedOutputCodec.budget_mono (Nat.le_add_right source.length confidence)
  simp only [eval_add, MeasuredPairedOutputCodec.budget_eval, eval_X, eval_C]
  omega

theorem vertex_paid :
    ∃ p : Polynomial Nat, ∀ confidence source tape, (vertex confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  vertex_serialized_paid _ (fun _ _ _ => rfl) ValidatedOriginalWires.vertexWithWrittenInstructionRom_polynomial

private theorem edge_serialized_paid (entry : Nat → Bits → Bits → Read EdgeOutput)
    (agrees : ∀ confidence source tape, (entry confidence source tape).1 =
      (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape).1)
    (bounded : ∃ p : Polynomial Nat, ∀ confidence source tape,
      (entry confidence source tape).2 ≤ p.eval (source.length+confidence)) :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (serialize MeasuredPairedOutputCodec.edge (entry confidence source tape)).2 ≤
        p.eval (source.length+confidence) := by
  obtain ⟨p, work⟩ := bounded
  refine ⟨p + MeasuredPairedOutputCodec.budget X + C 4, fun confidence source tape => ?_⟩
  have emit : (serialize MeasuredPairedOutputCodec.edge (entry confidence source tape)).2 ≤
      (entry confidence source tape).2 + MeasuredPairedOutputCodec.budget source.length + 4 :=
    serialize_paid _ _ _ fun result seen => (MeasuredPairedOutputCodec.edge_paid result).trans
      (MeasuredPairedOutputCodec.budget_mono (edge_dimension confidence source tape
        ((agrees confidence source tape).symm.trans seen)))
  have paid := work confidence source tape
  have larger := MeasuredPairedOutputCodec.budget_mono (Nat.le_add_right source.length confidence)
  simp only [eval_add, MeasuredPairedOutputCodec.budget_eval, eval_X, eval_C]
  omega

theorem edge_paid :
    ∃ p : Polynomial Nat, ∀ confidence source tape, (edge confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  edge_serialized_paid _ (fun _ _ _ => rfl) ValidatedOriginalWires.edgeWithWrittenInstructionRom_polynomial

def vertexStreamed (confidence : Nat) (source tape : Bits) : Read Bits :=
  serialize MeasuredPairedOutputCodec.vertex
    (ValidatedOriginalWires.vertexWithStreamedInstructionRom confidence source tape)

def edgeStreamed (confidence : Nat) (source tape : Bits) : Read Bits :=
  serialize MeasuredPairedOutputCodec.edge
    (ValidatedOriginalWires.edgeWithStreamedInstructionRom confidence source tape)

private theorem serialize_bits_eq {A : Type} (emit : A → Bits × Nat) {left right : Read A}
    (same : left.1 = right.1) : (serialize emit left).1 = (serialize emit right).1 := by
  unfold serialize
  rw [same]
  cases right.1 <;> rfl

theorem vertexStreamed_bits (confidence : Nat) (source tape : Bits) :
    (vertexStreamed confidence source tape).1 = (vertex confidence source tape).1 :=
  serialize_bits_eq _ (ValidatedOriginalWires.vertexWithStreamedInstructionRom_value confidence source tape)

theorem edgeStreamed_bits (confidence : Nat) (source tape : Bits) :
    (edgeStreamed confidence source tape).1 = (edge confidence source tape).1 :=
  serialize_bits_eq _ (ValidatedOriginalWires.edgeWithStreamedInstructionRom_value confidence source tape)

theorem vertexStreamed_value (confidence : Nat) (source tape : Bits) :
    (vertexStreamed confidence source tape).1.bind MeasuredPairedOutputCodec.readVertex =
      (ValidatedOriginalWires.vertexWithWrittenInstructionRom confidence source tape).1 :=
  (congrArg (fun bits => bits.bind MeasuredPairedOutputCodec.readVertex) (vertexStreamed_bits confidence source tape)).trans
    (vertex_value confidence source tape)

theorem edgeStreamed_value (confidence : Nat) (source tape : Bits) :
    (edgeStreamed confidence source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape).1 :=
  (congrArg (fun bits => bits.bind MeasuredPairedOutputCodec.readEdge) (edgeStreamed_bits confidence source tape)).trans
    (edge_value confidence source tape)

theorem vertexStreamed_paid :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (vertexStreamed confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  vertex_serialized_paid _ ValidatedOriginalWires.vertexWithStreamedInstructionRom_value
    ValidatedOriginalWires.vertexWithStreamedInstructionRom_polynomial

theorem edgeStreamed_paid :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (edgeStreamed confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  edge_serialized_paid _ ValidatedOriginalWires.edgeWithStreamedInstructionRom_value
    ValidatedOriginalWires.edgeWithStreamedInstructionRom_polynomial

private def edgeFromBinaryPlan (confidence : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSampleFramePairedWires.edgeUsingSharedProjection AddressedBinaryPlanWires.edgeEntry (fun _ => rfl)
    confidence source tape

private theorem edgeFromBinaryPlan_value (confidence : Nat) (source tape : Bits) :
    (edgeFromBinaryPlan confidence source tape).1 =
      (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape).1 := by
  have paired := (AddressedSampleFramePairedWires.edgeUsingSharedProjection_refines
    AddressedBinaryPlanWires.edgeEntry (fun _ => rfl) confidence source tape).1
  have result := AddressedSampleFramePairedWires.edgeWithSharedProjectionControls_value confidence source tape
  exact (paired.trans result).trans (edge_written_value confidence source tape).symm

def edgeBinaryPlan (confidence : Nat) (source tape : Bits) : Read Bits :=
  serialize MeasuredPairedOutputCodec.edge (edgeFromBinaryPlan confidence source tape)

theorem edgeBinaryPlan_bits (confidence : Nat) (source tape : Bits) :
    (edgeBinaryPlan confidence source tape).1 = (edgeStreamed confidence source tape).1 :=
  (serialize_bits_eq _ (edgeFromBinaryPlan_value confidence source tape)).trans
    (edgeStreamed_bits confidence source tape).symm

theorem edgeBinaryPlan_value (confidence : Nat) (source tape : Bits) :
    (edgeBinaryPlan confidence source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape).1 :=
  (congrArg (fun bits => bits.bind MeasuredPairedOutputCodec.readEdge) (edgeBinaryPlan_bits confidence source tape)).trans
    (edgeStreamed_value confidence source tape)

theorem edgeBinaryPlan_paid :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (edgeBinaryPlan confidence source tape).2 ≤ p.eval (source.length+confidence) :=
  edge_serialized_paid _ edgeFromBinaryPlan_value
    (AddressedSampleFramePairedWires.edgeUsingSharedProjection_polynomial AddressedBinaryPlanWires.edgeEntry
      (fun _ => rfl) AddressedBinaryPlanWires.edgeEntry_polynomial)

def vertexWithVerifiedRom (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee)
    (confidence : Nat) (source tape : Bits) : Read Bits :=
  serialize MeasuredPairedOutputCodec.vertex
    (ValidatedOriginalWires.vertexWithVerifiedRom driver fee agrees confidence source tape)

def edgeWithVerifiedRom (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee)
    (confidence : Nat) (source tape : Bits) : Read Bits :=
  serialize MeasuredPairedOutputCodec.edge
    (ValidatedOriginalWires.edgeWithVerifiedRom driver fee agrees confidence source tape)

theorem vertexWithVerifiedRom_bits (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) (confidence : Nat) (source tape : Bits) :
    (vertexWithVerifiedRom driver fee agrees confidence source tape).1 = (vertex confidence source tape).1 :=
  serialize_bits_eq _ (ValidatedOriginalWires.vertexWithVerifiedRom_value driver fee agrees confidence source tape)

theorem edgeWithVerifiedRom_bits (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) (confidence : Nat) (source tape : Bits) :
    (edgeWithVerifiedRom driver fee agrees confidence source tape).1 = (edge confidence source tape).1 :=
  serialize_bits_eq _ (ValidatedOriginalWires.edgeWithVerifiedRom_value driver fee agrees confidence source tape)

theorem vertexWithVerifiedRom_paid (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (vertexWithVerifiedRom driver fee agrees confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  vertex_serialized_paid _ (ValidatedOriginalWires.vertexWithVerifiedRom_value driver fee agrees)
    (ValidatedOriginalWires.vertexWithVerifiedRom_polynomial driver fee agrees)

theorem edgeWithVerifiedRom_paid (driver : CheckedCanonicalValidated.RomDriver) (fee : Nat)
    (agrees : CheckedCanonicalValidated.RomDriverSpec driver fee) :
    ∃ p : Polynomial Nat, ∀ confidence source tape,
      (edgeWithVerifiedRom driver fee agrees confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  edge_serialized_paid _ (ValidatedOriginalWires.edgeWithVerifiedRom_value driver fee agrees)
    (ValidatedOriginalWires.edgeWithVerifiedRom_polynomial driver fee agrees)

/-- The actual solver result before frame emission. The dimension is
bounded on every accepted input, independently of the random suffix. -/
theorem vertex_before_output (confidence : ℕ) (source tape : Bits) :
    let prior := ValidatedOriginalWires.vertexWithWrittenInstructionRom confidence source tape
    (vertex confidence source tape).1 = prior.1.map (fun a => (MeasuredPairedOutputCodec.vertex a).1) ∧
      ∀ a, prior.1 = some a → a.1 ≤ source.length := by
  refine ⟨?_,fun _ found => vertex_dimension confidence source tape found⟩
  dsimp only [vertex,serialize]
  cases (ValidatedOriginalWires.vertexWithWrittenInstructionRom confidence source tape).1 <;> rfl

theorem edge_before_output (confidence : ℕ) (source tape : Bits) :
    let prior := ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape
    (edge confidence source tape).1 = prior.1.map (fun a => (MeasuredPairedOutputCodec.edge a).1) ∧
      ∀ a, prior.1 = some a → a.1 ≤ source.length := by
  refine ⟨?_,fun _ found => edge_dimension confidence source tape found⟩
  dsimp only [edge,serialize]
  cases (ValidatedOriginalWires.edgeWithWrittenInstructionRom confidence source tape).1 <;> rfl

end DirectedFlowCutGap.SerializedOriginalOutput
