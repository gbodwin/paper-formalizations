import DirectedFlowCutGap.AddressedOriginalWires
import DirectedFlowCutGap.AddressedSourcePolynomial
import DirectedFlowCutGap.PaidFramedVertexCost
import DirectedFlowCutGap.PaidFramedEdgeCost

/-! Polynomial bounds on the recorded work of both addressed original-input
entries. The source meter is composed with the established paid solver cores. -/
namespace DirectedFlowCutGap.AddressedOriginalWireCost

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open PhysicalIntegerRoundingCost (eval_mono)

private theorem replace_parser {I A : Type} (old fresh : Read I) (same : fresh.1 = old.1)
    (runOld runFresh : I → Read A) (fees : ∀ i, (runFresh i).2 = (runOld i).2+8) :
    (fresh >>= runFresh).2 ≤ fresh.2+(old >>= runOld).2+8 := by
  change (Read.bind fresh runFresh).2 ≤ fresh.2+(Read.bind old runOld).2+8
  cases h : fresh.1 with
  | none =>
    have prior : old.1 = none := same.symm.trans h
    simp only [Read.bind,h,prior]
    omega
  | some input =>
    have prior : old.1 = some input := same.symm.trans h
    simp only [Read.bind,h,prior,fees]
    omega

attribute [local irreducible] PaidFramedVertexWire.run PaidDirectEdgeWire.runOn

set_option maxHeartbeats 1200000 in
theorem vertex_charge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (AddressedOriginalWires.vertex κ mode source tape).2 ≤
      (AddressedCachedSourceInput.vertex source).2+(PaidFramedVertexWire.vertexWithCost κ mode source tape).2+8 := by
  have same := (AddressedCachedSourceInput.vertex_value source).trans (PhysicalSourceInputJoin.vertex_value source).symm
  unfold AddressedOriginalWires.vertex PaidFramedVertexWire.vertexWithCost
  exact replace_parser _ _ same _ _ (fun _ => rfl)

theorem edge_charge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (AddressedOriginalWires.edge κ mode source tape).2 ≤
      (AddressedCachedSourceInput.edge source).2+(PaidDirectEdgeWire.edgeWithCost κ mode source tape).2+8 := by
  have same := (AddressedCachedSourceInput.edge_value source).trans (PhysicalSourceInputJoin.edge_value source).symm
  unfold AddressedOriginalWires.edge PaidDirectEdgeWire.edgeWithCost
  exact replace_parser _ _ same _ _ (fun _ => rfl)

theorem vertex_polynomial : ∃ p : Polynomial ℕ,
    ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
      (AddressedOriginalWires.vertex κ mode source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨parser,parse_eq⟩ := AddressedSourcePolynomial.validation_work
  obtain ⟨solver,solve_paid⟩ := PaidFramedVertexWire.wire_polynomial
  refine ⟨parser+solver+8,fun κ mode source tape => ?_⟩
  have parsed := AddressedCachedSourceInput.vertex_paid source
  rw [← parse_eq] at parsed
  have sourceFee := parsed.trans (eval_mono parser (Nat.le_add_right source.length κ))
  simp only [eval_add,eval_ofNat]
  exact (vertex_charge κ mode source tape).trans
    (Nat.add_le_add_right (Nat.add_le_add sourceFee (solve_paid κ mode source tape)) 8)

theorem edge_polynomial : ∃ p : Polynomial ℕ,
    ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
      (AddressedOriginalWires.edge κ mode source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨parser,parse_eq⟩ := AddressedSourcePolynomial.validation_work
  obtain ⟨solver,solve_paid⟩ := PaidDirectEdgeWire.wire_polynomial
  refine ⟨parser+solver+8,fun κ mode source tape => ?_⟩
  have parsed := AddressedCachedSourceInput.edge_paid source
  rw [← parse_eq] at parsed
  have sourceFee := parsed.trans (eval_mono parser (Nat.le_add_right source.length κ))
  simp only [eval_add,eval_ofNat]
  exact (edge_charge κ mode source tape).trans
    (Nat.add_le_add_right (Nat.add_le_add sourceFee (solve_paid κ mode source tape)) 8)

end DirectedFlowCutGap.AddressedOriginalWireCost
