import DirectedFlowCutGap.MeasuredResidualPreparation
import DirectedFlowCutGap.MeasuredResidualSelection
import DirectedFlowCutGap.HeavyResidualSurplusQuotaWire

/-! An original-frame sampler with charged heavy-arc inspection,
residual preparation, bounded selection and reached output lift. -/
namespace DirectedFlowCutGap.MeasuredResidualWire

open BinaryArithmetic (Bits)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open MeasuredResidualPreparation (admitted)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpackPaid_paid)
open HeavyResidualSurplusQuota (heavy remove cuts cuts_spec)
open MeasuredCommonArcs (maskSupport)

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) × Nat :=
  let input := unpackPaid source
  match input.1 with
  | none => (none, input.2)
  | some ⟨n, A, w⟩ =>
      let prepared := MeasuredResidualPreparation.prepare A w
      match prepared.1 with
      | none => (none, input.2 + prepared.2)
      | some (paid, family) =>
          let result := MeasuredResidualSelection.draw paid family trials tape
          (some ⟨n, result.1⟩, input.2 + prepared.2 + result.2)

def budget (n width trials : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n width + MeasuredResidualPreparation.budget n (width + 1) +
    MeasuredResidualSelection.budget n (2 * n) trials

private theorem reference_eq (source : Bits) (trials : Nat) (tape : Bits) :
    HeavyResidualSurplusQuotaWire.draw source trials tape =
      (unpackPaid source).1.bind fun ⟨n, A, w⟩ =>
        if admitted A w then
          some ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape⟩
        else none := by
  unfold HeavyResidualSurplusQuotaWire.draw
  rw [← unpackPaid_value]
  rfl

theorem draw_spec (source : Bits) (trials : Nat) (tape : Bits) :
    (draw source trials tape).1 = HeavyResidualSurplusQuotaWire.draw source trials tape ∧
      (draw source trials tape).2 ≤ budget (((unpackPaid source).1.map Sigma.fst).getD 0) source.length trials := by
  have frame := unpackPaid_paid source
  rw [reference_eq]
  unfold draw
  dsimp only
  cases read : (unpackPaid source).1 with
  | none =>
      rw [read] at frame
      refine ⟨rfl, ?_⟩
      change (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length at frame
      unfold budget
      exact frame.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  | some packet =>
      obtain ⟨n, A, w⟩ := packet
      have exactInput : MeasuredRescaleWire.unpack source = some ⟨n, (A,w)⟩ := by
        rw [← unpackPaid_value]
        exact read
      obtain ⟨dimension, fits⟩ := MeasuredRescaleWire.unpack_fields exactInput
      have counterFit : n.size ≤ source.length + 1 :=
        (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
      obtain ⟨support, prepared, prepFee⟩ :=
        MeasuredResidualPreparation.prepare_spec A w (Nat.succ_pos source.length) counterFit
          (fun e => BinaryFractionalWalkBounds.stored_mono (fits e.1 e.2) (Nat.le_succ _))
      rw [read] at frame
      change (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget n source.length at frame
      simp only [Option.bind_some, Option.map_some, Option.getD_some]
      by_cases inside : admitted A w
      · rw [prepared, ite_eq_left inside, ite_eq_left inside]
        let paid := (MeasuredHeavyMask.scan A w).1.1
        let residual := remove A (heavy A w)
        let family := NormalizedSurplusQuota.cuts residual w
        have joined : family.map (· ∪ maskSupport paid) = cuts A w := by
          unfold paid
          rw [support]
          rfl
        have exactDraw := MeasuredResidualSelection.draw_value paid family trials tape
        rw [joined] at exactDraw
        have short : family.length ≤ 2*n := by
          have cap := (cuts_spec A w inside).2.1
          rwa [← joined, List.length_map] at cap
        have paidDraw := MeasuredResidualSelection.draw_paid paid family trials tape
          (fun cut selected => MeasuredResidualLift.quota_card residual w selected)
        have within : MeasuredResidualSelection.budget n family.length trials ≤
            MeasuredResidualSelection.budget n (2*n) trials := by
          unfold MeasuredResidualSelection.budget BinaryFamilySampler.budget BinaryFamilySampler.listCharge
          gcongr
        refine ⟨congrArg (fun (result : Draw n) => (some ⟨n,result⟩ : Option (Σ k, Draw k))) exactDraw, ?_⟩
        change (unpackPaid source).2 + (MeasuredResidualPreparation.prepare A w).2 +
          (MeasuredResidualSelection.draw paid family trials tape).2 ≤ budget n source.length trials
        exact Nat.add_le_add (Nat.add_le_add frame prepFee) (paidDraw.trans within)
      · rw [prepared, ite_eq_right inside, ite_eq_right inside]
        refine ⟨rfl, ?_⟩
        change (unpackPaid source).2 + (MeasuredResidualPreparation.prepare A w).2 ≤ budget n source.length trials
        exact (Nat.add_le_add frame prepFee).trans (Nat.le_add_right _ _)

end DirectedFlowCutGap.MeasuredResidualWire
