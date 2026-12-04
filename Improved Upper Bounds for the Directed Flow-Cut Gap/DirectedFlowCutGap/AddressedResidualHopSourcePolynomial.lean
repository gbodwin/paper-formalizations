import DirectedFlowCutGap.AddressedResidualHopWire

/-! A single source-length polynomial for the recorded addressed residual route. -/
namespace DirectedFlowCutGap.AddressedResidualHopSourcePolynomial

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open RationalEdgeDecomposition (originalTotal)
open Polynomial

private def tableEnvelope {R : Type*} [Semiring R] (n width : R) : R :=
  let cells := n*n
  let layout := cells*(1040*(2*width+1)^2+48*(width+1)^2+12+4*BinaryVectorAccess.budget width+8)+4*n*n+4
  let graph := layout + AddressedVectorSetup.packBudget cells (cells+1) 1 +
    2*AddressedVectorSetup.packBudget cells (cells+1) width + 12*n*n+8
  let read (w : R) := AddressedVectorRead.budget (AddressedVectorSetup.heapBudget cells (cells+1) w) (cells+1)+4
  let index := 560*(width+1)^2+32*(3*width+3)+16*(4*width+3)^2+12
  let reads := n*(n*((n+1)*(index+(read 1+4)+(2*read width+16*(width+1)^2+8)+8)))
  let walkWidth := n*(width+2)+1
  let relax := 2+4096*(walkWidth+width+3)^2+64
  let passes := n*(n*((n+1)*relax+17)+1+6)+8
  let column := passes+n*((n+1)*(2048*(n*(width+2)+2)^2+12)+1)+n+1
  graph+n*(column+reads)+n+1

private theorem table_exact (n width : ℕ) : StoredDistanceTable.tableBudget n width = tableEnvelope n width := rfl

private theorem table_eval (n w : Polynomial ℕ) (length : ℕ) :
    (tableEnvelope n w).eval length = tableEnvelope (n.eval length) (w.eval length) := by
  simp only [tableEnvelope, AddressedVectorRead.budget_eval, AddressedVectorSetup.packBudget,
    AddressedVectorRead.keyBudget, AddressedVectorSetup.heapBudget, BinaryVectorAccess.budget,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one]

private theorem table_mono {n m width larger : ℕ} (dimension : n ≤ m) (fields : width ≤ larger) :
    StoredDistanceTable.tableBudget n width ≤ StoredDistanceTable.tableBudget m larger := by
  have prep := PhysicalAllowanceFields.prepareBudget_mono dimension fields
  have reads := StoredDistanceTable.columnReadBudget_mono dimension fields
  have column : CachedDistanceTable.columnWork n width ≤ CachedDistanceTable.columnWork m larger := by
    unfold CachedDistanceTable.columnWork BinaryFractionalWalkBounds.roundsBound
      BinaryFractionalWalkBounds.passBound BinaryFractionalWalkBounds.relaxBound
    gcongr
  unfold StoredDistanceTable.tableBudget
  gcongr

private def extra {R : Type*} [Semiring R] (m : R) : R :=
  let cells := m*m
  tableEnvelope m (m+1) + 40*(5+2)^2 +
    (cells*(14+(2048*(3*m+8)^2+2)) + (cells^2+15*cells+2)) + 3*cells+5+4

private theorem extra_eval (m : ℕ) : (extra Polynomial.X).eval m = extra m := by
  simp only [extra, table_eval, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one]

noncomputable def sourcePolynomial : Polynomial ℕ := CertifiedPaidCorridorWire.sourceShortcutPolynomial + extra X

theorem source_budget_le {n length limit : ℕ} (dimension : n ≤ length) (small : limit ≤ 16) :
    MeasuredRescaleWire.unpackBudget n length + AddressedResidualHopWire.budget n (length+1) limit ≤
      sourcePolynomial.eval length := by
  have table := table_mono dimension (Nat.add_le_add_right dimension 1)
  have width : limit.size ≤ 5 := (Nat.size_le_size small).trans (by decide)
  have comparisons : max (3*n+1) (limit.size+1) ≤ 3*length+7 := by
    apply max_le
    · have tripled := Nat.mul_le_mul_left 3 dimension
      omega
    · omega
  have hop : AddressedResidualHopCheck.budget n limit + 4 ≤ extra length := by
    simp only [table_exact] at table
    have cells := Nat.mul_le_mul dimension dimension
    have squared : (max (3 * n + 1) (limit.size + 1) + 1)^2 ≤ (3 * length + 8)^2 := by
      exact Nat.pow_le_pow_left (by omega) 2
    have test : 14+(2048*(max (3*n+1) (limit.size+1)+1)^2+2) ≤ 14+(2048*(3*length+8)^2+2) := by
      omega
    have encoding : 40*(limit.size+2)^2 ≤ 40*(5+2)^2 := by gcongr
    have layout : EncodedRoundingInput.arrayBound (n*n) ≤ EncodedRoundingInput.arrayBound (length*length) := by
      unfold EncodedRoundingInput.arrayBound
      gcongr
    change tableEnvelope n (n+1)+40*(limit.size+2)^2+
      (n*n*(14+(2048*(max (3*n+1) (limit.size+1)+1)^2+2))+EncodedRoundingInput.arrayBound (n*n))+
      3*(n*n)+5+4 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add table encoding) (Nat.add_le_add (Nat.mul_le_mul cells test) layout))
        (Nat.mul_le_mul_left 3 cells)) 5) 4
  simp only [sourcePolynomial, Polynomial.eval_add, extra_eval, CertifiedPaidCorridorWire.sourceShortcutPolynomial_eval]
  calc
    MeasuredRescaleWire.unpackBudget n length + AddressedResidualHopWire.budget n (length+1) limit =
      CertifiedPaidCorridorWire.shortcutBudget n length (length+1) + (AddressedResidualHopCheck.budget n limit + 4) := by
      unfold AddressedResidualHopWire.budget AddressedPaidResidualHop.budget CertifiedPaidCorridorWire.shortcutBudget
      ring
    _ ≤ _ := Nat.add_le_add (CertifiedPaidCorridorWire.shortcutBudget_mono dimension length (length+1)) hop

private theorem small_limit {n : ℕ} (A : BinaryFractionalWalkOracle.Adjacency n) (w : RationalEdgeThresholds.Weights n) :
    8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) ≤ 16 := by
  unfold RationalCheckedCorridorFamily.lowerFactor
  split <;> first | decide | (split <;> decide)

theorem drawSource_total_polynomial (source tape : Bits) :
    ResidualClusterSourcePolynomial.recordedTotal (AddressedResidualHopWire.drawSource source tape) ≤
      sourcePolynomial.eval source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    obtain ⟨stopped, parsed⟩ := AddressedResidualHopWire.drawSource_invalid decoded tape
    simp only [ResidualClusterSourcePolynomial.recordedTotal, stopped, Option.map_none, Option.getD_none,
      Nat.add_zero]
    exact parsed.trans ((Nat.le_add_right _ _).trans (source_budget_le (Nat.zero_le _) (Nat.zero_le 16)))
  | some data =>
    obtain ⟨n,A,w⟩ := data
    have dimension := (MeasuredRescaleWire.unpack_fields decoded).1
    have static := source_budget_le dimension (small_limit A w)
    cases selected : (AddressedPaidResidualHop.prepare A w).1 with
    | none =>
      have output := AddressedResidualHopWire.drawSource_refused decoded tape selected
      have parsed := MeasuredRescaleWire.unpackPaid_paid source
      simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parsed
      have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
        BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
      have preparation := AddressedPaidResidualHop.prepare_paid A w (by omega) fit
      have prepBound : (AddressedPaidResidualHop.prepare A w).2 ≤ AddressedResidualHopWire.budget n (source.length+1)
          (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) :=
        preparation.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      simp only [ResidualClusterSourcePolynomial.recordedTotal, output, Option.map_some, Option.getD_some,
        Option.map_none, Option.getD_none, Nat.add_zero]
      exact (Nat.add_le_add parsed prepBound).trans static
    | some paid =>
      obtain ⟨_, _, _, output, work, _, _⟩ := AddressedResidualHopWire.drawSource_accepted decoded tape selected
      simp only [ResidualClusterSourcePolynomial.recordedTotal, output, Option.map_some, Option.getD_some]
      rw [← Nat.add_assoc]
      exact work.trans static

end DirectedFlowCutGap.AddressedResidualHopSourcePolynomial
