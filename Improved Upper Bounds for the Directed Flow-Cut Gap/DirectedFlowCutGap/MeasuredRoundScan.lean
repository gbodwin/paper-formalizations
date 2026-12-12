import DirectedFlowCutGap.MeasuredRoundTrial

/-! Only reached trials pay for their own stored controls, clipped
matrix, residual total and exact number of pricing rounds. -/
namespace DirectedFlowCutGap.MeasuredRoundScan

open BinaryArithmetic (Bits)
open MeasuredSearchScan (reached)
open RationalCheckedFactorScan (scan scan_some)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpack_fields)
open MeasuredCheckedFactorWire (Output)
open MeasuredAutomaticMultiplier (run run_multiplier run_gate)
open MeasuredPrunedScan (measure measure_eq)
open RowPreparedScan (scan_add)
open MeasuredRoundTrial (trial trial_eq budget polynomial polynomial_eval)

def solve (source : Bits) : Option Output × ℕ :=
  let input := unpackPaid source
  match input.1 with
  | none => (none,input.2+2)
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then
      let span := measure source
      let found := scan (trial A w params.1.2 span.1) n
      (found.1.map (fun pair => ⟨n,pair⟩),input.2+found.2+9+params.2+span.2)
    else (some ⟨n,(0,[∅])⟩,input.2+3+params.2)

def added (source : Bits) : ℕ :=
  match (unpackPaid source).1 with
  | none => 0
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then
      let old := scan (RowPreparedTrial.trial A w params.1.2 source.length) n
      ∑ i ∈ Finset.range (reached old.1 n),
        MeasuredRoundTrial.added A w params.1.2 source.length (i+1)
    else 0

theorem solve_eq (source : Bits) :
    let old := RowPreparedScan.solve source
    solve source = (old.1,old.2+added source) := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,RowPreparedScan.solve,added,parsed,Nat.add_zero]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    let m := (run A w).1.2
    have exactScan := scan_add (trial A w m source.length)
      (RowPreparedTrial.trial A w m source.length) (MeasuredRoundTrial.added A w m source.length)
      (trial_eq A w m source.length) n
    simp only [solve,RowPreparedScan.solve,added,parsed,measure_eq]
    split
    · dsimp only [m] at exactScan
      rw [exactScan]
      dsimp only
      congr 1
      omega
    · simp only [Nat.add_zero]

theorem reached_le {β : Type} (attempt : ℕ → Option β × ℕ) (t : ℕ) :
    reached (scan attempt t).1 t ≤ t := by
  unfold reached
  cases hit : (scan attempt t).1 with
  | none => exact le_rfl
  | some pair =>
    obtain ⟨a,L⟩ := pair
    exact (scan_some _ _ hit).2.1

theorem added_paid (source : Bits) : added source ≤ polynomial.eval source.length := by
  rw [polynomial_eval]
  cases parsed : (unpackPaid source).1 with
  | none => simp only [added,parsed,Nat.zero_le]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    have graph := (unpackPaid_value source).symm.trans parsed
    obtain ⟨dim,fit⟩ := unpack_fields graph
    simp only [added,parsed]
    split
    · rename_i active
      have scale : (run A w).1.2 ≤ 2*source.length := by
        rw [run_multiplier]
        exact (TotalMassClipping.multiplier_dimension A w ((run_gate A w).mp active.2)
          (by omega)).trans (Nat.mul_le_mul_left _ (LiteralEdgeCells.unpack_bound graph).le)
      let attempt := RowPreparedTrial.trial A w (run A w).1.2 source.length
      let r := reached (scan attempt n).1 n
      have limit : r ≤ n := reached_le attempt n
      refine le_trans (b := ∑ _i ∈ Finset.range r, budget source.length) ?_ ?_
      · refine Finset.sum_le_sum fun i hi => ?_
        have index : i+1 ≤ n := (Finset.mem_range.mp hi).trans_le limit
        exact MeasuredRoundTrial.added_paid A w dim index scale fit
      · rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (limit.trans dim)
    · exact Nat.zero_le _

end DirectedFlowCutGap.MeasuredRoundScan
