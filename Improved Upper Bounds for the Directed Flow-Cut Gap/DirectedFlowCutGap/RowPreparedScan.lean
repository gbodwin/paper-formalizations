import DirectedFlowCutGap.RowPreparationBound

/-! Exact additive accounting for a first-success scan. The first
failed checks are paid and no later plan is built after success. -/
namespace DirectedFlowCutGap.RowPreparedScan

open BinaryArithmetic (Bits)
open MeasuredSearchScan (reached)
open RationalCheckedFactorScan (scan)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpack_fields)
open MeasuredCheckedFactorWire (Output)
open MeasuredAutomaticMultiplier (run)
open MeasuredPrunedScan (measure measure_eq)
open RowPreparedTrial (trial trial_eq)
open RowPreparationBound (overhead overhead_eval cost_eq cost_mono)
open AddressedReflexiveCorridor (buildRows)

theorem scan_add {β : Type} (left right : ℕ → Option β × ℕ) (more : ℕ → ℕ)
    (agree : ∀ a, left a = ((right a).1,(right a).2+more a)) (t : ℕ) :
    let old := scan right t
    scan left t = (old.1,old.2+∑ i ∈ Finset.range (reached old.1 t), more (i+1)) := by
  induction t with
  | zero => simp [scan,reached]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [scan,scan,ih]
    cases prior : (scan right t).1 with
    | some pair => simp only [prior,reached,Option.map_some,Option.getD_some]
    | none =>
      simp only [agree,reached,Option.map_none,Option.getD_none]
      cases hit : (right (t+1)).1 <;>
        simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,
          Finset.sum_range_succ] <;> congr 1 <;> omega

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
      ∑ i ∈ Finset.range (MeasuredSearchSourceBudget.stop A w params.1.2),
        ((buildRows A w (i+1).bits).2+2)
    else 0

theorem solve_eq (source : Bits) :
    let old := MeasuredPrunedScan.solve source
    solve source = (old.1,old.2+added source) := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,MeasuredPrunedScan.solve,added,parsed,Nat.add_zero]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    obtain ⟨dim,fit⟩ := unpack_fields ((unpackPaid_value source).symm.trans parsed)
    let m := (run A w).1.2
    have exactScan := scan_add (trial A w m source.length)
      (MeasuredPrunedTrial.trial A w m source.length) (fun a => (buildRows A w a.bits).2+2)
      (fun a => by rw [trial_eq A w m a dim fit,Nat.add_assoc]) n
    simp only [solve,MeasuredPrunedScan.solve,added,parsed,measure_eq]
    split
    · dsimp only [m] at exactScan
      rw [exactScan]
      simp only [MeasuredPrunedScan.scan_value A w _ _ fit,MeasuredSearchSourceBudget.stop]
      congr 1
      omega
    · simp only [Nat.add_zero]

theorem added_paid (source : Bits) : added source ≤ overhead.eval source.length := by
  rw [overhead_eval]
  cases parsed : (unpackPaid source).1 with
  | none => simp only [added,parsed,Nat.zero_le]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    obtain ⟨dim,fit⟩ := unpack_fields ((unpackPaid_value source).symm.trans parsed)
    simp only [added,parsed]
    split
    · have width := (Nat.size_le.mpr n.lt_two_pow_self).trans dim
      have limit := MeasuredSearchSourceBudget.stop_le A w (run A w).1.2
      let K := RowPreparationBound.cost source.length source.length+2
      refine le_trans (b := ∑ _i ∈ Finset.range (MeasuredSearchSourceBudget.stop A w (run A w).1.2), K) ?_ ?_
      · refine Finset.sum_le_sum fun i hi => ?_
        have index : i+1 ≤ n := (Finset.mem_range.mp hi).trans_le limit
        have digits := (Nat.size_eq_bits_len (i+1)).le.trans ((Nat.size_le_size index).trans width)
        have fee := AddressedReflexiveCorridor.buildRows_paid A w _ width fit digits
        rw [cost_eq] at fee
        exact Nat.add_le_add_right (fee.trans (cost_mono dim le_rfl)) 2
      · rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (limit.trans dim)
    · exact Nat.zero_le _

end DirectedFlowCutGap.RowPreparedScan
