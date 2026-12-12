import DirectedFlowCutGap.MeasuredAutomaticSearchTrial

/-! The first-success scan pays for every reached trial, including
failed ones. Its allowance ends at the first successful parameter. -/
namespace DirectedFlowCutGap.MeasuredSearchScan

open scoped BigOperators
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpack_fields)
open MeasuredCheckedFactorWire (Output)
open RationalCheckedFactorScan (scan)
open MeasuredAutomaticMultiplier (run)
open MeasuredAutomaticSearchTrial (trial work trial_value trial_paid)

theorem scan_value {n : ℕ} (A : Adjacency n) (w : Weights n) (m t : ℕ) :
    (scan (trial A w m) t).1 = (scan (AutomaticBinaryScan.trial A w m) t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [scan,ih]
    cases (scan (AutomaticBinaryScan.trial A w m) t).1 <;> simp only [trial_value,ih]

def reached {β : Type} (answer : Option (ℕ × β)) (t : ℕ) : ℕ :=
  (answer.map Prod.fst).getD t

theorem scan_paid {β : Type} (attempt : ℕ → Option β × ℕ) (limit : ℕ → ℕ)
    (paid : ∀ a, (attempt a).2 ≤ limit a) (t : ℕ) :
    (scan attempt t).2 ≤
      ∑ i ∈ Finset.range (reached (scan attempt t).1 t), limit (i+1) := by
  induction t with
  | zero => simp [scan,reached]
  | succ t ih =>
    rw [scan]
    cases prior : (scan attempt t).1 with
    | some answer => simpa only [prior,reached,Option.map_some,Option.getD_some] using ih
    | none =>
      simp only [prior,reached,Option.map_none,Option.getD_none] at ih
      have bound := Nat.add_le_add ih (paid (t+1))
      cases result : (attempt (t+1)).1 <;>
        simp only [reached,result,Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,
          Finset.sum_range_succ] <;> exact bound

def solve (source : Bits) : Option Output × ℕ :=
  let input := unpackPaid source
  match input.1 with
  | none => (none,input.2+2)
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then
      let found := scan (trial A w params.1.2) n
      (found.1.map (fun pair => ⟨n,pair⟩),input.2+found.2+9+params.2)
    else (some ⟨n,(0,[∅])⟩,input.2+3+params.2)

theorem solve_value (source : Bits) :
    (solve source).1 = (MeasuredAutomaticScan.solve source).1 := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,MeasuredAutomaticScan.solve,parsed]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [solve,MeasuredAutomaticScan.solve,parsed]
    split <;> simp only [scan_value]

def trialBudget (source : Bits) : ℕ :=
  match (unpackPaid source).1 with
  | none => 0
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then
      let t := reached (scan (AutomaticBinaryScan.trial A w params.1.2) n).1 n
      ∑ i ∈ Finset.range t, work A w params.1.2 (i+1) source.length
    else 0

theorem solve_paid (source : Bits) :
    (solve source).2 ≤ (MeasuredAutomaticScan.solve source).2 + trialBudget source := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,MeasuredAutomaticScan.solve,parsed,trialBudget,Nat.add_zero,le_refl]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [solve,MeasuredAutomaticScan.solve,trialBudget,parsed]
    split
    · have counted := scan_paid (trial A w (run A w).1.2)
        (fun a => work A w (run A w).1.2 a source.length)
        (fun a => trial_paid A w _ a (unpack_fields ((unpackPaid_value source).symm.trans parsed)).2) n
      rw [scan_value] at counted
      omega
    · omega

end DirectedFlowCutGap.MeasuredSearchScan
