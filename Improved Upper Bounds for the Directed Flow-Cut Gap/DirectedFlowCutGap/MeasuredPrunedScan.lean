import DirectedFlowCutGap.MeasuredPrunedTrial
import DirectedFlowCutGap.MeasuredSearchScan

/-! One zero-excluding plan per reached search trial. A single recorded traversal
provides the length and the charge at the start of an active scan. -/
namespace DirectedFlowCutGap.MeasuredPrunedScan

open scoped BigOperators
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpack_fields)
open MeasuredCheckedFactorWire (Output)
open RationalCheckedFactorScan (scan)
open MeasuredAutomaticMultiplier (run)
open MeasuredSearchScan (scan_paid reached)
open MeasuredPrunedTrial (trial work trial_value trial_paid)

theorem scan_value {n input : ℕ} (A : Adjacency n) (w : Weights n) (m t : ℕ)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] input) :
    (scan (trial A w m input) t).1 = (scan (AutomaticBinaryScan.trial A w m) t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [scan,ih]
    cases (scan (AutomaticBinaryScan.trial A w m) t).1 <;> simp only [trial_value A w m _ fit,MeasuredAutomaticSearchTrial.trial_value,ih]

/-- One counted step per bit. The empty list contributes no step. -/
def measureFrom : Bits → ℕ → ℕ × ℕ
  | [], k => (k,k)
  | _ :: xs, k => measureFrom xs (k+1)

def measure (source : Bits) : ℕ × ℕ := measureFrom source 0

theorem measureFrom_eq (source : Bits) (k : ℕ) :
    measureFrom source k = (k+source.length,k+source.length) := by
  induction source generalizing k with
  | nil => rfl
  | cons _ _ ih =>
    rw [measureFrom,ih,List.length_cons]
    congr 1 <;> omega

theorem measure_eq (source : Bits) : measure source = (source.length,source.length) := by
  simp only [measure,measureFrom_eq,Nat.zero_add]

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

theorem solve_value (source : Bits) :
    (solve source).1 = (MeasuredAutomaticScan.solve source).1 := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,MeasuredAutomaticScan.solve,parsed]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [solve,measure_eq,MeasuredAutomaticScan.solve,parsed]
    have fit := (unpack_fields ((unpackPaid_value source).symm.trans parsed)).2
    split <;> simp only [scan_value A w _ _ fit]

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
    (solve source).2 ≤ (MeasuredAutomaticScan.solve source).2 + source.length + trialBudget source := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [solve,MeasuredAutomaticScan.solve,parsed,trialBudget]; omega
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    simp only [solve,measure_eq,MeasuredAutomaticScan.solve,trialBudget,parsed]
    split
    · have fit := (unpack_fields ((unpackPaid_value source).symm.trans parsed)).2
      have counted := scan_paid (trial A w (run A w).1.2 source.length)
        (fun a => work A w (run A w).1.2 a source.length)
        (fun a => trial_paid A w _ a fit) n
      rw [scan_value A w _ _ fit] at counted
      omega
    · omega

end DirectedFlowCutGap.MeasuredPrunedScan
