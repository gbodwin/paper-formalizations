import DirectedFlowCutGap.AddressedPackedResources
import DirectedFlowCutGap.GuardedCutoffWork

/-! Route the measured integer cutoff through the addressed packed hard round.
The result keeps the old mask and literal tape suffix and records the new work. -/
namespace DirectedFlowCutGap.AddressedIntegerCutoff

open BinaryArithmetic RetainedGridState
open PhysicalIntegerRounding (Result)
open PhysicalCoverAccess (Read)
open IntegerEpochParameters (cap)

private theorem positive_level {n L : ℕ} (inside : (BinaryIntegerCutoff.compute n L).inside=true)
    (hard : (BinaryIntegerCutoff.compute n L).hard=true) : 0<L := by
  have enough := ((BinaryIntegerCutoff.hard_true n L ((BinaryIntegerCutoff.inside_true n L).mp inside)).mp hard).1
  have positive : 0<cap n := by unfold cap; positivity
  omega

abbrev HardRound := {n : ℕ} → (T : ℕ) → PairFlags n → (L : ℕ) → 0<L → Bits → Read (Flags n × Bits)

def runBinaryWith (round : HardRound) {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) : Read (Result n × ℕ) :=
  let gate := BinaryIntegerCutoff.compute n L
  let setup := gate.parameters.work+2*n+10
  let cut : Read (Result n) := if inside : gate.inside then
    if hard : gate.hard then
      let r := round T adj L (positive_level inside hard) tape
      (r.1.map (fun (mask,suffix) => ⟨mask,suffix,setup+r.2⟩),setup+r.2)
    else (some ⟨Vector.replicate n true,tape,setup⟩,setup)
  else (some ⟨Vector.replicate n false,tape,setup⟩,setup)
  (cut.1.map (fun r => (r,gate.paid)),cut.2+gate.paid)

def runBinary {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) : Read (Result n × ℕ) :=
  runBinaryWith AddressedPackedRounding.hard T adj L tape

def observe {n : ℕ} (r : Result n × ℕ) : Flags n × Bits := (r.1.mask,r.1.suffix)

attribute [local irreducible] BinaryIntegerCutoff.compute in
theorem resultWith_paid (round : HardRound) {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) {out : Result n × ℕ}
    (reached : (runBinaryWith round T adj L tape).1=some out) : out.1.paid+out.2 ≤ (runBinaryWith round T adj L tape).2 := by
  by_cases inside : (BinaryIntegerCutoff.compute n L).inside=true
  · by_cases hard : (BinaryIntegerCutoff.compute n L).hard=true
    · simp only [runBinaryWith,dite_eq_left inside,dite_eq_left hard] at reached ⊢
      cases known : (round T adj L (positive_level inside hard) tape).1 with
      | none => simp only [known,Option.map_none,reduceCtorEq] at reached
      | some pair =>
        simp only [known,Option.map_some,Option.some.injEq] at reached
        obtain ⟨mask,suffix⟩ := pair
        obtain rfl := reached
        exact le_rfl
    · simp only [runBinaryWith,dite_eq_left inside,dite_eq_right hard,Option.map_some,Option.some.injEq] at reached ⊢
      obtain rfl := reached
      exact le_rfl
  · simp only [runBinaryWith,dite_eq_right inside,Option.map_some,Option.some.injEq] at reached ⊢
    obtain rfl := reached
    exact le_rfl

theorem binaryWith_value (round : HardRound)
    (sound : ∀ {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (positive : 0<L) (tape : Bits),
      (round T adj L positive tape).1=(GuardedFuelFreeRounding.hard T adj L positive tape).1.map Result.observe)
    {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) :
    (runBinaryWith round T adj L tape).1.map observe = (GuardedCutoffWork.runBinary T adj L tape).1.map observe := by
  by_cases inside : (BinaryIntegerCutoff.compute n L).inside=true
  · by_cases hard : (BinaryIntegerCutoff.compute n L).hard=true
    · simp only [runBinaryWith,GuardedCutoffWork.runBinary,dite_eq_left inside,dite_eq_left hard,
        sound,Option.map_map,Function.comp_def,observe,
        PhysicalIntegerRounding.Result.observe]
    · simp only [runBinaryWith,GuardedCutoffWork.runBinary,dite_eq_left inside,dite_eq_right hard]
  · simp only [runBinaryWith,GuardedCutoffWork.runBinary,dite_eq_right inside]

theorem result_paid {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) {out : Result n × ℕ}
    (reached : (runBinary T adj L tape).1=some out) : out.1.paid+out.2 ≤ (runBinary T adj L tape).2 :=
  resultWith_paid AddressedPackedRounding.hard T adj L tape reached

theorem binary_value {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (tape : Bits) :
    (runBinary T adj L tape).1.map observe = (GuardedCutoffWork.runBinary T adj L tape).1.map observe :=
  binaryWith_value AddressedPackedRounding.hard AddressedPackedRounding.hard_value T adj L tape

def budgetFor (hardBudget : ℕ → ℕ → ℕ → ℕ) (n L T : ℕ) : ℕ :=
  EncodedEpochParameters.operationBound n+2*n+10+
    (if L≤n ∧ 64*cap n≤L ∧ n≤L^3 then hardBudget n L T else 0)

open Polynomial in
theorem budgetFor_polynomial (hardBudget : ℕ → ℕ → ℕ → ℕ)
    (metered : ∃ p : Polynomial ℕ, ∀ n L T, L≤n → hardBudget n L T ≤ p.eval (n+T)) :
    ∃ p : Polynomial ℕ, ∀ n L T, budgetFor hardBudget n L T ≤ p.eval (n+T) := by
  obtain ⟨p,hard⟩ := metered
  obtain ⟨q,old⟩ := PhysicalIntegerRoundingCost.round_budget_polynomial
  refine ⟨q+p,fun n L T => ?_⟩
  have setup : EncodedEpochParameters.operationBound n+2*n+10 ≤ q.eval (n+T) :=
    (Nat.le_add_right _ _).trans (old n L T)
  rw [eval_add]
  unfold budgetFor
  split
  next fits => exact Nat.add_le_add setup (hard n L T fits.1)
  next => exact setup.trans (Nat.le_add_right _ _)

theorem binaryWith_paid (round : HardRound) (hardBudget : ℕ → ℕ → ℕ → ℕ)
    (metered : ∀ {n : ℕ} (T : ℕ) (adj : PairFlags n) (L : ℕ) (positive : 0<L) (tape : Bits),
      (round T adj L positive tape).2 ≤ hardBudget n L T) {n T L B : ℕ} (adj : PairFlags n) (tape : Bits) (level : L.size ≤ B) :
    (runBinaryWith round T adj L tape).2 ≤ budgetFor hardBudget n L T+BinaryIntegerCutoff.budget n B := by
  let gate := BinaryIntegerCutoff.compute n L
  have overhead : gate.paid ≤ BinaryIntegerCutoff.budget n B := BinaryIntegerCutoff.compute_paid level
  have setup := EncodedEpochParameters.compute_bound n
  by_cases inside : L≤n
  · have hi := (BinaryIntegerCutoff.inside_true n L).mpr inside
    by_cases constraints : 64*cap n≤L ∧ n≤L^3
    · have hard := (BinaryIntegerCutoff.hard_true n L inside).mpr constraints
      have core := metered T adj L (positive_level hi hard) tape
      simp only [runBinaryWith,budgetFor,BinaryIntegerCutoff.parameters_value,dite_eq_left hi,dite_eq_left hard,
        ite_eq_left (And.intro inside constraints)]
      change (EncodedEpochParameters.compute n).work+2*n+10+
          (round T adj L (positive_level hi hard) tape).2+gate.paid ≤ _
      omega
    · have hard := fun h => constraints ((BinaryIntegerCutoff.hard_true n L inside).mp h)
      simp only [runBinaryWith,budgetFor,BinaryIntegerCutoff.parameters_value,dite_eq_left hi,dite_eq_right hard,
        ite_eq_right (fun h : L≤n ∧ 64*cap n≤L ∧ n≤L^3 => constraints h.2),Nat.add_zero]
      change (EncodedEpochParameters.compute n).work+2*n+10+gate.paid ≤ _
      omega
  · have hi := fun h => inside ((BinaryIntegerCutoff.inside_true n L).mp h)
    simp only [runBinaryWith,budgetFor,BinaryIntegerCutoff.parameters_value,dite_eq_right hi,
      ite_eq_right (fun h : L≤n ∧ 64*cap n≤L ∧ n≤L^3 => inside h.1),Nat.add_zero]
    change (EncodedEpochParameters.compute n).work+2*n+10+gate.paid ≤ _
    omega

def budget (n L T : ℕ) : ℕ := budgetFor AddressedPackedResources.hardBudget n L T

open Polynomial in
theorem budget_polynomial : ∃ p : Polynomial ℕ, ∀ n L T, budget n L T ≤ p.eval (n+T) :=
  budgetFor_polynomial _ AddressedPackedResources.hard_budget_polynomial

theorem binary_paid {n T L B : ℕ} (adj : PairFlags n) (tape : Bits) (level : L.size ≤ B) :
    (runBinary T adj L tape).2 ≤ budget n L T+BinaryIntegerCutoff.budget n B :=
  binaryWith_paid AddressedPackedRounding.hard _ AddressedPackedResources.hard_paid adj tape level

end DirectedFlowCutGap.AddressedIntegerCutoff
