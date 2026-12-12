import DirectedFlowCutGap.RationalCheckedCorridorOracle
import DirectedFlowCutGap.RationalClippedInputWidths
import DirectedFlowCutGap.AddressedQuadraticGuardWire

/-! Join the literal graph guard to the checked priced-cut constructor.
The ledger covers the guard, the reached parse and supplied oracle fees. -/
namespace DirectedFlowCutGap.RationalCheckedCorridorOracleWire

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalQuadraticCorridorGuard (corridorAdjacency clippedGuard)
open RationalTunableEdgeFamily (processed)
open ExactFlowCutGap (efg)
open NNRatStoredBounds (Bounded)

abbrev Oracle := ∀ (n : ℕ), Adjacency n → Weights n → ℕ →
  (Edge n → ℚ≥0) → Finset (Edge n) × ℕ

abbrev Outcome := Σ (n : ℕ), List (Finset (Edge n))

private def choose {n : ℕ} (oracle : Oracle) (A : Adjacency n) (w : Weights n)
    (a m : ℕ) : Option (List (Finset (Edge n))) × ℕ :=
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  RationalCheckedCorridorOracle.cuts A w a m (oracle n B q (5*a))

def run (source factor multiplier : Bits) (oracle : Oracle) : Option Outcome × ℕ :=
  let guard := AddressedQuadraticGuardWire.runReflexive source factor multiplier
  if guard.1 = some true then
    let parsed := MeasuredRescaleWire.unpackPaid source
    match parsed.1 with
    | none => (none,guard.2+parsed.2+4)
    | some ⟨n,(A,w)⟩ =>
      let result := choose oracle A w (value factor) (value multiplier)
      (result.1.map (fun cuts => ⟨n,cuts⟩),guard.2+parsed.2+result.2+5)
  else (none,guard.2+3)

/-- Every returned family satisfies the original cut and marginal guarantee.
Only the input dimension bounds the supplied factor in the horizon. -/
theorem run_sound_of_success {source factor multiplier : Bits} {oracle : Oracle} {out : Outcome}
    (found : (run source factor multiplier oracle).1 = some out)
    (bounded : ∀ (n : ℕ) (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
      value factor ≤ n) :
    ∃ (A : Adjacency out.1) (w : Weights out.1),
      MeasuredRescaleWire.unpack source = some ⟨out.1,(A,w)⟩ ∧
      let a := value factor
      let m := value multiplier
      let L := out.2
      0 < L.length ∧
      L.length ≤ 2*(out.1*m)*
        (⌈RationalWeakFamily.edgeMagnitude (out.1*(out.1*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  by_cases reached : (AddressedQuadraticGuardWire.runReflexive source factor multiplier).1 = some true
  · cases parsed : (MeasuredRescaleWire.unpackPaid source).1 with
    | none =>
      simp [run,reached,parsed] at found
    | some frame =>
      obtain ⟨n,A,w⟩ := frame
      have parsedExact := (MeasuredRescaleWire.unpackPaid_value source).symm.trans parsed
      have gate := reached
      rw [AddressedQuadraticGuardWire.runReflexive_value,AddressedQuadraticGuardWire.run_refines,
        parsedExact,Option.map_some] at gate
      have checked := Option.some.inj gate
      change RationalOptimalPositiveSupport.check A w (value factor) (value multiplier) = true at checked
      have controls := checked
      rw [RationalOptimalPositiveSupport.check,Bool.and_eq_true,decide_eq_true_eq] at controls
      obtain ⟨vertices,aPos,positive,_,_⟩ := controls.1
      simp only [run,reached,ite_true,parsed] at found
      obtain ⟨L,returned,rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨A,w,parsedExact,RationalCheckedCorridorOracle.cuts_sound_of_success
        (by omega) positive A w aPos (bounded n A w parsedExact) _ returned⟩
  · simp [run,reached] at found

theorem run_sound {source factor multiplier : Bits} {oracle : Oracle} {out : Outcome}
    (found : (run source factor multiplier oracle).1 = some out)
    (upper : ∀ (n : ℕ) (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
      efg n (totalEdgeWeight (graph A) (weights w)) ≤ value factor ∧ value factor ≤ n) :
    ∃ (A : Adjacency out.1) (w : Weights out.1),
      MeasuredRescaleWire.unpack source = some ⟨out.1,(A,w)⟩ ∧
      let a := value factor
      let m := value multiplier
      let L := out.2
      0 < L.length ∧
      L.length ≤ 2*(out.1*m)*
        (⌈RationalWeakFamily.edgeMagnitude (out.1*(out.1*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) :=
  run_sound_of_success found (fun n A w parsed => (upper n A w parsed).2)

private def planned {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) : ℕ :=
  RationalWeakFamily.factorRounds (n*(a*m)) (originalTotal (corridorAdjacency A w a) w) (5*a)

def recordedBudget (source factor multiplier : Bits) (cap : ℕ) : ℕ :=
  let parsed := MeasuredRescaleWire.unpack source
  AddressedQuadraticGuardWire.reflexiveBudget source factor multiplier +
    MeasuredRescaleWire.unpackBudget (parsed.map Sigma.fst |>.getD 0) source.length +
    ((parsed.map fun ⟨_,(A,w)⟩ => planned A w (value factor) (value multiplier)).getD 0)*cap+5

private theorem run_paid_with (source factor multiplier : Bits) (oracle : Oracle) {cap : ℕ}
    (family_paid : ∀ (n : ℕ) (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
      (choose oracle A w (value factor) (value multiplier)).2 ≤
        planned A w (value factor) (value multiplier)*cap) :
    (run source factor multiplier oracle).2 ≤ recordedBudget source factor multiplier cap := by
  have gate := AddressedQuadraticGuardWire.runReflexive_paid source factor multiplier
  have parse := MeasuredRescaleWire.unpackPaid_paid source
  by_cases reached : (AddressedQuadraticGuardWire.runReflexive source factor multiplier).1 = some true
  · cases parsed : (MeasuredRescaleWire.unpackPaid source).1 with
    | none =>
      have known := (MeasuredRescaleWire.unpackPaid_value source).symm.trans parsed
      simp only [parsed,Option.map_none,Option.getD_none] at parse
      simp only [run,reached,ite_true,parsed,recordedBudget,known,Option.map_none,Option.getD_none,
        Nat.zero_mul,Nat.add_zero]
      omega
    | some frame =>
      obtain ⟨n,A,w⟩ := frame
      have known := (MeasuredRescaleWire.unpackPaid_value source).symm.trans parsed
      simp only [parsed,Option.map_some,Option.getD_some] at parse
      have checked : (choose oracle A w (value factor) (value multiplier)).2 ≤
          planned A w (value factor) (value multiplier)*cap :=
        family_paid n A w known
      simp only [run,reached,ite_true,parsed,recordedBudget,known,Option.map_some,Option.getD_some]
      omega
  · simp only [run,ite_eq_right reached,recordedBudget]
    omega

theorem run_paid (source factor multiplier : Bits) (oracle : Oracle) {cap : ℕ}
    (paid : ∀ (n : ℕ) (A : Adjacency n) (w : Weights n) (a : ℕ) (c : Edge n → ℚ≥0),
      (oracle n A w a c).2 ≤ cap) :
    (run source factor multiplier oracle).2 ≤ recordedBudget source factor multiplier cap :=
  run_paid_with source factor multiplier oracle (fun n A w _ =>
    RationalCheckedCorridorOracle.cuts_paid A w _ _ _ (paid n _ _ _))

def queryAllowance {n : ℕ} (source : Bits) (A : Adjacency n) (w : Weights n) (a m : ℕ) : ℕ :=
  RationalClippedQueryWidths.queryWidth (n*n) (n*(a*m)) (5*a)
    (RationalClippedInputWidths.width (a*m) source.length) (planned A w a m)

theorem run_paid_for_width (source factor multiplier : Bits) (oracle : Oracle) {cap : ℕ}
    (paid : ∀ (n : ℕ) (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
      let a := value factor
      let m := value multiplier
      ∀ c, (∀ e, Bounded (c e) (queryAllowance source A w a m)) →
        (oracle n (corridorAdjacency A w a) (processed (a*m) w) (5*a) c).2 ≤ cap) :
    (run source factor multiplier oracle).2 ≤ recordedBudget source factor multiplier cap := by
  apply run_paid_with
  intro n A w parsed
  let a := value factor
  let m := value multiplier
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  have fields := (MeasuredRescaleWire.unpack_fields parsed).2
  have sizes (e : Edge n) :
      Bounded (originalWeight B q e) (RationalClippedInputWidths.width (a*m) source.length) :=
    RationalClippedInputWidths.bounded B w (a*m) e (fields e.1 e.2)
  exact RationalCheckedCorridorOracle.cuts_paid_for_width A w a m (oracle n B q (5*a)) sizes
    (paid n A w parsed)

end DirectedFlowCutGap.RationalCheckedCorridorOracleWire
