import DirectedFlowCutGap.AddressedQuadraticGraphSearch
import DirectedFlowCutGap.MeasuredRescaleWire

/-! Decode the literal graph frame and run the charged optimized guard
with a supplied binary factor and multiplier. -/
namespace DirectedFlowCutGap.AddressedQuadraticGuardWire

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (arcSet)
open ExactFlowCutGap (efg)

def width (source factor multiplier : Bits) : ℕ :=
  max source.length (max factor.length multiplier.length)

private theorem weights_fit {source factor multiplier : Bits} {n : ℕ}
    {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (s t : Fin n) :
    StoredBounded w[s.val][t.val] (width source factor multiplier) :=
  BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields parsed).2 s t) (le_max_left _ _)

private theorem dimension_fit {source factor multiplier : Bits} {n : ℕ}
    {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) :
    n.size ≤ width source factor multiplier :=
  ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (MeasuredRescaleWire.unpack_fields parsed).1).trans
    (le_max_left _ _)

private abbrev Guard :=
  ∀ {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor multiplier : Bits),
    (∀ s t : Fin n, StoredBounded w[s.val][t.val] width) → Bool × ℕ

private def runWith (guard : Guard) (source factor multiplier : Bits) : Option Bool × ℕ :=
  let read := MeasuredRescaleWire.unpackPaid source
  match parsed : read.1 with
  | none => (none,read.2+3)
  | some ⟨_n,(A,w)⟩ =>
      let exact := (MeasuredRescaleWire.unpackPaid_value source).symm.trans parsed
      let checked := guard A w factor multiplier
        (width := width source factor multiplier) (weights_fit exact)
      (some checked.1,read.2+checked.2+4)

def run (source factor multiplier : Bits) : Option Bool × ℕ :=
  runWith AddressedQuadraticGraphSearch.run source factor multiplier

def runReflexive (source factor multiplier : Bits) : Option Bool × ℕ :=
  runWith AddressedQuadraticGraphSearch.runReflexive source factor multiplier

theorem runReflexive_value (source factor multiplier : Bits) :
    (runReflexive source factor multiplier).1 = (run source factor multiplier).1 := by
  unfold runReflexive run runWith
  dsimp only
  split
  · rfl
  · rename_i n A w parsed
    have known := (MeasuredRescaleWire.unpackPaid_value source).symm.trans parsed
    exact congrArg some (AddressedQuadraticGraphSearch.runReflexive_value A w factor multiplier
      (width := width source factor multiplier) (weights_fit known) (dimension_fit known))

theorem run_refines (source factor multiplier : Bits) :
    (run source factor multiplier).1 = (MeasuredRescaleWire.unpack source).map
      (fun ⟨_,(A,w)⟩ => RationalOptimalPositiveSupport.check A w (value factor) (value multiplier)) := by
  unfold run runWith
  dsimp only
  split
  · rename_i refused
    rw [(MeasuredRescaleWire.unpackPaid_value source).symm.trans refused]
    rfl
  · rename_i n A w parsed
    have known := (MeasuredRescaleWire.unpackPaid_value source).symm.trans parsed
    rw [known]
    exact congrArg some (AddressedQuadraticGraphSearch.run_refines A w factor multiplier
      (width := width source factor multiplier) (weights_fit known) (dimension_fit known))

theorem accepts_clipped {source factor multiplier : Bits}
    (accepted : (run source factor multiplier).1 = some true) :
    ∃ (n : ℕ) (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ ∧
        RationalQuadraticCorridorGuard.clippedGuard A w (value factor) (value multiplier) = true := by
  rw [run_refines] at accepted
  obtain ⟨⟨n,A,w⟩,parsed,checked⟩ := Option.map_eq_some_iff.mp accepted
  exact ⟨n,A,w,parsed,RationalOptimalPositiveSupport.guard_of_check A w _ _ checked⟩

theorem accepted_family_agrees {source factor multiplier : Bits}
    (accepted : (run source factor multiplier).1 = some true)
    (exactFactor : ∀ (n : ℕ) (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
        value factor = RationalUniversalEdgeFactor.compute n (RationalEdgeDecomposition.originalTotal A w)) :
    ∃ family : RationalQuadraticCorridorWire.Outcome,
      RationalOptimalPositiveSupport.run source (value multiplier) = some family ∧
        RationalQuadraticCorridorWire.runClipped source (value multiplier) = some family := by
  rw [run_refines] at accepted
  obtain ⟨⟨n,A,w⟩,parsed,checked⟩ := Option.map_eq_some_iff.mp accepted
  let family : RationalQuadraticCorridorWire.Outcome :=
    ⟨n,(value factor,RationalQuadraticCorridorFamily.cuts A w (value factor) (value multiplier))⟩
  change RationalOptimalPositiveSupport.check A w (value factor) (value multiplier) = true at checked
  have returned : RationalOptimalPositiveSupport.run source (value multiplier) = some family := by
    unfold RationalOptimalPositiveSupport.run
    rw [parsed]
    let computed := RationalUniversalEdgeFactor.compute n (RationalEdgeDecomposition.originalTotal A w)
    change (if RationalOptimalPositiveSupport.check A w computed (value multiplier) then
      some (⟨n,(computed,RationalQuadraticCorridorFamily.cuts A w computed (value multiplier))⟩ :
        RationalQuadraticCorridorWire.Outcome) else none) = some family
    rw [show computed = value factor from (exactFactor n A w parsed).symm,ite_eq_left checked]
  exact ⟨family,returned,RationalOptimalPositiveSupport.run_agrees returned⟩

theorem accepted_family_of_upper {source factor multiplier : Bits}
    (accepted : (runReflexive source factor multiplier).1 = some true)
    (upper : ∀ (n : ℕ) (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
      efg n (totalEdgeWeight (graph A) (weights w)) ≤ value factor ∧ value factor ≤ n) :
    ∃ (n : ℕ) (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ ∧
      let a := value factor
      let m := value multiplier
      let L := RationalQuadraticCorridorFamily.cuts A w a m
      RationalQuadraticCorridorFamily.runClipped A w a m = some L ∧
      0 < L.length ∧
      L.length ≤ 2*(n*m)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*m)) (RationalEdgeDecomposition.originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, RationalEdgeDecomposition.Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  rw [runReflexive_value,run_refines] at accepted
  obtain ⟨⟨n,A,w⟩,parsed,checked⟩ := Option.map_eq_some_iff.mp accepted
  change RationalOptimalPositiveSupport.check A w (value factor) (value multiplier) = true at checked
  have checks := checked
  rw [RationalOptimalPositiveSupport.check,Bool.and_eq_true,decide_eq_true_eq] at checks
  obtain ⟨vertices,aPos,mPos,_,unit⟩ := checks.1
  have clipped := RationalOptimalPositiveSupport.guard_of_check A w _ _ checked
  have ⟨lower,bounded⟩ := upper n A w parsed
  exact ⟨n,A,w,parsed,RationalQuadraticCorridorFamily.runClipped_accepts_at_factor aPos mPos A w unit clipped,
    RationalQuadraticCorridorFamily.clipped_cuts_spec_of_upper vertices mPos A w unit lower bounded clipped⟩

private def budgetWith (guardBudget : ℕ → ℕ → ℕ → ℕ) (source factor multiplier : Bits) : ℕ :=
  let parsed := MeasuredRescaleWire.unpack source
  let preparation := MeasuredRescaleWire.unpackBudget (parsed.map Sigma.fst |>.getD 0) source.length
  let check := (parsed.map fun ⟨n,(A,_)⟩ =>
    guardBudget n (arcSet A).card (width source factor multiplier)).getD 0
  preparation+check+4

def budget (source factor multiplier : Bits) : ℕ :=
  budgetWith AddressedQuadraticGraphSearch.budget source factor multiplier

def reflexiveBudget (source factor multiplier : Bits) : ℕ :=
  budgetWith AddressedQuadraticGraphSearch.reflexiveBudget source factor multiplier

private theorem runWith_paid (guard : Guard) (guardBudget : ℕ → ℕ → ℕ → ℕ)
    (guard_paid : ∀ {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor multiplier : Bits)
      (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width),
      n.size ≤ width → factor.length ≤ width → multiplier.length ≤ width →
      (guard A w factor multiplier fits).2 ≤ guardBudget n (arcSet A).card width)
    (source factor multiplier : Bits) :
    (runWith guard source factor multiplier).2 ≤ budgetWith guardBudget source factor multiplier := by
  have readPaid := MeasuredRescaleWire.unpackPaid_paid source
  unfold runWith
  dsimp only
  split
  · rename_i refused
    rw [refused] at readPaid
    have known := (MeasuredRescaleWire.unpackPaid_value source).symm.trans refused
    have cap : budgetWith guardBudget source factor multiplier = MeasuredRescaleWire.unpackBudget 0 source.length+4 := by
      simp [budgetWith,known]
    rw [cap]
    simp only [Option.map_none,Option.getD_none] at readPaid
    omega
  · rename_i n A w parsed
    rw [parsed] at readPaid
    have known := (MeasuredRescaleWire.unpackPaid_value source).symm.trans parsed
    have cap : budgetWith guardBudget source factor multiplier = MeasuredRescaleWire.unpackBudget n source.length+
        guardBudget n (arcSet A).card (width source factor multiplier)+4 := by
      simp [budgetWith,known]
    rw [cap]
    simp only [Option.map_some,Option.getD_some] at readPaid
    have guardPaid := guard_paid A w factor multiplier
      (width := width source factor multiplier) (weights_fit known) (dimension_fit known)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    dsimp only
    omega

theorem run_paid (source factor multiplier : Bits) :
    (run source factor multiplier).2 ≤ budget source factor multiplier :=
  runWith_paid AddressedQuadraticGraphSearch.run AddressedQuadraticGraphSearch.budget
    AddressedQuadraticGraphSearch.run_paid source factor multiplier

theorem runReflexive_paid (source factor multiplier : Bits) :
    (runReflexive source factor multiplier).2 ≤ reflexiveBudget source factor multiplier :=
  runWith_paid AddressedQuadraticGraphSearch.runReflexive AddressedQuadraticGraphSearch.reflexiveBudget
    AddressedQuadraticGraphSearch.runReflexive_paid source factor multiplier

end DirectedFlowCutGap.AddressedQuadraticGuardWire
