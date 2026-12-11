import DirectedFlowCutGap.AddressedBisectionScheduler
import DirectedFlowCutGap.MeasuredRawFactorTrial

/-! Use the emitted midpoint word directly in the stored rational rows.
The addressed loop decodes only its final lower endpoint. -/
namespace DirectedFlowCutGap.MeasuredRawFactorSearch

open AddressedBisectionScheduler (Reply searchResponding searchBudget)
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open MeasuredFactorBisectionControl (Run)
open MeasuredFallbackFactorSearch (Result runPreparedWithSearch prepareIndexedCoordinates
  runWithBinarySearch runWithBinarySearchFlags runWithSearchFlags perTrialBudget)
open RationalEdgeDecomposition (originalWeight)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalInstanceEdgeFactor (bisectCounted endpointCap supportDimension)
open StoredCorridorCutMask (Mask)
set_option maxRecDepth 4096
attribute [local irreducible] searchResponding

/-- A stored-row oracle with exact reference decisions and a measured
trial allowance. Its implementation chooses whether to restore a point. -/
structure Oracle where
  trial {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
      (cuts : List (Mask n)) (word : Bits) : Bool × ℕ
  budget : ℕ → ℕ → ℕ → ℕ
  budget_le : ∀ coordinates cuts width,
    budget coordinates cuts width ≤ perTrialBudget coordinates cuts width
  value : ∀ {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
      (cuts : List (Mask n)) (word : Bits),
    (trial A w coordinates cuts word).1 =
      (MeasuredBinaryElimination.solve m
        (MeasuredFallbackCoordinateReads.build A w coordinates cuts (value word)).rows).1.isNone
  paid : ∀ {n m width indexWidth : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
      (cuts : List (Mask n)) (word : Bits),
    1 ≤ width → word.length ≤ width → m.size ≤ indexWidth →
    (∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) →
      (trial A w coordinates cuts word).2 ≤ budget m cuts.length width+
        MeasuredFallbackCoordinateReads.budget m indexWidth

def reconstructing : Oracle where
  trial := MeasuredRawFactorTrial.trial
  budget := perTrialBudget
  budget_le := fun _ _ _ => Nat.le_refl _
  value := MeasuredRawFactorTrial.trial_value
  paid := MeasuredRawFactorTrial.trial_paid

def decisionOnly : Oracle where
  trial := MeasuredRawFactorTrial.decisionTrial
  budget := MeasuredRawFactorTrial.decisionBudget
  budget_le := MeasuredRawFactorTrial.decisionBudget_le
  value := fun A w coordinates cuts word =>
    (MeasuredRawFactorTrial.decisionTrial_value A w coordinates cuts word).trans
      (MeasuredRawFactorTrial.trial_value A w coordinates cuts word)
  paid := MeasuredRawFactorTrial.decisionTrial_paid

private def respond (oracle : Oracle) {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Reply :=
  let trial := oracle.trial A w coordinates cuts word
  ⟨trial.1,trial.2,0⟩

private def prepare (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) : (Bits → Reply) × ℕ :=
  let indexed := MeasuredFallbackCoordinates.build A w flags exactFlags
  (respond oracle A w indexed.1 cuts,indexed.2)

private theorem prepare_decides (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) (word : Bits) :
    ((prepare oracle A w flags exactFlags cuts).1 word).accepted =
      ((prepareIndexedCoordinates A w flags exactFlags cuts).1 (value word)).1 :=
  oracle.value A w (MeasuredFallbackCoordinates.build A w flags exactFlags).1 cuts word

private theorem prepare_free (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) (word : Bits) :
    ((prepare oracle A w flags exactFlags cuts).1 word).controlWork = 0 := rfl

private def search (reply : Bits → Reply) (hi : ℕ) : Run :=
  match searchResponding reply hi with
  | some result => result
  | none => ⟨0,0,0,0⟩

attribute [local irreducible] search MeasuredFactorBisectionControl.search

private theorem search_shape (reply : Bits → Reply) (accept : ℕ → Bool × ℕ) {hi : ℕ}
    (positive : 0 < hi) (agrees : ∀ word, (reply word).accepted = (accept (value word)).1) :
    let result := search reply hi
    let prior := MeasuredFactorBisectionControl.search accept hi
    (result.factor,result.trials) = (prior.factor,prior.trials) := by
  obtain ⟨result,reached,decision,_⟩ :=
    AddressedBisectionScheduler.searchResponding_value reply accept (fun _ _ => True)
      trivial (fun _ _ => trivial) positive (fun word _ => ⟨agrees word,trivial⟩)
  have prior := congrArg (fun counts : ℕ × ℕ × ℕ => (counts.1,counts.2.1))
    (MeasuredFactorBisectionControl.search_value accept positive)
  simpa only [search,reached] using decision.trans prior.symm

private theorem search_setup_paid (reply : Bits → Reply) {hi width : ℕ}
    (positive : 0 < hi) (fit : hi.size ≤ width) (free : ∀ word, (reply word).controlWork = 0) :
    (search reply hi).controlWork ≤ searchBudget width := by
  cases reached : searchResponding reply hi with
  | none => simp only [search,reached,Nat.zero_le]
  | some result =>
    have paid := AddressedBisectionScheduler.searchResponding_paid reply positive fit
      (fun word _ => by rw [free]; exact Nat.zero_le _) reached
    simpa only [search,reached] using paid

private theorem search_trial_paid (reply : Bits → Reply) (decides : ℕ → Bool) (cap : ℕ) {hi : ℕ}
    (positive : 0 < hi) (agrees : ∀ word, (reply word).accepted = decides (value word))
    (fee : ∀ word, word.length ≤ hi.size → (reply word).trialWork ≤ cap) :
    (search reply hi).trialWork ≤ (hi.log2+1)*cap := by
  let accept := fun k => (decides k,cap)
  obtain ⟨result,reached,_,paid⟩ :=
    AddressedBisectionScheduler.searchResponding_value reply accept (· ≤ ·)
      (Nat.le_refl 0) (fun first rest => Nat.add_le_add first rest) positive
      (fun word fits => ⟨agrees word,fee word fits⟩)
  have reference := RationalInstanceEdgeFactor.bisectCounted_paidWithin accept cap hi
    (hi.log2+1) 1 hi (Nat.le_refl hi) (fun _ _ => Nat.le_refl cap)
  simpa only [search,reached] using paid.trans reference

def runWithOracleFlags (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) (support : MeasuredFallbackCheckedSupport.Data n)
    (flags : Adjacency n) (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) :
    Result :=
  let bits := MeasuredFallbackCheckedSupport.cap support
  let limit := DirectNaturalView.decode bits.1
  runPreparedWithSearch A w support.zero limit.1 (support.work+bits.2+limit.2)
    (prepare oracle A w flags exactFlags) search

def runWithOracle (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithOracleFlags oracle A w stored.1 stored.2 (MeasuredFallbackCheckedSupport.flags_value A w)

theorem runWithOracle_shape (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    ((runWithOracle oracle A w).factor,(runWithOracle oracle A w).calls) = ((runWithBinarySearch A w).factor,(runWithBinarySearch A w).calls) := by
  simp only [runWithOracle,runWithOracleFlags,runWithBinarySearch,runWithBinarySearchFlags,runWithSearchFlags,MeasuredFallbackFactorSearch.runPreparedWithSearch_eq]
  split
  · rfl
  · rename_i nonzero
    split
    · rfl
    · split
      · rfl
      · exact search_shape _ _ (Nat.pos_of_ne_zero nonzero) (prepare_decides oracle A w _ _ _)

theorem runWithOracle_factor_exact (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (runWithOracle oracle A w).factor = RationalInstanceEdgeFactor.least A w :=
  calc
    _ = (runWithBinarySearch A w).factor := congrArg Prod.fst (runWithOracle_shape oracle A w)
    _ = (MeasuredFallbackFactorSearch.runWithIndexedCoordinates A w).factor :=
      congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithBinarySearch_shape A w)
    _ = (MeasuredFallbackFactorSearch.runWithCoordinates A w).factor :=
      congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithIndexedCoordinates_decisions A w)
    _ = (MeasuredFallbackFactorSearch.runChecked A w).factor :=
      congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithCoordinates_shape A w)
    _ = _ := MeasuredFallbackFactorSearch.runChecked_factor_exact A w

theorem runWithOracle_setup_paid (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (runWithOracle oracle A w).setup ≤ (runWithBinarySearch A w).setup+searchBudget n := by
  simp only [runWithOracle,runWithOracleFlags,runWithBinarySearch,runWithBinarySearchFlags,runWithSearchFlags,MeasuredFallbackFactorSearch.runPreparedWithSearch_eq]
  split
  · exact Nat.le_add_right ..
  · rename_i nonzero
    split
    · exact Nat.le_add_right ..
    · split
      · exact Nat.le_add_right ..
      · let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
        let cuts := (MeasuredFallbackCutEnumeration.buildPreparedMasks A
          (ChargedEdgeThresholdDemands.demands A w).1 stored.1.zero).1
        have paid := search_setup_paid (prepare oracle A w stored.2 _ cuts).1 (Nat.pos_of_ne_zero nonzero)
          (MeasuredFallbackFactorSearch.checkedCapWidth A w)
          (prepare_free oracle A w stored.2 (MeasuredFallbackCheckedSupport.flags_value A w) cuts)
        dsimp only [stored,cuts] at paid
        simp only [prepare,prepareIndexedCoordinates] at paid ⊢
        omega

def oracleTrialBudget (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  let cuts := RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w
  ((endpointCap A w).log2+1)*(oracle.budget (supportDimension A w) cuts.length width+
    MeasuredFallbackCoordinateReads.budget (supportDimension A w) (n*n))

theorem runWithOracle_trial_paid (oracle : Oracle) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (factorFit : (endpointCap A w).size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runWithOracle oracle A w).trialWork ≤ oracleTrialBudget oracle A w width := by
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  let coordinates := (MeasuredFallbackCoordinates.build A w stored.2
    (MeasuredFallbackCheckedSupport.flags_value A w)).1
  have indexFit : (supportDimension A w).size ≤ n*n :=
    (Nat.size_le.mpr (supportDimension A w).lt_two_pow_self).trans
      (MeasuredFallbackFactorSearch.coordinateCount_le A w)
  have capValue : value (MeasuredFallbackCheckedSupport.cap (MeasuredFallbackCheckedSupport.buildWithFlags A w).1).1 =
      endpointCap A w := MeasuredFallbackCheckedSupport.cap_value A w
  simp only [runWithOracle,runWithOracleFlags,MeasuredFallbackFactorSearch.runPreparedWithSearch_eq,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,
    capValue]
  split
  · exact Nat.zero_le _
  · rename_i nonzero
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · let cuts := (MeasuredFallbackCutEnumeration.buildPreparedMasks A
          (ChargedEdgeThresholdDemands.demands A w).1 stored.1.zero).1
        have count : cuts.length = (RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w).length := by
          have same := congrArg List.length (MeasuredFallbackCutEnumeration.buildPreparedMasks_value A w
            stored.1.zero ((MeasuredFallbackCheckedSupport.build_zero A w).trans (MeasuredFallbackSupport.build_zero A w)))
          simpa only [cuts,ChargedEdgeThresholdDemands.demands_value,List.length_map] using same
        let accept := fun k => ((prepareIndexedCoordinates A w stored.2
          (MeasuredFallbackCheckedSupport.flags_value A w) cuts).1 k).1
        let reply := (prepare oracle A w stored.2 (MeasuredFallbackCheckedSupport.flags_value A w) cuts).1
        have paid := search_trial_paid reply accept
          (oracle.budget (supportDimension A w) cuts.length width+
            MeasuredFallbackCoordinateReads.budget (supportDimension A w) (n*n))
          (Nat.pos_of_ne_zero nonzero) (prepare_decides oracle A w _ _ cuts)
          (fun word wordFit => oracle.paid A w coordinates cuts word
            positive (wordFit.trans factorFit) indexFit fit)
        change (search reply (endpointCap A w)).trialWork ≤ oracleTrialBudget oracle A w width
        simpa only [oracleTrialBudget,count] using paid

abbrev run := @runWithOracle reconstructing

abbrev runWithFlags := @runWithOracleFlags reconstructing

abbrev run_shape := @runWithOracle_shape reconstructing

abbrev run_factor_exact := @runWithOracle_factor_exact reconstructing

abbrev run_setup_paid := @runWithOracle_setup_paid reconstructing

abbrev trialBudget := @oracleTrialBudget reconstructing

abbrev run_trial_paid := @runWithOracle_trial_paid reconstructing

theorem oracleTrialBudget_le (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) :
    oracleTrialBudget oracle A w width ≤ trialBudget A w width :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (oracle.budget_le _ _ _) _)

private def searchStored (reply : Bits → Reply) (upper : Bits) : Run :=
  match AddressedBisectionScheduler.searchCanonicalWords reply upper with
  | some result => result
  | none => ⟨0,0,0,0⟩

attribute [local irreducible] searchStored AddressedBisectionScheduler.searchCanonicalWords

private theorem total_refines (extra : ℕ) {raw numeric : Option Run}
    (linked : Option.Rel (fun a b : Run =>
      (a.factor,a.trials,a.trialWork) = (b.factor,b.trials,b.trialWork) ∧
        a.controlWork ≤ b.controlWork+extra) raw numeric) :
    let a := match raw with | some result => result | none => ⟨0,0,0,0⟩
    let b := match numeric with | some result => result | none => ⟨0,0,0,0⟩
    (a.factor,a.trials,a.trialWork) = (b.factor,b.trials,b.trialWork) ∧
      a.controlWork ≤ b.controlWork+extra := by
  cases linked with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some same => exact same

private theorem searchStored_refines (reply : Bits → Reply) {upper : Bits} (normal : BinaryArithmetic.Normal upper) :
    let raw := searchStored reply upper
    let numeric := search reply (value upper)
    (raw.factor,raw.trials,raw.trialWork) = (numeric.factor,numeric.trials,numeric.trialWork) ∧
      raw.controlWork ≤ numeric.controlWork := by
  have compared := AddressedBisectionScheduler.searchCanonicalWords_refines reply normal
  have related := total_refines 0 (by simpa only [Nat.add_zero] using compared)
  unfold searchStored search
  simpa only [Nat.add_zero] using related

private def smallCap (word : Bits) : Bool :=
  word.isEmpty || word == [true] || word == [false,true]

private theorem smallCap_value {word : Bits} (normal : BinaryArithmetic.Normal word) :
    smallCap word = true ↔ value word ≤ 2 := by
  constructor
  · intro checked
    simp only [smallCap,Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq] at checked
    rcases checked with (rfl | rfl) | rfl <;> decide
  · intro bounded
    have cases : value word = 0 ∨ value word = 1 ∨ value word = 2 := by omega
    rcases cases with h | h | h <;> rw [← BinaryArithmetic.normal_bits normal,h] <;> decide

private theorem cap_checks (word : Bits) :
    let canonical := MachineNaturalTrim.runWord word
    BinaryArithmetic.Normal canonical.1 ∧ value canonical.1 = value word ∧
      (canonical.1.isEmpty = true ↔ value word = 0) ∧ (smallCap canonical.1 = true ↔ value word ≤ 2) := by
  have shape := MachineNaturalTrim.runWord_spec word
  have normal : BinaryArithmetic.Normal (MachineNaturalTrim.runWord word).1 := shape.1.symm ▸ (BinaryArithmetic.trim_spec word).1
  have exactValue : value (MachineNaturalTrim.runWord word).1 = value word :=
    (congrArg value shape.1).trans (BinaryArithmetic.trim_spec word).2.1
  refine ⟨normal,exactValue,?_,?_⟩
  · rw [List.isEmpty_iff,← exactValue]
    exact (BinaryArithmetic.normal_zero normal).symm
  · rw [← exactValue]
    exact smallCap_value normal

def runWithStoredCapFlags (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n)
    (support : MeasuredFallbackCheckedSupport.Data n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) : Result :=
  let stored := MeasuredFallbackCheckedSupport.cap support
  let canonical := MachineNaturalTrim.runWord stored.1
  MeasuredFallbackFactorSearch.runPreparedWithTests A w support.zero (support.work+stored.2+canonical.2)
    (canonical.1.isEmpty,4) (fun _ => (smallCap canonical.1,8))
    (prepare oracle A w flags exactFlags) (fun reply => searchStored reply canonical.1)

def runWithStoredCap (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  let support := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithStoredCapFlags oracle A w support.1 support.2 (MeasuredFallbackCheckedSupport.flags_value A w)

theorem runWithStoredCap_shape (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let raw := runWithStoredCap oracle A w
    let numeric := runWithOracle oracle A w
    (raw.factor,raw.calls,raw.trialWork) = (numeric.factor,numeric.calls,numeric.trialWork) := by
  obtain ⟨normal,exactValue,isZero,isSmall⟩ :=
    cap_checks (MeasuredFallbackCheckedSupport.cap (MeasuredFallbackCheckedSupport.buildWithFlags A w).1).1
  simp only [runWithStoredCap,runWithStoredCapFlags,runWithOracle,runWithOracleFlags,
    MeasuredFallbackFactorSearch.runPreparedWithTests,MeasuredFallbackFactorSearch.runPreparedWithSearch_eq,
    DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,isZero,isSmall]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · have result := fun reply => (searchStored_refines reply normal).1
        rw [exactValue] at result
        exact result _

theorem runWithStoredCap_factor_exact (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (runWithStoredCap oracle A w).factor = RationalInstanceEdgeFactor.least A w :=
  (congrArg Prod.fst (runWithStoredCap_shape oracle A w)).trans (runWithOracle_factor_exact oracle A w)

theorem runWithStoredCap_trial_paid (oracle : Oracle) {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (factorFit : (endpointCap A w).size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runWithStoredCap oracle A w).trialWork ≤ oracleTrialBudget oracle A w width := by
  have same := congrArg (fun counts : ℕ × ℕ × ℕ => counts.2.2) (runWithStoredCap_shape oracle A w)
  exact same.le.trans (runWithOracle_trial_paid oracle A w positive factorFit fit)

def storedCapBudget (width : ℕ) : ℕ := MachineNaturalTrim.budget width+12

theorem storedCapBudget_mono {small large : ℕ} (fits : small ≤ large) :
    storedCapBudget small ≤ storedCapBudget large :=
  Nat.add_le_add_right (MachineNaturalTrim.budget_mono fits) 12

theorem runWithStoredCap_setup_paid (oracle : Oracle) {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (runWithStoredCap oracle A w).setup ≤ (runWithOracle oracle A w).setup+storedCapBudget n := by
  let support := MeasuredFallbackCheckedSupport.buildWithFlags A w
  let bits := (MeasuredFallbackCheckedSupport.cap support.1).1
  have width : bits.length ≤ n := (MeasuredFallbackEndpointMask.run_spec support.1.nonloops).2.1
  have prep := (MachineNaturalTrim.runWord_spec bits).2.trans (MachineNaturalTrim.budget_mono width)
  obtain ⟨normal,exactValue,isZero,isSmall⟩ := cap_checks bits
  dsimp only [bits,support] at prep exactValue isZero isSmall
  simp only [runWithStoredCap,runWithStoredCapFlags,runWithOracle,runWithOracleFlags,storedCapBudget,
    MeasuredFallbackFactorSearch.runPreparedWithTests,MeasuredFallbackFactorSearch.runPreparedWithSearch_eq,
    DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,isZero,isSmall]
  split <;> try dsimp only
  · omega
  · split <;> try dsimp only
    · omega
    · split <;> try dsimp only
      · omega
      · let cuts := (MeasuredFallbackCutEnumeration.buildPreparedMasks A
          (ChargedEdgeThresholdDemands.demands A w).1 support.1.zero).1
        let reply := (prepare oracle A w support.2 (MeasuredFallbackCheckedSupport.flags_value A w) cuts).1
        have work := (searchStored_refines reply normal).2
        dsimp only [reply,cuts,support,bits] at work
        rw [exactValue] at work
        omega

end DirectedFlowCutGap.MeasuredRawFactorSearch
