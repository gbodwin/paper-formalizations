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

private def respond {n m : ℕ} (A : Adjacency n) (w : Weights n) (coordinates : Vector (Edge n) m)
    (cuts : List (Mask n)) (word : Bits) : Reply :=
  let trial := MeasuredRawFactorTrial.trial A w coordinates cuts word
  ⟨trial.1,trial.2,0⟩

private def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) : (Bits → Reply) × ℕ :=
  let indexed := MeasuredFallbackCoordinates.build A w flags exactFlags
  (respond A w indexed.1 cuts,indexed.2)

private theorem prepare_decides {n : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) (word : Bits) :
    ((prepare A w flags exactFlags cuts).1 word).accepted =
      ((prepareIndexedCoordinates A w flags exactFlags cuts).1 (value word)).1 :=
  MeasuredRawFactorTrial.trial_value A w (MeasuredFallbackCoordinates.build A w flags exactFlags).1 cuts word

private theorem prepare_free {n : ℕ} (A : Adjacency n) (w : Weights n) (flags : Adjacency n)
    (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0))
    (cuts : List (Mask n)) (word : Bits) :
    ((prepare A w flags exactFlags cuts).1 word).controlWork = 0 := rfl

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

def runWithFlags {n : ℕ} (A : Adjacency n) (w : Weights n) (support : MeasuredFallbackCheckedSupport.Data n)
    (flags : Adjacency n) (exactFlags : ∀ s t : Fin n, flags[s.val][t.val] = decide (originalWeight A w (s,t)=0)) :
    Result :=
  let bits := MeasuredFallbackCheckedSupport.cap support
  let limit := DirectNaturalView.decode bits.1
  runPreparedWithSearch A w support.zero limit.1 (support.work+bits.2+limit.2)
    (prepare A w flags exactFlags) search

def run {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  runWithFlags A w stored.1 stored.2 (MeasuredFallbackCheckedSupport.flags_value A w)

theorem run_shape {n : ℕ} (A : Adjacency n) (w : Weights n) :
    ((run A w).factor,(run A w).calls) = ((runWithBinarySearch A w).factor,(runWithBinarySearch A w).calls) := by
  simp only [run,runWithFlags,runWithBinarySearch,runWithBinarySearchFlags,runWithSearchFlags,runPreparedWithSearch]
  split
  · rfl
  · rename_i nonzero
    split
    · rfl
    · split
      · rfl
      · exact search_shape _ _ (Nat.pos_of_ne_zero nonzero) (prepare_decides A w _ _ _)

theorem run_factor_exact {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).factor = RationalInstanceEdgeFactor.least A w :=
  calc
    _ = (runWithBinarySearch A w).factor := congrArg Prod.fst (run_shape A w)
    _ = (MeasuredFallbackFactorSearch.runWithIndexedCoordinates A w).factor :=
      congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithBinarySearch_shape A w)
    _ = (MeasuredFallbackFactorSearch.runWithCoordinates A w).factor :=
      congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithIndexedCoordinates_decisions A w)
    _ = (MeasuredFallbackFactorSearch.runChecked A w).factor :=
      congrArg Prod.fst (MeasuredFallbackFactorSearch.runWithCoordinates_shape A w)
    _ = _ := MeasuredFallbackFactorSearch.runChecked_factor_exact A w

theorem run_setup_paid {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (run A w).setup ≤ (runWithBinarySearch A w).setup+searchBudget n := by
  simp only [run,runWithFlags,runWithBinarySearch,runWithBinarySearchFlags,runWithSearchFlags,runPreparedWithSearch]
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
        have paid := search_setup_paid (prepare A w stored.2 _ cuts).1 (Nat.pos_of_ne_zero nonzero)
          (MeasuredFallbackFactorSearch.checkedCapWidth A w)
          (prepare_free A w stored.2 (MeasuredFallbackCheckedSupport.flags_value A w) cuts)
        dsimp only [stored,cuts] at paid
        simp only [prepare,prepareIndexedCoordinates] at paid ⊢
        omega

def trialBudget {n : ℕ} (A : Adjacency n) (w : Weights n) (width : ℕ) : ℕ :=
  let cuts := RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w
  ((endpointCap A w).log2+1)*(perTrialBudget (supportDimension A w) cuts.length width+
    MeasuredFallbackCoordinateReads.budget (supportDimension A w) (n*n))

theorem run_trial_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (factorFit : (endpointCap A w).size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (run A w).trialWork ≤ trialBudget A w width := by
  let stored := MeasuredFallbackCheckedSupport.buildWithFlags A w
  let coordinates := (MeasuredFallbackCoordinates.build A w stored.2
    (MeasuredFallbackCheckedSupport.flags_value A w)).1
  have indexFit : (supportDimension A w).size ≤ n*n :=
    (Nat.size_le.mpr (supportDimension A w).lt_two_pow_self).trans
      (MeasuredFallbackFactorSearch.coordinateCount_le A w)
  have capValue : value (MeasuredFallbackCheckedSupport.cap (MeasuredFallbackCheckedSupport.buildWithFlags A w).1).1 =
      endpointCap A w := MeasuredFallbackCheckedSupport.cap_value A w
  simp only [run,runWithFlags,runPreparedWithSearch,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,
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
        let reply := (prepare A w stored.2 (MeasuredFallbackCheckedSupport.flags_value A w) cuts).1
        have paid := search_trial_paid reply accept
          (perTrialBudget (supportDimension A w) cuts.length width+
            MeasuredFallbackCoordinateReads.budget (supportDimension A w) (n*n))
          (Nat.pos_of_ne_zero nonzero) (prepare_decides A w _ _ cuts)
          (fun word wordFit => MeasuredRawFactorTrial.trial_paid A w coordinates cuts word
            positive (wordFit.trans factorFit) indexFit fit)
        change (search reply (endpointCap A w)).trialWork ≤ trialBudget A w width
        simpa only [trialBudget,count] using paid

end DirectedFlowCutGap.MeasuredRawFactorSearch
