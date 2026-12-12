import DirectedFlowCutGap.CheckedPrunedHistory

/-! Use the zero-excluding plan for selection and validation in the actual
trial. The price penalty prevents cutting a zero arc on every accepted step. -/
namespace DirectedFlowCutGap.MeasuredPrunedTrial

open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge allowedCorridorArcs)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open RationalTunableEdgeFamily (processed)
open MeasuredCheckedCorridor (step rounds query processed_stored)
open MeasuredBinaryCorridorTrial (history)
open MeasuredAutomaticSearch (propose)
open MeasuredZeroPricePlan (plan plan_value plan_paid)
open CheckedPricePruning (zeros)
open CheckedPrunedHistory (history_eq)
open RationalPositiveArcEdgeFamily (positiveArcs)

variable {n input : ℕ}

def width (a m input : ℕ) : ℕ := RationalClippedInputWidths.width (a*m) input + 1

def searched (A : Adjacency n) (w : Weights n) (a m input : ℕ) :
    Option (List (Finset (Edge n))) × ℕ :=
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  let shared := plan B q (width a m input)
  let out := history (originalWeight B q) (n*(a*m)) (5*a) (rounds A w a m)
    (CheckedPrunedHistory.next B q (5*a) shared.1)
  let answer := out.1.1.map fun h =>
    h.cuts.map (· ∪ RationalQuadraticCorridorFamily.paidArcs A w a)
  (answer,shared.2+out.1.2+3+out.2)

theorem searched_eq (A : Adjacency n) (w : Weights n) (a m : ℕ)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) :
    (searched A w a m input).1 = (MeasuredAutomaticSearchTrial.searched A w a m).1 := by
  simp only [searched,MeasuredAutomaticSearchTrial.searched,width]
  rw [history_eq _ _ (processed_stored w (a*m) fit)]
  rfl

theorem searched_charge (A : Adjacency n) (w : Weights n) (a m : ℕ)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) :
    let B := corridorAdjacency A w a
    let q := processed (a*m) w
    let shared := plan B q (width a m input)
    let ref := MeasuredBinaryCorridorTrial.run A w a m (propose B shared.1)
    (searched A w a m input).2 + (MeasuredCorridorProposal.prepare B q).2 = ref.2 + shared.2 := by
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  have same : (plan B q (width a m input)).1.demands = (MeasuredCorridorProposal.prepare B q).1 := by
    unfold width
    rw [plan_value B q (processed_stored w (a*m) fit)]
    exact (StoredCorridorMaskedOracle.prepare_value B q _).1.trans
      (MeasuredCorridorProposal.prepare_value B q).symm
  simp only [searched,CheckedPrunedHistory.next,MeasuredBinaryCorridorTrial.run,
    MeasuredBinaryCorridorTrial.trial,B,q] at *
  rw [same]
  omega

def trial (A : Adjacency n) (w : Weights n) (m input a : ℕ) :
    Option (List (Finset (Edge n))) × ℕ :=
  if n-1 ≤ 5*a then AutomaticBinaryScan.trial A w m a else searched A w a m input

theorem trial_value (A : Adjacency n) (w : Weights n) (m a : ℕ)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) :
    (trial A w m input a).1 = (MeasuredAutomaticSearchTrial.trial A w m a).1 := by
  simp only [trial,MeasuredAutomaticSearchTrial.trial]
  split
  · rfl
  · exact searched_eq A w a m fit

def count (B : Adjacency n) (q : Weights n) : ℕ :=
  (allowedCorridorArcs B (demands B q) (zeros B q)).length

theorem count_support (B : Adjacency n) (q : Weights n) : count B q ≤ (positiveArcs B q).card := by
  let X := allowedCorridorArcs B (demands B q) (zeros B q)
  have distinct : X.Nodup := by
    unfold X allowedCorridorArcs
    exact ((RetainedTapeInput.allPairs_nodup n).filter _ |>.filter _).filter _
  change X.length ≤ _
  rw [← List.toFinset_card_of_nodup distinct]
  apply Finset.card_le_card
  intro e present
  have allowed := (List.mem_filter.mp (List.mem_filter.mp
    (List.mem_toFinset.mp present)).1).2
  have nonzero : originalWeight B q e ≠ 0 := by simpa [zeros] using allowed
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne zero_le (Ne.symm nonzero)⟩

def work (A : Adjacency n) (w : Weights n) (m a input : ℕ) : ℕ :=
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  let d := (demands B q).length
  let r := count B q
  if n-1 ≤ 5*a then MeasuredBinaryCorridorTrial.budget A w a m input (n*n)
  else MeasuredBinaryCorridorTrial.budget A w a m input
      (MeasuredAutomaticSearch.budget n (query A w a m input) d (2^(r+1))) +
    MeasuredZeroPricePlan.bound n (width a m input) d r

theorem trial_paid (A : Adjacency n) (w : Weights n) (m a : ℕ)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) :
    (trial A w m input a).2 ≤ work A w m a input := by
  simp only [trial,work]
  split
  · rename_i high
    apply MeasuredBinaryCorridorTrial.run_paid _ _ _ _ _ fit
    intro c _
    simp only [MeasuredCheckedFactorWire.safe,high,ite_true,le_refl]
  · let B := corridorAdjacency A w a
    let q := processed (a*m) w
    let cap := MeasuredAutomaticSearch.budget n (query A w a m input) (demands B q).length
      (2^(count B q+1))
    have ready := processed_stored w (a*m) fit
    have counted := MeasuredBinaryCorridorTrial.run_paid (cap := cap) A w a m
      (propose B (plan B q (width a m input)).1) fit (by
        intro c fields
        unfold width
        rw [plan_value B q ready]
        exact MeasuredPrunedProposal.propose_paid B q (zeros B q) fields)
    have setup := plan_paid B q ready
    exact (Nat.le_add_right _ _).trans ((searched_charge A w a m fit).le.trans
      (Nat.add_le_add counted setup))

end DirectedFlowCutGap.MeasuredPrunedTrial
