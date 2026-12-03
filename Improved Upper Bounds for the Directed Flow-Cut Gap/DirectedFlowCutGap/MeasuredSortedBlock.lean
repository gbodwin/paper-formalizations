import DirectedFlowCutGap.MeasuredSortedQuota
import DirectedFlowCutGap.LabelledLocalSpan
import DirectedFlowCutGap.MeasuredSurplusWithGuard

/-! Use the measured sorted test to prepare the existing original-weight
quota list for a single certified label block. -/
namespace DirectedFlowCutGap.MeasuredSortedBlock

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open LabelledSurplusDraw (block)
open LabelledLocalSpan (members)

def prepare {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (owner : Fin k) (positive : 1 ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (List (Finset (Edge n))) × Nat :=
  let restricted := RefinedSurplusBlocks.restrict A (block A label owner)
  let span := (members label owner).card
  let computed := MeasuredSurplusWithGuard.prepareWith restricted w
    (fun _ _ _ => MeasuredSortedQuota.run restricted w span positive fits)
  (computed.1, computed.2 + 20*n*n+24*n+12)

def budget (n width : Nat) : Nat :=
  MeasuredSurplusWithGuard.budgetWith n width (MeasuredSortedQuota.budget n width) +
    20*n*n+24*n+12

theorem prepare_spec {n k width : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (owner : Fin k) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let B := RefinedSurplusBlocks.restrict A (block A label owner)
    let span := (members label owner).card
    (prepare A w label owner positive fits).1 =
        (if SortedSurplusGuard.admits B w span then some (NormalizedSurplusQuota.cuts B w) else none) ∧
      (prepare A w label owner positive fits).2 ≤ budget n width := by
  let B := RefinedSurplusBlocks.restrict A (block A label owner)
  let span := (members label owner).card
  have bounded : span ≤ n := by
    simpa only [span, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.subset_univ (members label owner)))
  let guard := fun (_ _ : BinaryArithmetic.Bits) (_ : BinaryRational.Fraction) =>
    MeasuredSortedQuota.run B w span positive fits
  have checked := MeasuredSortedQuota.run_spec B w span bounded positive dimension fits
  have horizon (accept : SortedSurplusGuard.admits B w span) :
      (NormalizedSurplusQuota.cuts B w).length ≤ 2*n := by
    obtain ⟨t, ceiling⟩ := (SortedSurplusGuard.admits_iff B w span).mp accept
    exact (LabelledLocalSpan.block_cuts A w label owner t ceiling).2.1
  have prepared := MeasuredSurplusWithGuard.prepareWith_spec B w guard
    (SortedSurplusGuard.admits B w span) (MeasuredSortedQuota.budget n width)
    positive dimension fits checked horizon
  exact ⟨prepared.1, by
    change (MeasuredSurplusWithGuard.prepareWith B w guard).2+20*n*n+24*n+12 ≤ budget n width
    unfold budget
    have paid := prepared.2
    omega⟩

end DirectedFlowCutGap.MeasuredSortedBlock
