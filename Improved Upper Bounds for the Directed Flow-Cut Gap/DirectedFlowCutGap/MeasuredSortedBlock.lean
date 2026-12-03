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

private def prepareWith {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (owner : Fin k) (test : Adjacency n → Nat → Bool × Nat) :
    Option (List (Finset (Edge n))) × Nat :=
  let restricted := RefinedSurplusBlocks.restrict A (block A label owner)
  let span := (members label owner).card
  let computed := MeasuredSurplusWithGuard.prepareWith restricted w
    (fun _ _ _ => test restricted span)
  (computed.1, computed.2 + 20*n*n+24*n+12)

def prepare {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (owner : Fin k) (positive : 1 ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (List (Finset (Edge n))) × Nat :=
  prepareWith A w label owner (fun B span => MeasuredSortedQuota.run B w span positive fits)

def prepareBalanced {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (owner : Fin k) (positive : 1 ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (List (Finset (Edge n))) × Nat :=
  prepareWith A w label owner (fun B span => MeasuredSortedQuota.runBalanced B w span positive fits)

def prepareCheckedBalanced {n k width : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (owner : Fin k)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (List (Finset (Edge n))) × Nat :=
  prepareWith A w label owner (fun B span => MeasuredSortedQuota.runCheckedBalanced B w span fits)

def budget (n width : Nat) : Nat :=
  MeasuredSurplusWithGuard.budgetWith n width (MeasuredSortedQuota.budget n width) +
    20*n*n+24*n+12

private theorem prepareWith_spec {n k width : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (owner : Fin k) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (test : Adjacency n → Nat → Bool × Nat) (cap : Nat)
    (tested : ∀ B span, span ≤ n → ((test B span).1 = true ↔ SortedSurplusGuard.admits B w span) ∧
      (test B span).2 ≤ cap) :
    let B := RefinedSurplusBlocks.restrict A (block A label owner)
    let span := (members label owner).card
    (prepareWith A w label owner test).1 =
        (if SortedSurplusGuard.admits B w span then some (NormalizedSurplusQuota.cuts B w) else none) ∧
      (prepareWith A w label owner test).2 ≤ MeasuredSurplusWithGuard.budgetWith n width cap + 20*n*n+24*n+12 := by
  let B := RefinedSurplusBlocks.restrict A (block A label owner)
  let span := (members label owner).card
  have bounded : span ≤ n := by
    simpa only [span, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.subset_univ (members label owner)))
  let guard := fun (_ _ : BinaryArithmetic.Bits) (_ : BinaryRational.Fraction) =>
    test B span
  have checked := tested B span bounded
  have horizon (accept : SortedSurplusGuard.admits B w span) :
      (NormalizedSurplusQuota.cuts B w).length ≤ 2*n := by
    obtain ⟨t, ceiling⟩ := (SortedSurplusGuard.admits_iff B w span).mp accept
    exact (LabelledLocalSpan.block_cuts A w label owner t ceiling).2.1
  have prepared := MeasuredSurplusWithGuard.prepareWith_spec B w guard
    (SortedSurplusGuard.admits B w span) cap
    positive dimension fits checked horizon
  exact ⟨prepared.1, by
    change (MeasuredSurplusWithGuard.prepareWith B w guard).2+20*n*n+24*n+12 ≤ _
    have paid := prepared.2
    omega⟩

theorem prepare_spec {n k width : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (owner : Fin k) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let B := RefinedSurplusBlocks.restrict A (block A label owner)
    let span := (members label owner).card
    (prepare A w label owner positive fits).1 =
        (if SortedSurplusGuard.admits B w span then some (NormalizedSurplusQuota.cuts B w) else none) ∧
      (prepare A w label owner positive fits).2 ≤ budget n width := by
  exact prepareWith_spec A w label owner positive dimension fits _ _ (fun B span limited =>
    MeasuredSortedQuota.run_spec B w span limited positive dimension fits)

def budgetBalanced (n width : Nat) : Nat :=
  MeasuredSurplusWithGuard.budgetWith n width (MeasuredSortedQuota.budgetBalanced n (n*n) width) +
    20*n*n+24*n+12

theorem prepare_spec_balanced {n k width : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (owner : Fin k) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let B := RefinedSurplusBlocks.restrict A (block A label owner)
    let span := (members label owner).card
    (prepareBalanced A w label owner positive fits).1 =
        (if SortedSurplusGuard.admits B w span then some (NormalizedSurplusQuota.cuts B w) else none) ∧
      (prepareBalanced A w label owner positive fits).2 ≤ budgetBalanced n width := by
  apply prepareWith_spec A w label owner positive dimension fits _ _
  intro B span limited
  have reached := MeasuredSortedQuota.run_spec_balanced B w span limited positive dimension fits
  have arcs : (RationalExactEdgeOracle.arcSet B).card ≤ n*n := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (Finset.card_le_univ (RationalExactEdgeOracle.arcSet B))
  exact ⟨reached.1,reached.2.trans (MeasuredSortedQuota.budgetBalanced_mono arcs)⟩

def budgetCheckedBalanced (n width : Nat) : Nat :=
  MeasuredSurplusWithGuard.budgetWith n width (MeasuredSortedQuota.budgetCheckedBalanced n (n*n) width) +
    20*n*n+24*n+12

theorem prepare_spec_checked_balanced {n k width : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (owner : Fin k) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let B := RefinedSurplusBlocks.restrict A (block A label owner)
    let span := (members label owner).card
    (prepareCheckedBalanced A w label owner fits).1 =
        (if SortedSurplusGuard.admits B w span then some (NormalizedSurplusQuota.cuts B w) else none) ∧
      (prepareCheckedBalanced A w label owner fits).2 ≤ budgetCheckedBalanced n width := by
  apply prepareWith_spec A w label owner positive dimension fits _ _
  intro B span limited
  have reached := MeasuredSortedQuota.run_spec_checked_balanced B w span limited positive dimension fits
  have arcs : (RationalExactEdgeOracle.arcSet B).card ≤ n*n := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (Finset.card_le_univ (RationalExactEdgeOracle.arcSet B))
  exact ⟨reached.1,reached.2.trans (MeasuredSortedQuota.budgetCheckedBalanced_mono arcs)⟩

end DirectedFlowCutGap.MeasuredSortedBlock
