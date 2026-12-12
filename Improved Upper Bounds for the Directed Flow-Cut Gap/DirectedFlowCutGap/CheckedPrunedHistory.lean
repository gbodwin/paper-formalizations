import DirectedFlowCutGap.MeasuredPrunedProposal

/-! Couple checked price histories using just the accepted cut or
refusal. The rejected suggestions themselves need not coincide. -/
namespace DirectedFlowCutGap.CheckedPrunedHistory

open scoped NNRat
open RationalCheckedCorridorOracle (loopWithValidation)
open RationalWeakFamily (penalizedCosts)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open MeasuredCheckedCorridor (Proposal step)
open MeasuredCorridorProposal (prepare checkOn_value)
open MeasuredCheckedPriceLoop (Step)
open MeasuredBinaryCorridorTrial (history history_value)
open MeasuredAutomaticSearch (propose)
open MeasuredZeroPricePlan (plan)
open CheckedPricePruning (accepted)
open StoredCorridorMaskedOracle (Setup)

variable {n : ℕ}

def verdict {E : Type} (proposal : (Finset E × ℕ) × Bool) : Option (Finset E) :=
  if proposal.2 then some proposal.1.1 else none

theorem loop_value {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (left right : (E → ℚ≥0) → (Finset E × ℕ) × Bool)
    (agree : ∀ c, verdict (left c) = verdict (right c)) (t : ℕ) :
    (loopWithValidation w factor rate left t).1 = (loopWithValidation w factor rate right t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [loopWithValidation,ih]
    cases (loopWithValidation w factor rate right t).1 with
    | none => rfl
    | some prior =>
      dsimp only
      have eq := agree prior.costs
      unfold verdict at eq
      split at eq <;> split at eq
      · rename_i ok yes
        rw [ite_eq_left ok,ite_eq_left yes,Option.some.inj eq]
      · cases eq
      · cases eq
      · rename_i bad no
        rw [ite_eq_right bad,ite_eq_right no]

theorem step_eq (A : Adjacency n) (w : Weights n) (b : ℕ) (suggest : Proposal n)
    (c : Edge n → ℚ≥0) :
    verdict (step A w (prepare A w).1 b suggest c) =
      accepted A w b c (suggest c).1.val.toFinset := by
  simp only [verdict,step,checkOn_value,accepted]

def next (A : Adjacency n) (w : Weights n) (b : ℕ) (s : Setup n) : Step n :=
  step A w s.demands b (propose A s)

theorem decisions {B : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) (b : ℕ) (c : Edge n → ℚ≥0) :
    let p := penalizedCosts (originalWeight A w) b c
    verdict (next A w b (plan A w B).1 p) =
      verdict (next A w b (StoredCorridorMaskedOracle.prepare A w ∅).1 p) := by
  let prior := StoredCorridorMaskedOracle.prepare A w ∅
  have ds : prior.1.demands = (prepare A w).1 :=
    (StoredCorridorMaskedOracle.prepare_value A w ∅).1.trans
      (MeasuredCorridorProposal.prepare_value A w).symm
  have same : (plan A w B).1.demands = (prepare A w).1 := by
    rw [MeasuredZeroPricePlan.plan_value A w fit]
    exact (StoredCorridorMaskedOracle.prepare_value A w _).1.trans
      (MeasuredCorridorProposal.prepare_value A w).symm
  dsimp only [next]
  rw [same,ds,step_eq,step_eq,MeasuredPrunedProposal.accepted_zero A w fit,
    MeasuredPrunedProposal.selected_set]
  rfl

theorem history_eq {B : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] B) (N b T : ℕ) :
    (history (originalWeight A w) N b T (next A w b (plan A w B).1)).1.1 =
      (history (originalWeight A w) N b T
        (next A w b (StoredCorridorMaskedOracle.prepare A w ∅).1)).1.1 := by
  rw [history_value,history_value]
  exact loop_value _ _ _ _ _ (decisions A w fit b) _

end DirectedFlowCutGap.CheckedPrunedHistory
