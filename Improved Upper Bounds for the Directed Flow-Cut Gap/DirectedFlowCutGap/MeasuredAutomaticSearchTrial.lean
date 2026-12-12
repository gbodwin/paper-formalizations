import DirectedFlowCutGap.MeasuredAutomaticSearch

/-! In a trial below the path-length threshold, build one demand and
candidate plan. Both selection and validation use its demand list. -/
namespace DirectedFlowCutGap.MeasuredAutomaticSearchTrial

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge allowedCorridorArcs)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open RationalTunableEdgeFamily (processed)
open MeasuredCheckedFactorWire (safe exhaustive)
open MeasuredBinaryCorridorTrial (history)
open MeasuredCheckedCorridor (step rounds query Proposal processed_stored)
open StoredCorridorMaskedOracle (prepare prepare_value prepare_paid prepareBudget)
open MeasuredAutomaticSearch (propose propose_eq propose_paid)
open RationalCheckedCorridorOracle (loopWithValidation)

variable {n : ℕ}

private theorem loop_same {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (left right : (E → ℚ≥0) → (Finset E × ℕ) × Bool)
    (equal : ∀ c, (left c).1.1 = (right c).1.1 ∧ (left c).2 = (right c).2) (t : ℕ) :
    (loopWithValidation w factor rate left t).1 = (loopWithValidation w factor rate right t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [loopWithValidation,ih]
    cases (loopWithValidation w factor rate right t).1 with
    | none => rfl
    | some prior =>
      obtain ⟨X,ok⟩ := equal prior.costs
      simp only [X,ok]
      split <;> rfl

theorem same_cuts (A : Adjacency n) (w : Weights n) (a m : ℕ) (left right : Proposal n)
    (eq : ∀ c, (left c).1 = (right c).1) :
    (MeasuredBinaryCorridorTrial.run A w a m left).1 =
      (MeasuredBinaryCorridorTrial.run A w a m right).1 := by
  rw [MeasuredBinaryCorridorTrial.run_value,MeasuredBinaryCorridorTrial.run_value]
  simp only [MeasuredCheckedCorridor.run,RationalCheckedCorridorOracle.cutsWithValidation]
  apply congrArg (Option.map _)
  apply loop_same
  intro c
  simp only [Function.comp_apply,step,eq,and_self]

def searched (A : Adjacency n) (w : Weights n) (a m : ℕ) :
    Option (List (Finset (Edge n))) × ℕ :=
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  let plan := prepare B q ∅
  let next := step B q plan.1.demands (5*a) (propose B plan.1)
  let out := history (originalWeight B q) (n*(a*m)) (5*a) (rounds A w a m) next
  let answer := out.1.1.map fun h =>
    h.cuts.map (· ∪ RationalQuadraticCorridorFamily.paidArcs A w a)
  (answer,plan.2+out.1.2+3+out.2)

theorem searched_accounting (A : Adjacency n) (w : Weights n) (a m : ℕ) :
    let B := corridorAdjacency A w a
    let q := processed (a*m) w
    let plan := prepare B q ∅
    let ref := MeasuredBinaryCorridorTrial.run A w a m (propose B plan.1)
    (searched A w a m).1 = ref.1 ∧
    (searched A w a m).2 + (MeasuredCorridorProposal.prepare B q).2 = ref.2 + plan.2 := by
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  have shared := (prepare_value B q ∅).1.trans (MeasuredCorridorProposal.prepare_value B q).symm
  simp only [searched,MeasuredBinaryCorridorTrial.run,MeasuredBinaryCorridorTrial.trial,B,q] at *
  rw [shared]
  exact ⟨rfl,by omega⟩

def trial (A : Adjacency n) (w : Weights n) (m a : ℕ) : Option (List (Finset (Edge n))) × ℕ :=
  if n-1 ≤ 5*a then AutomaticBinaryScan.trial A w m a else searched A w a m

theorem trial_value (A : Adjacency n) (w : Weights n) (m a : ℕ) :
    (trial A w m a).1 = (AutomaticBinaryScan.trial A w m a).1 := by
  unfold trial
  split
  · rfl
  · rename_i low
    refine (searched_accounting A w a m).1.trans ?_
    apply same_cuts
    intro c
    simp only [safe,low,ite_false]
    exact propose_eq _ _ _ _

def work (A : Adjacency n) (w : Weights n) (m a input : ℕ) : ℕ :=
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  let d := (demands B q).length
  let r := (allowedCorridorArcs B (demands B q) ∅).length
  if n-1 ≤ 5*a then MeasuredBinaryCorridorTrial.budget A w a m input (n*n)
  else MeasuredBinaryCorridorTrial.budget A w a m input
      (MeasuredAutomaticSearch.budget n (query A w a m input) d (2^(r+1))) +
    prepareBudget n (RationalClippedInputWidths.width (a*m) input + 1) d r

theorem trial_paid {input : ℕ} (A : Adjacency n) (w : Weights n) (m a : ℕ)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) :
    (trial A w m a).2 ≤ work A w m a input := by
  simp only [trial,work]
  split
  · rename_i high
    apply MeasuredBinaryCorridorTrial.run_paid _ _ _ _ _ fit
    intro c _
    simp only [safe,high,ite_true,le_refl]
  · let B := corridorAdjacency A w a
    let q := processed (a*m) w
    let cap := MeasuredAutomaticSearch.budget n (query A w a m input) (demands B q).length
      (2^((allowedCorridorArcs B (demands B q) ∅).length+1))
    have counted := MeasuredBinaryCorridorTrial.run_paid (cap := cap) A w a m
      (propose B (prepare B q ∅).1) fit (fun _ fields => propose_paid B q fields)
    have setup := prepare_paid B q ∅ (processed_stored w (a*m) fit)
    exact (Nat.le_add_right _ _).trans ((searched_accounting A w a m).2.le.trans
      (Nat.add_le_add counted setup))

end DirectedFlowCutGap.MeasuredAutomaticSearchTrial
