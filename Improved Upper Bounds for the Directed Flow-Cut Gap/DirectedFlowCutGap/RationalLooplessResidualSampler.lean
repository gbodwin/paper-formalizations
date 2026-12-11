import DirectedFlowCutGap.RationalLooplessResidualBudget
import DirectedFlowCutGap.RationalOriginalEdgeSampler

/-! Use the residual budget with zero contribution from self-loops.
Keep the earlier unit, near-unit and singleton choices. Let the existing
general family handle refusal of the extended certificate. -/
namespace DirectedFlowCutGap.RationalLooplessResidualSampler

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalNearUnitEdgeFamily (NearBudget)
open ExactFlowCutGap (efg)

def useLooplessResidual {n : Nat} (A : Adjacency n) (w : Weights n) : Bool :=
  let W := originalTotal A w
  let short := decide (2 ≤ n ∧ (W = 1 ∨ NearBudget n W))
  let singleton := (RationalResidualGuardedEdgeFamily.singleton A w).isSome
  !short && !singleton &&
    decide (0 < n ∧ RationalLooplessResidualBudget.residualTotal A w (certifiedLower A w) ≤ W)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  if useLooplessResidual A w then (RationalLargeBudgetEdgeFamily.family A w).cuts
  else RationalOriginalEdgeSampler.cuts A w

theorem cuts_on_refusal {n : Nat} (A : Adjacency n) (w : Weights n)
    (refused : useLooplessResidual A w = false) :
    cuts A w = RationalOriginalEdgeSampler.cuts A w := by
  simp only [cuts,refused,Bool.false_eq_true,ite_false]

theorem cuts_on_existing_certificate {n : Nat} (A : Adjacency n) (w : Weights n)
    (accepted : RationalResidualGuardedEdgeFamily.useResidualBudget A w = true ∨
      RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w = true) :
    cuts A w = RationalOriginalEdgeSampler.cuts A w := by
  cases choice : useLooplessResidual A w with
  | false => exact cuts_on_refusal A w choice
  | true =>
    have facts := choice
    simp only [useLooplessResidual,Bool.and_eq_true,decide_eq_true_eq] at facts
    have noShort : ¬ (2 ≤ n ∧ (originalTotal A w = 1 ∨ NearBudget n (originalTotal A w))) := by
      intro condition
      simp [condition] at facts
    have noUnit : ¬ (2 ≤ n ∧ originalTotal A w = 1) :=
      fun older => noShort ⟨older.1,Or.inl older.2⟩
    have noNear : ¬ (2 ≤ n ∧ NearBudget n (originalTotal A w)) :=
      fun older => noShort ⟨older.1,Or.inr older.2⟩
    have noSingleton : RationalResidualGuardedEdgeFamily.singleton A w = none := by
      cases found : RationalResidualGuardedEdgeFamily.singleton A w with
      | none => rfl
      | some cut => simp [found] at facts
    simp only [cuts,ite_eq_left choice,RationalOriginalEdgeSampler.cuts,ite_eq_right noUnit,ite_eq_right noNear,
      RationalResidualGuardedEdgeFamily.cuts,noSingleton]
    by_cases residual : RationalResidualGuardedEdgeFamily.useResidualBudget A w = true
    · rw [ite_eq_left residual]
    · have large := accepted.resolve_left residual
      rw [ite_eq_right residual,RationalGuardedLargeBudgetEdgeFamily.family,ite_eq_left large]

theorem selected_spec {n : Nat} (A : Adjacency n) (w : Weights n)
    (selected : useLooplessResidual A w = true) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ RationalWeakFamily.edgeRounds n (originalTotal A w) ∧
      (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have chosen := selected
  simp only [useLooplessResidual,Bool.and_eq_true,decide_eq_true_eq] at chosen
  obtain ⟨nonempty,fits⟩ := chosen.2
  simpa only [cuts,ite_eq_left selected] using RationalLooplessResidualBudget.family_at_original_factor nonempty A w fits

theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    0 < L.length ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  cases selected : useLooplessResidual A w with
  | false =>
    rw [cuts_on_refusal A w selected]
    exact RationalOriginalEdgeSampler.cuts_spec A w
  | true =>
    obtain ⟨positive,_,good,cap⟩ := selected_spec A w selected
    exact ⟨positive,good,cap⟩

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
    ⟨n,EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape⟩

theorem draw_invalid {source : Bits} (malformed : MeasuredRescaleWire.unpack source = none)
    (trials : Nat) (tape : Bits) : draw source trials tape = none := by
  simp only [draw,malformed,Option.map_none]

theorem draw_used {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (trials : Nat) (tape : Bits) (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ result paid used, draw source trials tape = some ⟨n,some ((result,paid),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width (cuts A w).length := by
  obtain ⟨result,paid,used,observed,bounded⟩ := BinaryFamilySampler.choose_used (cuts A w) trials tape enough
  exact ⟨result,paid,used,by simp only [draw,decoded,Option.map_some,observed],bounded⟩

theorem draw_valid_and_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    {trials paid used : Nat} {tape rest : Bits} {result : Option (Finset (Edge n))}
    (found : draw source trials tape = some ⟨n,some ((result,paid),(rest,used))⟩) :
    (∀ X ∈ result, Good A w X) ∧
      paid ≤ BinaryFamilySampler.budget (cuts A w).length trials + BinaryFamilySampler.listCharge (cuts A w).length := by
  have played : EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape =
      some ((result,paid),(rest,used)) := by simpa [draw,decoded] using found
  have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (cuts A w) trials) played
  obtain ⟨inside,work⟩ := BinaryFamilySampler.choose_supported (cuts A w) trials reached
  exact ⟨fun X selected => (cuts_spec A w).2.1 X (inside X selected),work⟩

theorem draw_law {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) (trials : Nat) :
    let L := cuts A w
    let q := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let L := cuts A w
  let q := trials*FairBitWords.width L.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) => (o.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
      (BinaryFamilySampler.choose_binary L trials))
  have visible (tape : Bits) : cutOutput n (draw source trials tape) =
      ((EncodedSolverBits.run (BinaryFamilySampler.choose L trials) tape).map (fun result => result.1.1)).join := by
    simp [draw,decoded,cutOutput,L]
  have same : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    simpa only [p,q,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,visible,L] using law
  rw [same]
  have spec := cuts_spec A w
  refine ⟨BinaryFamilySampler.choose_failure L spec.1 trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L spec.1 trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (spec.2.2 e)

end DirectedFlowCutGap.RationalLooplessResidualSampler
