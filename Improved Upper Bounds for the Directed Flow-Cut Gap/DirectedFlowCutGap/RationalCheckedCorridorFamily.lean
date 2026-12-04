import DirectedFlowCutGap.RationalDemandLightFamily
import DirectedFlowCutGap.RationalOriginalEdgeSampler

/-! Check the returned family against a proved lower bound on the original
universal factor. Acceptance requires original demands and exact rational
marginals. Neither the guard nor the family certificate evaluates the
universal factor. -/
namespace DirectedFlowCutGap.RationalCheckedCorridorFamily

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge checkDemandCut checkDemandCut_original_iff)
open ExactFlowCutGap (efg)
open BinaryArithmetic (Bits)
open RationalGuardedLargeBudgetEdgeWire (Draw)

/-- Use closed-form lower bounds, including the strict four-cycle threshold. -/
def lowerFactor (n : ℕ) (W : ℚ≥0) : ℕ :=
  if 4 ≤ n ∧ 1 < W then 2 else if 2 ≤ n ∧ 1 ≤ W then 1 else 0

theorem lowerFactor_le (n : ℕ) (W : ℚ≥0) : lowerFactor n W ≤ efg n (W : ℝ≥0) := by
  unfold lowerFactor
  split
  · rename_i cycle
    exact ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt cycle.1 (by exact_mod_cast cycle.2)
  · split
    · rename_i edge
      exact ExactFlowCutGap.efg_pos_of_big_budget edge.1 (by exact_mod_cast edge.2)
    · exact Nat.zero_le _

private def withinMarginal {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cuts : List (Finset (Edge n))) (e : Edge n) : Prop :=
  (cuts.countP (fun X => decide (e ∈ X)) : ℚ≥0) ≤
    16 * originalWeight A w e * (factor : ℚ≥0) * (cuts.length : ℚ≥0)

instance {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cuts : List (Finset (Edge n))) (e : Edge n) : Decidable (withinMarginal A w factor cuts e) :=
  inferInstanceAs (Decidable (_ ≤ (_ : ℚ≥0)))

/-- Check the exact slot bound, every original demand and every original arc
marginal. The demand relation is constructed once for the entire family. -/
def check {n : ℕ} (A : Adjacency n) (w : Weights n) (factor slots : ℕ)
    (cuts : List (Finset (Edge n))) : Bool :=
  let ds := demands A w
  (decide (0 < cuts.length ∧ cuts.length ≤ slots) && cuts.all (checkDemandCut A ds)) &&
    decide (∀ e, withinMarginal A w factor cuts e)

theorem check_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (factor slots : ℕ)
    (cuts : List (Finset (Edge n))) (accepted : check A w factor slots cuts = true) :
    0 < cuts.length ∧ cuts.length ≤ slots ∧ (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  obtain ⟨⟨⟨positive, bounded⟩, valid⟩, marginal⟩ := accepted
  refine ⟨positive, bounded, fun X member => (checkDemandCut_original_iff A w X).mp (valid X member), fun e => ?_⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr positive : (0 : ℝ) < cuts.length)).mpr
  have exact := marginal e
  unfold withinMarginal at exact
  exact_mod_cast exact

def tryFamily {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ) : Option (List (Finset (Edge n))) :=
  let factor := lowerFactor n (originalTotal A w)
  (RationalDemandLightFamily.tryAutoMaskedPreparedCuts A w k factor).cuts.filter (check A w factor slots)

theorem tryFamily_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ)
    {cuts : List (Finset (Edge n))} (accepted : tryFamily A w k slots = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ slots ∧ (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let factor := lowerFactor n (originalTotal A w)
  have checked : check A w factor slots cuts = true := by
    change ((RationalDemandLightFamily.tryAutoMaskedPreparedCuts A w k factor).cuts.filter
      (check A w factor slots)) = some cuts at accepted
    exact (Option.filter_eq_some_iff.mp accepted).2
  obtain ⟨positive, bounded, valid, marginal⟩ := check_sound A w factor slots cuts checked
  have lower : factor ≤ efg n (totalEdgeWeight (graph A) (weights w)) := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
    exact lowerFactor_le n (originalTotal A w)
  refine ⟨positive, bounded, valid, fun e => (marginal e).trans ?_⟩
  gcongr

def family {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ) : List (Finset (Edge n)) :=
  match tryFamily A w k slots with
  | some cuts => cuts
  | none => RationalOriginalEdgeSampler.cuts A w

theorem family_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots : ℕ) :
    let chosen := family A w k slots
    0 < chosen.length ∧ (∀ X ∈ chosen, Good A w X) ∧
      ∀ e, (chosen.countP (fun X => decide (e ∈ X)) : ℝ) / (chosen.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  unfold family
  cases selected : tryFamily A w k slots with
  | none =>
    obtain ⟨positive, valid, marginal⟩ := RationalOriginalEdgeSampler.cuts_spec A w
    refine ⟨positive, valid, fun e => (marginal e).trans ?_⟩
    gcongr
    norm_num
  | some cuts =>
    obtain ⟨positive, _, valid, marginal⟩ := tryFamily_sound A w k slots selected
    exact ⟨positive, valid, marginal⟩

/-- The source entry records parser and reached sampler work separately. -/
def drawOnSource (k slots trials : ℕ) (source tape : Bits) : Option (Σ n, Draw n × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, A, w⟩ => ⟨n, MeasuredFamilySampler.draw (family A w k slots) trials tape⟩), parsed.2)

theorem drawOnSource_decoded {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (k slots trials : ℕ) (tape : Bits) :
    (drawOnSource k slots trials source tape).1 =
      some ⟨n, MeasuredFamilySampler.draw (family A w k slots) trials tape⟩ := by
  simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]

theorem draw_valid {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) (tape : Bits)
    {cut : Finset (Edge n)} {fee : ℕ} {rest : EncodedSolverBits.Tape}
    (drawn : (MeasuredFamilySampler.draw (family A w k slots) trials tape).1 = some ((some cut, fee), rest)) :
    Good A w cut := by
  rw [MeasuredFamilySampler.draw_eq] at drawn
  have reached := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (family A w k slots) trials) drawn
  exact (family_spec A w k slots).2.1 cut
    ((BinaryFamilySampler.choose_supported (family A w k slots) trials reached).1 cut (by simp))

theorem drawOnSource_used {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (k slots trials : ℕ) (tape : Bits)
    (enough : trials * FairBitWords.width (family A w k slots).length ≤ tape.length) :
    ∃ cut fee used, (drawOnSource k slots trials source tape).1 =
      some ⟨n, (some ((cut, fee), (tape.drop used, used)), fee)⟩ ∧
      used ≤ trials * FairBitWords.width (family A w k slots).length := by
  let cuts := family A w k slots
  obtain ⟨cut, fee, used, ran, within⟩ := BinaryFamilySampler.choose_used cuts trials tape enough
  have drawn : (MeasuredFamilySampler.draw cuts trials tape).1 = some ((cut, fee), (tape.drop used, used)) := by
    rw [MeasuredFamilySampler.draw_eq]
    exact ran
  have paid := MeasuredFamilySampler.draw_complete_fee cuts trials tape drawn
  refine ⟨cut, fee, used, ?_, within⟩
  rw [drawOnSource_decoded decoded]
  have result : MeasuredFamilySampler.draw cuts trials tape =
      (some ((cut, fee), (tape.drop used, used)), fee) := Prod.ext drawn paid
  exact congrArg (fun out : Draw n × ℕ => some (⟨n, out⟩ : Σ d, Draw d × ℕ)) result

theorem draw_law {n : ℕ} (A : Adjacency n) (w : Weights n) (k slots trials : ℕ) :
    let chosen := family A w k slots
    let q := trials * FairBitWords.width chosen.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape =>
      (((MeasuredFamilySampler.draw chosen trials tape).1).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law chosen.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let chosen := family A w k slots
  let q := trials * FairBitWords.width chosen.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape =>
    (((MeasuredFamilySampler.draw chosen trials tape).1).map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within chosen trials)
      (BinaryFamilySampler.choose_binary chosen trials))
  have same : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose chosen trials)).map Prod.fst := by
    simpa only [p, q, PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, Option.join_some,
      MeasuredFamilySampler.draw_eq, chosen] using law
  rw [same]
  obtain ⟨nonempty, _, marginals⟩ := family_spec A w k slots
  refine ⟨BinaryFamilySampler.choose_failure chosen nonempty trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal chosen nonempty trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (chosen.countP (fun X => decide (e ∈ X)) : ℝ) / (chosen.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginals e)

end DirectedFlowCutGap.RationalCheckedCorridorFamily
