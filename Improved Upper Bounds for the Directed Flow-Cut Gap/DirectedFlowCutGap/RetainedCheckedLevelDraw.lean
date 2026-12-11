import DirectedFlowCutGap.RetainedCheckedLevelPrices
import DirectedFlowCutGap.MeasuredFallbackBinaryControls

/-! Draw from the stored history using the existing exact finite-tape sampler. -/
namespace DirectedFlowCutGap.RetainedCheckedLevelDraw

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalCheckedTwoSideOracle (CheckedLevels prepareChecked prepareChecked_factor)
open RationalOriginalEdgeFamily (buildUsing_spec buildUsing_nonempty light lightMass)
open RationalInstanceEdgeFactor (least least_le_original_factor emptyCutAccepted_iff emptyCutAccepted_zero)

private def historyCuts {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n) :
    List (Finset (Edge n)) :=
  let params := MeasuredFallbackBinaryControls.parameters k 1
  (RetainedCheckedLevelPrices.history A w k entry params.cutoff params.rate params.step).1.1.1.1.cuts

private theorem historyCuts_value {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n) :
    historyCuts A w k entry = (RationalOriginalEdgeFamily.buildUsing A w 1 k
      (CheckedTwoSidePricedFamily.select entry (light A w 1 k))).cuts := by
  let params := MeasuredFallbackBinaryControls.parameters k 1
  obtain ⟨floor, rate, step⟩ := MeasuredFallbackBinaryControls.parameters_value k 1
  have equal := RetainedCheckedLevelPrices.history_value A w k entry params.cutoff params.rate params.step
    (by simpa only [Nat.cast_one] using floor) (by simpa only [Nat.cast_one, mul_one] using rate) step
  exact congrArg RationalWeakFamily.History.cuts equal

/-- A certified demand-free input uses the empty cut and skips pricing. -/
def cuts {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n) : List (Finset (Edge n)) :=
  if entry.emptyAccepted then [∅] else historyCuts A w k entry

theorem cuts_spec {n k : Nat} (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry)
    (hk : 0 < k) (small : lightMass A w 1 k ≤ 1 / 4) :
    let L := cuts A w k entry
    (∀ X ∈ L, Good A w X ∧ Disjoint X (light A w 1 k)) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (least A w : ℝ) := by
  have empty := (RationalCheckedTwoSideOracle.prepareChecked_fields A w side entry accepted).2.2
  by_cases noDemands : entry.emptyAccepted = true
  · have emptyCut := (emptyCutAccepted_iff A w).mp (empty ▸ noDemands)
    have zeroFactor := (emptyCutAccepted_zero A w).mp (empty ▸ noDemands)
    have good : Good A w ∅ := ⟨Finset.empty_subset _, fun s t h =>
      emptyCut s t ((RationalEdgeThresholds.demands_iff A w _).mp h)⟩
    simp [cuts, noDemands, good, zeroFactor]
  · have factor := prepareChecked_factor A w side entry accepted
    have upper := RationalInstanceEdgeFactor.least_le_of_factor A w 1
      (by simpa only [Nat.cast_one] using factor)
    have lower : 1 ≤ least A w := Nat.one_le_iff_ne_zero.mpr fun zeroFactor =>
      noDemands (empty.trans ((emptyCutAccepted_zero A w).mpr zeroFactor))
    have oneFactor := le_antisymm upper lower
    simpa only [cuts, ite_eq_right noDemands, historyCuts_value, NNRat.cast_one, oneFactor, Nat.cast_one, mul_one]
      using buildUsing_spec A w 1 hk one_pos small (by simpa only [NNRat.cast_one] using factor)
        (CheckedTwoSidePricedFamily.select entry (light A w 1 k))
        (CheckedTwoSidePricedFamily.select_spec A w side entry accepted hk small)

def draw {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n) (trials : Nat)
    (tape : List Bool) : Option ((Option (Finset (Edge n)) × Nat) × EncodedSolverBits.Tape) :=
  EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w k entry) trials) tape

theorem draw_used {n : Nat} (A : Adjacency n) (w : Weights n) (k : Nat) (entry : CheckedLevels n)
    (trials : Nat) (tape : List Bool)
    (enough : trials * FairBitWords.width (cuts A w k entry).length ≤ tape.length) :
    ∃ cut paid used, draw A w k entry trials tape = some ((cut, paid), (tape.drop used, used)) ∧
      used ≤ trials * FairBitWords.width (cuts A w k entry).length :=
  BinaryFamilySampler.choose_used _ _ _ enough

theorem draw_valid {n k trials : Nat} (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry)
    (hk : 0 < k) (small : lightMass A w 1 k ≤ 1 / 4)
    {tape rest : List Bool} {cut : Finset (Edge n)} {paid used : Nat}
    (seen : draw A w k entry trials tape = some ((some cut, paid), (rest, used))) :
    Good A w cut ∧ Disjoint cut (light A w 1 k) := by
  let L := cuts A w k entry
  have observed := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials) seen
  have listed := (BinaryFamilySampler.choose_supported L trials observed).1 cut (by simp)
  exact (cuts_spec A w side entry accepted hk small).1 cut listed

theorem draw_law {n k : Nat} (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry)
    (hk : 0 < k) (small : lightMass A w 1 k ≤ 1 / 4) (trials : Nat) :
    let L := cuts A w k entry
    let length := trials * FairBitWords.width L.length
    let law := (EncodedSolverBits.fairTape length).map fun tape =>
      ((draw A w k entry trials tape).map (fun out => out.1.1)).join
    law none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        8 * (originalWeight A w e : ℝ) * (least A w : ℝ) := by
  let L := cuts A w k entry
  let length := trials * FairBitWords.width L.length
  let law := (EncodedSolverBits.fairTape length).map fun tape =>
    ((draw A w k entry trials tape).map (fun out => out.1.1)).join
  change law none = _ ∧ ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have equality : law = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    have h := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
        (BinaryFamilySampler.choose_binary L trials))
    simpa only [law, length, draw, PMF.map_comp, Function.comp_def, Option.map_map,
      Option.map_some, Option.join_some] using h
  have nonempty : 0 < L.length := by
    unfold L cuts
    split
    · simp
    · rw [historyCuts_value]
      exact buildUsing_nonempty A w 1 k _
  rw [equality]
  refine ⟨BinaryFamilySampler.choose_failure L nonempty trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L nonempty trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ((cuts_spec A w side entry accepted hk small).2 e)

theorem draw_law_at_original_factor {n k : Nat} (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry)
    (hk : 0 < k) (small : lightMass A w 1 k ≤ 1 / 4) (trials : Nat) :
    let L := cuts A w k entry
    let length := trials * FairBitWords.width L.length
    let law := (EncodedSolverBits.fairTape length).map fun tape =>
      ((draw A w k entry trials tape).map (fun out => out.1.1)).join
    law none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        8 * (originalWeight A w e : ℝ) *
          (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨failure, marginal⟩ := draw_law A w side entry accepted hk small trials
  exact ⟨failure, fun e => (marginal e).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (least_le_original_factor A w)) (by positivity))⟩

end DirectedFlowCutGap.RetainedCheckedLevelDraw
