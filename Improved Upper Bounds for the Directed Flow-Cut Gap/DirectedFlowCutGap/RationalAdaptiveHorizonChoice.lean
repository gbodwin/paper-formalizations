import DirectedFlowCutGap.RationalAdaptiveEdgeWire
import DirectedFlowCutGap.RationalPositiveArcEdgeFamily

/-! Compare the proved horizons before constructing either rational cut
family. The original budget factor certifies both choices. -/
namespace DirectedFlowCutGap.RationalAdaptiveHorizonChoice

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalOriginalEdgeFamily (horizon)
open RationalPositiveArcEdgeFamily (count)
open RationalWeakFamily (History edgeRounds)
open RationalTunableEdgeFamily (guardedFamily family originalTotal_value)
open UniversalEdgeBudgetProfile (build lookup choosePrecision)
open ExactFlowCutGap (efg)

private def arcFamily {n : Nat} (A : Adjacency n) (w : Weights n) (factor : ℚ≥0) : History (Edge n) :=
  if factor = 0 then RationalOriginalEdgeFamily.adaptive A w factor
  else RationalOriginalEdgeFamily.build A w factor (count A w)

private theorem arcFamily_spec {n : Nat} (vertices : 0 < n) (A : Adjacency n) (w : Weights n) (factor : ℚ≥0)
    (certified : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    let cuts := (arcFamily A w factor).cuts
    0 < cuts.length ∧ cuts.length ≤ horizon A w factor (count A w) ∧ (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  have raise (e : Edge n) : 8 * (originalWeight A w e : ℝ) * (factor : ℝ) ≤
      16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
    gcongr
    norm_num
  dsimp only
  by_cases absent : factor = 0
  · subst factor
    have usesAdaptive : arcFamily A w 0 = RationalOriginalEdgeFamily.adaptive A w 0 := by
      rw [arcFamily, ite_eq_left rfl]
    rw [usesAdaptive]
    have length : (RationalOriginalEdgeFamily.adaptive A w 0).cuts.length = 1 := by
      rw [RationalOriginalEdgeFamily.adaptive, ite_eq_left rfl]
      rfl
    obtain ⟨valid, marginal⟩ := RationalOriginalEdgeFamily.adaptive_spec_all vertices A w 0 certified
    refine ⟨length.symm ▸ Nat.one_pos, ?_, valid, fun e => (marginal e).trans (raise e)⟩
    rw [length]
    exact RationalWeakFamily.edgeRounds_pos _ _
  · have nonzero : 0 < factor := lt_of_le_of_ne zero_le (Ne.symm absent)
    obtain ⟨valid, counts⟩ := RationalOriginalEdgeFamily.build_spec A w factor
      (RationalPositiveArcEdgeFamily.count_positive A w) nonzero
      (RationalPositiveArcEdgeFamily.small_mass A w factor nonzero) certified
    have length := RationalOriginalEdgeFamily.build_length A w factor (count A w)
    simp only [arcFamily, ite_eq_right absent]
    refine ⟨?_, length.le, fun X mem => (valid X mem).1, fun e => (counts e).trans (raise e)⟩
    rw [length]
    exact RationalWeakFamily.edgeRounds_pos _ _

def chooseUsing {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (A : Adjacency n) (w : Weights n) : Option (History (Edge n)) :=
  let W := originalTotal A w
  if W < 1 then some (family 1 A w 0)
  else
    let profile := table ()
    let factor := lookup profile W
    let precision := choosePrecision profile W
    if horizon A w (factor : ℚ≥0) (count A w) ≤ edgeRounds (n * precision) W then
      some (arcFamily A w (factor : ℚ≥0))
    else guardedFamily profile precision A w

theorem choose_spec {n : Nat} (vertices : 0 < n) (A : Adjacency n) (w : Weights n) :
    let W := originalTotal A w
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let precision := choosePrecision (build n) W
    ∃ H : History (Edge n), chooseUsing (fun _ => build n) A w = some H ∧
      0 < H.cuts.length ∧ H.cuts.length ≤ min (edgeRounds (n * precision) W) (horizon A w (α : ℚ≥0) (count A w)) ∧
      (∀ X ∈ H.cuts, Good A w X) ∧
      ∀ e, (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (α : ℝ) := by
  let W := originalTotal A w
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  let k := choosePrecision (build n) W
  let tuned := edgeRounds (n*k) W
  let counted := horizon A w (α : ℚ≥0) (count A w)
  have exactFactor : lookup (build n) W = α := by
    simp only [W, α, UniversalEdgeBudgetProfile.lookup_build, originalTotal_value]
  change ∃ H : History (Edge n), chooseUsing (fun _ => build n) A w = some H ∧
    0 < H.cuts.length ∧ H.cuts.length ≤ min tuned counted ∧
    (∀ X ∈ H.cuts, Good A w X) ∧
    ∀ e, (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) ≤
      16 * (originalWeight A w e : ℝ) * (α : ℝ)
  by_cases small : W < 1
  · have low : totalEdgeWeight (graph A) (weights w) < 1 := by
      rw [← originalTotal_value]
      exact_mod_cast small
    have legal : Good A w ∅ := by
      refine ⟨Finset.empty_subset _, fun s t demand => ?_⟩
      exact TinyEdgePreprocessing.empty_cut_of_total_lt_one _ _ low s t ((demands_iff A w _).mp demand)
    have arcPos : 0 < counted := RationalWeakFamily.edgeRounds_pos _ _
    have tunePos : 0 < tuned := RationalWeakFamily.edgeRounds_pos _ _
    have onlyCut : (family 1 A w 0).cuts = [∅] := by
      rw [family, ite_eq_left rfl]
    refine ⟨family 1 A w 0, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [chooseUsing, show originalTotal A w < 1 from small, ite_true]
    · simp [onlyCut]
    · rw [onlyCut]
      exact le_min tunePos arcPos
    · simpa only [onlyCut, List.mem_singleton, forall_eq] using legal
    · intro e
      have zeroCount : (family 1 A w 0).cuts.countP (fun X => decide (e ∈ X)) = 0 := by
        simp [onlyCut]
      rw [zeroCount, Nat.cast_zero, zero_div]
      positivity
  · have choice : chooseUsing (fun _ => build n) A w =
        if counted ≤ tuned then some (arcFamily A w (α : ℚ≥0)) else guardedFamily (build n) k A w := by
      simp only [chooseUsing, W, ite_eq_right small, exactFactor, counted, tuned, k]
    rw [choice]
    by_cases shorter : counted ≤ tuned
    · rw [ite_eq_left shorter, min_eq_right shorter]
      have factor : HasEdgeRoundingFactor (graph A) (weights w) ((α : ℚ≥0) : ℝ) := by
        rw [NNRat.cast_natCast]
        exact ExactFlowCutGap.efg_round_atMost vertices (graph A) (weights w) le_rfl
      obtain ⟨positive, length, valid, marginal⟩ := arcFamily_spec vertices A w (α : ℚ≥0) factor
      refine ⟨_, rfl, positive, length, valid, fun e => ?_⟩
      simpa only [NNRat.cast_natCast] using marginal e
    · rw [ite_eq_right shorter, min_eq_left (le_of_lt (lt_of_not_ge shorter))]
      have enters := RationalAdaptiveEdgeWire.prepare_accepted vertices (MeasuredRescaleWire.unpack_encode A w)
      have present : (guardedFamily (build n) k A w).isSome = true := by
        simpa only [RationalAdaptiveEdgeWire.prepare, MeasuredRescaleWire.unpack_encode, Option.bind_some,
          ite_eq_left vertices, RationalAdaptiveEdgeWire.historyUsing_value, Option.isSome_map, k, W] using enters
      cases found : guardedFamily (build n) k A w with
      | none => simp [found] at present
      | some H =>
        obtain ⟨positive, length, valid, marginal⟩ :=
          (RationalTunableEdgeFamily.guardedFamily_spec (k := k) vertices A w).2 H (by simp [found])
        exact ⟨H, rfl, positive, length, valid, marginal⟩

end DirectedFlowCutGap.RationalAdaptiveHorizonChoice
