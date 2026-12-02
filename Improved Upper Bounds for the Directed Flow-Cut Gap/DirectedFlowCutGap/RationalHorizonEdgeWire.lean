import DirectedFlowCutGap.RationalAdaptiveHorizonChoice
import DirectedFlowCutGap.BudgetProfileShortcuts

/-! Original rational threshold frames use the shorter proved family horizon
and the same bounded-rejection sampler. -/
namespace DirectedFlowCutGap.RationalHorizonEdgeWire

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal originalWeight Good)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalOriginalEdgeFamily (horizon)
open RationalPositiveArcEdgeFamily (count)
open RationalWeakFamily (History edgeRounds)
open RationalAdaptiveHorizonChoice (chooseUsing chooseFastUsing chooseFastUsing_value)
open UniversalEdgeBudgetProfile (build choosePrecision)
open ExactFlowCutGap (efg)

def prepare (source : Bits) : Option (Σ n, History (Edge n)) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n, A, w⟩ =>
    if 0 < n then
      (chooseFastUsing (fun _ => BudgetProfileShortcuts.build n) A w).map (fun H => ⟨n, H⟩)
    else none

theorem prepare_value (source : Bits) :
    prepare source = (MeasuredRescaleWire.unpack source).bind fun ⟨n, A, w⟩ =>
      if 0 < n then
        (chooseUsing (fun _ => BudgetProfileShortcuts.build n) A w).map (fun H => ⟨n, H⟩)
      else none := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none => simp only [prepare, decoded, Option.bind_none]
  | some frame =>
    rcases frame with ⟨n, A, w⟩
    simp only [prepare, decoded, Option.bind_some]
    rw [chooseFastUsing_value _ (BudgetProfileShortcuts.build_eq n)]

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (prepare source).map fun ⟨n, H⟩ =>
    ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape⟩

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (trials : Nat) (tape : Bits) : draw source trials tape = none := by
  simp only [draw, prepare, invalid, Option.bind_none, Option.map_none]

theorem prepare_spec {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    let W := originalTotal A w
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let precision := choosePrecision (build n) W
    ∃ H : History (Edge n), prepare source = some ⟨n, H⟩ ∧
      0 < H.cuts.length ∧ H.cuts.length ≤ min (edgeRounds (n * precision) W)
        (horizon A w (α : ℚ≥0) (count A w)) ∧
      (∀ X ∈ H.cuts, Good A w X) ∧
      ∀ e, (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (α : ℝ) := by
  obtain ⟨H, selected, properties⟩ := RationalAdaptiveHorizonChoice.choose_spec vertices A w
  refine ⟨H, ?_, properties⟩
  simp only [prepare_value, decoded, Option.bind_some, ite_eq_left vertices, BudgetProfileShortcuts.build_eq,
    selected, Option.map_some]

theorem draw_used {source : Bits} {n : Nat} {H : History (Edge n)}
    (prepared : prepare source = some ⟨n, H⟩) (trials : Nat) (tape : Bits)
    (enough : trials * FairBitWords.width H.cuts.length ≤ tape.length) :
    ∃ cut paid used, draw source trials tape = some ⟨n, some ((cut, paid), (tape.drop used, used))⟩ ∧
      used ≤ trials * FairBitWords.width H.cuts.length := by
  obtain ⟨cut, paid, used, result, bounded⟩ := BinaryFamilySampler.choose_used H.cuts trials tape enough
  exact ⟨cut, paid, used, by simp only [draw, prepared, Option.map_some, result], bounded⟩

theorem draw_valid {source tape rest : Bits} {n trials paid used : Nat}
    {A : Adjacency n} {w : Weights n} {cut : Finset (Edge n)}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (played : draw source trials tape = some ⟨n, some ((some cut, paid), (rest, used))⟩) : Good A w cut := by
  obtain ⟨H, prepared, _, _, valid, _⟩ := prepare_spec vertices decoded
  have result : EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape =
      some ((some cut, paid), (rest, used)) := by
    simpa only [draw, prepared, Option.map_some, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq,
      true_and] using played
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary H.cuts trials) result
  exact valid cut ((BinaryFamilySampler.choose_supported H.cuts trials seen).1 cut (by simp))

private theorem law_for {source : Bits} {n : Nat} {H : History (Edge n)}
    (prepared : prepare source = some ⟨n, H⟩) (positive : 0 < H.cuts.length)
    (bound : Edge n → ℝ)
    (marginal : ∀ e, (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) ≤ bound e)
    (trials : Nat) :
    let q := trials * FairBitWords.width H.cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
    p none = BoundedBitRejection.law H.cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ bound e := by
  let q := trials * FairBitWords.width H.cuts.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have visible (tape : Bits) : cutOutput n (draw source trials tape) =
      ((EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape).map (fun r => r.1.1)).join := by
    simp [draw, prepared, cutOutput]
  have eq : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose H.cuts trials)).map Prod.fst := by
    have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within H.cuts trials)
        (BinaryFamilySampler.choose_binary H.cuts trials))
    simp only [p, q, visible]
    simpa only [PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some, Option.join_some] using law
  rw [eq]
  refine ⟨BinaryFamilySampler.choose_failure H.cuts positive trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal H.cuts positive trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) := by
    positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginal e)

theorem draw_spec {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    let W := originalTotal A w
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    let precision := choosePrecision (build n) W
    ∃ H : History (Edge n), prepare source = some ⟨n, H⟩ ∧
      0 < H.cuts.length ∧ H.cuts.length ≤ min (edgeRounds (n * precision) W)
        (horizon A w (α : ℚ≥0) (count A w)) ∧
      (∀ X ∈ H.cuts, Good A w X) ∧
      ∀ trials,
        let q := trials * FairBitWords.width H.cuts.length
        let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape))
        p none = BoundedBitRejection.law H.cuts.length trials none ∧
        ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
          16 * (originalWeight A w e : ℝ) * (α : ℝ) := by
  obtain ⟨H, prepared, positive, length, valid, marginal⟩ := prepare_spec vertices decoded
  exact ⟨H, prepared, positive, length, valid, law_for prepared positive _ marginal⟩

end DirectedFlowCutGap.RationalHorizonEdgeWire
