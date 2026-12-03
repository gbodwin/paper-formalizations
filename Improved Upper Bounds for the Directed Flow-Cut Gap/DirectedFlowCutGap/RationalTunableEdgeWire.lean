import DirectedFlowCutGap.RationalTunableEdgeFamily
import DirectedFlowCutGap.RationalFactorTunedWindows
import DirectedFlowCutGap.MeasuredActualTunedBudget
import DirectedFlowCutGap.RationalFactorTunedResidual
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

/-! Decode the original graph and draw from the short rational family
when its exact factor comparison accepts. -/
namespace DirectedFlowCutGap.RationalTunableEdgeWire

open scoped NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open RationalTunableEdgeFamily (guardedFamily guardedFamilyUsing guardedFamilyUsing_value
  guardedActual guardedActualUsing guardedActualUsing_value processed)
open ExactFlowCutGap (efg)

abbrev Catalogue := (n : Nat) → Vector (Option RationalStrictBudget.Threshold) (n - 1)

def prepare (catalogue : Catalogue) (k : Nat) (source : Bits) : Option (Σ n, RationalWeakFamily.History (Edge n)) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n, A, w⟩ =>
    if 0 < n then (guardedFamilyUsing (fun _ => catalogue n) k A w).map (fun history => ⟨n, history⟩) else none

def draw (catalogue : Catalogue) (k : Nat) (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (prepare catalogue k source).map fun ⟨n, history⟩ =>
    ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose history.cuts trials) tape⟩

theorem draw_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (catalogue : Catalogue) (k trials : Nat) (tape : Bits) : draw catalogue k source trials tape = none := by
  simp only [draw, prepare, invalid, Option.bind_none, Option.map_none]

theorem draw_prepared {source : Bits} {catalogue : Catalogue} {n k : Nat} {H : RationalWeakFamily.History (Edge n)}
    (prepared : prepare catalogue k source = some ⟨n, H⟩) (trials : Nat) (tape : Bits) :
    draw catalogue k source trials tape = some ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape⟩ := by
  simp only [draw, prepared, Option.map_some]

theorem prepare_guard {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) :
    let W := totalEdgeWeight (graph A) (weights w)
    (prepare UniversalEdgeBudgetProfile.build k source).isSome = true ↔
      0 < k ∧ (W < 1 ∨ efg n (ExactFlowCutGap.budgetScale k * W) ≤ 2 * efg n W) := by
  simpa only [prepare, decoded, Option.bind_some, ite_eq_left vertices, Option.isSome_map,
    guardedFamilyUsing_value] using
    (RationalTunableEdgeFamily.guardedFamily_spec (k := k) vertices A w).1

theorem prepare_outside_windows {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 2 ≤ n) (precision : 0 < k) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (outside : ∀ level, 1 ≤ level → level ≤ (n - 1).log2 →
      totalEdgeWeight (graph A) (weights w) ∉ ExactFlowCutGap.criticalFactorWindow n k level) :
    (prepare UniversalEdgeBudgetProfile.build k source).isSome = true := by
  apply (prepare_guard (by omega) decoded).mpr
  refine ⟨precision, ?_⟩
  by_cases small : totalEdgeWeight (graph A) (weights w) < 1
  · exact Or.inl small
  · right
    by_contra! exceptional
    obtain ⟨level, low, high, inside⟩ := ExactFlowCutGap.exceptional_budget_in_critical_window
      vertices precision (le_of_not_gt small) exceptional
    exact outside level low high inside

theorem draw_used {source : Bits} {catalogue : Catalogue} {n k : Nat} {H : RationalWeakFamily.History (Edge n)}
    (prepared : prepare catalogue k source = some ⟨n, H⟩) (trials : Nat) (tape : Bits)
    (enough : trials * FairBitWords.width H.cuts.length ≤ tape.length) :
    ∃ cut paid used, draw catalogue k source trials tape = some ⟨n, some ((cut, paid), (tape.drop used, used))⟩ ∧
      used ≤ trials * FairBitWords.width H.cuts.length := by
  obtain ⟨cut, paid, used, result, bounded⟩ := BinaryFamilySampler.choose_used H.cuts trials tape enough
  exact ⟨cut, paid, used, by rw [draw_prepared prepared, result], bounded⟩

theorem draw_valid {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    {H : RationalWeakFamily.History (Edge n)} (vertices : 0 < n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (selected : guardedFamily (UniversalEdgeBudgetProfile.build n) k A w = some H)
    {trials paid used : Nat} {tape rest : Bits} {cut : Finset (Edge n)}
    (output : draw UniversalEdgeBudgetProfile.build k source trials tape = some ⟨n, some ((some cut, paid), (rest, used))⟩) :
    Good A w cut := by
  have prepared : prepare UniversalEdgeBudgetProfile.build k source = some ⟨n, H⟩ := by
    simp only [prepare, decoded, Option.bind_some, ite_eq_left vertices, guardedFamilyUsing_value,
      selected, Option.map_some]
  rw [draw_prepared prepared] at output
  have observed : EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape =
      some ((some cut, paid), (rest, used)) := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj output)).2
  have supported := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary H.cuts trials) observed
  have listed := (BinaryFamilySampler.choose_supported H.cuts trials supported).1 cut (by simp)
  have spec := (RationalTunableEdgeFamily.guardedFamily_spec (k := k) vertices A w).2 H (by simp [selected])
  exact spec.2.2.1 cut listed

private theorem lawOfPrepared {n : Nat} (cuts : List (Finset (Edge n))) (trials : Nat)
    (sampler : Bits → Option (Σ m, Draw m)) (ceiling : Edge n → ℝ)
    (visible : ∀ tape, sampler tape = some ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape⟩)
    (positive : 0 < cuts.length)
    (marginal : ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤ ceiling e) :
    let q := trials * FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (sampler tape))
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ ceiling e := by
  let q := trials * FairBitWords.width cuts.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (sampler tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have observe (tape : Bits) : cutOutput n (sampler tape) =
      ((EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape).map (fun r => r.1.1)).join := by
    simp [visible tape,cutOutput]
  have eq : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose cuts trials)).map Prod.fst := by
    have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within cuts trials)
        (BinaryFamilySampler.choose_binary cuts trials))
    simp only [p,q,observe]
    simpa only [PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some] using law
  rw [eq]
  refine ⟨BinaryFamilySampler.choose_failure cuts positive trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal cuts positive trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginal e)

theorem draw_law {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    {H : RationalWeakFamily.History (Edge n)} (vertices : 0 < n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (selected : guardedFamily (UniversalEdgeBudgetProfile.build n) k A w = some H)
    (trials : Nat) :
    let W := totalEdgeWeight (graph A) (weights w)
    let q := trials * FairBitWords.width H.cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw UniversalEdgeBudgetProfile.build k source trials tape))
    p none = BoundedBitRejection.law H.cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by
  have prepared : prepare UniversalEdgeBudgetProfile.build k source = some ⟨n, H⟩ := by
    simp only [prepare, decoded, Option.bind_some, ite_eq_left vertices, guardedFamilyUsing_value,
      selected, Option.map_some]
  have spec := (RationalTunableEdgeFamily.guardedFamily_spec (k := k) vertices A w).2 H (by simp [selected])
  exact lawOfPrepared H.cuts trials (draw UniversalEdgeBudgetProfile.build k source trials) _
    (draw_prepared prepared trials) spec.1 spec.2.2.2

/-- Use the actual transformed total while keeping the original graph
thresholds and the original-factor guarantee. -/
def prepareActual (catalogue : Catalogue) (k : Nat) (source : Bits) : Option (Σ n, RationalWeakFamily.History (Edge n)) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    if 0 < n then (guardedActualUsing (fun _ => catalogue n) k A w).map (fun history => ⟨n,history⟩) else none

def drawActual (catalogue : Catalogue) (k : Nat) (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (prepareActual catalogue k source).map fun ⟨n,history⟩ =>
    ⟨n,EncodedSolverBits.run (BinaryFamilySampler.choose history.cuts trials) tape⟩

theorem prepareActual_guard {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 0 < n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let W := totalEdgeWeight (graph A) (weights w)
    let V := totalEdgeWeight (graph A) (weights (processed k w))
    (prepareActual UniversalEdgeBudgetProfile.build k source).isSome = true ↔
      0 < k ∧ (W < 1 ∨ efg n V ≤ 2 * efg n W) := by
  simpa only [prepareActual,decoded,Option.bind_some,ite_eq_left vertices,Option.isSome_map,
    guardedActualUsing_value] using
    (RationalTunableEdgeFamily.guardedActual_spec (k := k) vertices A w).1

theorem prepareActual_below_processed {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    (catalogue : Catalogue) (vertices : 0 < n) (precision : 0 < k)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (below : RationalTunableEdgeFamily.adjustedTotal k A w < 1) :
    prepareActual catalogue k source = some ⟨n,RationalTunableEdgeFamily.family k A w 0⟩ ∧ Good A w ∅ := by
  refine ⟨?_,RationalTunableEdgeFamily.good_empty_of_actual_total vertices precision A w below⟩
  simp only [prepareActual,decoded,Option.bind_some,ite_eq_left vertices,Option.map_some,
    RationalTunableEdgeFamily.guardedActual_below_processed _ A w precision below]

private theorem drawActual_prepared {source : Bits} {catalogue : Catalogue} {n k : Nat}
    {H : RationalWeakFamily.History (Edge n)} (prepared : prepareActual catalogue k source = some ⟨n,H⟩)
    (trials : Nat) (tape : Bits) :
    drawActual catalogue k source trials tape = some ⟨n,EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape⟩ := by
  simp only [drawActual,prepared,Option.map_some]

theorem drawActual_used {source : Bits} {catalogue : Catalogue} {n k : Nat} {H : RationalWeakFamily.History (Edge n)}
    (prepared : prepareActual catalogue k source = some ⟨n,H⟩) (trials : Nat) (tape : Bits)
    (enough : trials * FairBitWords.width H.cuts.length ≤ tape.length) :
    ∃ cut paid used, drawActual catalogue k source trials tape =
      some ⟨n,some ((cut,paid),(tape.drop used,used))⟩ ∧ used ≤ trials * FairBitWords.width H.cuts.length := by
  obtain ⟨cut,paid,used,result,bounded⟩ := BinaryFamilySampler.choose_used H.cuts trials tape enough
  exact ⟨cut,paid,used,by rw [drawActual_prepared prepared,result],bounded⟩

private theorem prepareActual_from_guard {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    {H : RationalWeakFamily.History (Edge n)} (vertices : 0 < n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : guardedActual (UniversalEdgeBudgetProfile.build n) k A w = some H) :
    prepareActual UniversalEdgeBudgetProfile.build k source = some ⟨n,H⟩ := by
  simp only [prepareActual,decoded,Option.bind_some,ite_eq_left vertices,guardedActualUsing_value,selected,Option.map_some]

theorem drawActual_valid {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    {H : RationalWeakFamily.History (Edge n)} (vertices : 0 < n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : guardedActual (UniversalEdgeBudgetProfile.build n) k A w = some H)
    {trials paid used : Nat} {tape rest : Bits} {cut : Finset (Edge n)}
    (output : drawActual UniversalEdgeBudgetProfile.build k source trials tape =
      some ⟨n,some ((some cut,paid),(rest,used))⟩) : Good A w cut := by
  rw [drawActual_prepared (prepareActual_from_guard vertices decoded selected)] at output
  have observed : EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape =
      some ((some cut,paid),(rest,used)) := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj output)).2
  have supported := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary H.cuts trials) observed
  have listed := (BinaryFamilySampler.choose_supported H.cuts trials supported).1 cut (by simp)
  have spec := (RationalTunableEdgeFamily.guardedActual_spec (k := k) vertices A w).2 H (by simp [selected])
  exact spec.2.2.1 cut listed

theorem drawActual_law {source : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    {H : RationalWeakFamily.History (Edge n)} (vertices : 0 < n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : guardedActual (UniversalEdgeBudgetProfile.build n) k A w = some H) (trials : Nat) :
    let W := totalEdgeWeight (graph A) (weights w)
    let q := trials * FairBitWords.width H.cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (drawActual UniversalEdgeBudgetProfile.build k source trials tape))
    p none = BoundedBitRejection.law H.cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by
  have prepared := prepareActual_from_guard vertices decoded selected
  have spec := (RationalTunableEdgeFamily.guardedActual_spec (k := k) vertices A w).2 H (by simp [selected])
  exact lawOfPrepared H.cuts trials (drawActual UniversalEdgeBudgetProfile.build k source trials) _
    (drawActual_prepared prepared trials) spec.1 spec.2.2.2

/-- Use the profile once for both lookups. The processed weight is computed
with the charged binary arithmetic, and the factor controls the horizon. -/
def guardedFactorTunedUsing {n : Nat}
    (profile : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (multiplier : Nat) (A : Adjacency n) (w : Weights n) : Option (RationalWeakFamily.History (Edge n)) :=
  let W := RationalEdgeDecomposition.originalTotal A w
  if 0 < multiplier then
    if W < 1 then some (RationalTunableEdgeFamily.family multiplier A w 0)
    else
      let table := profile ()
      let before := UniversalEdgeBudgetProfile.lookup table W
      let k := before * multiplier
      let V := (MeasuredActualTunedBudget.run A w k).1.value
      let after := UniversalEdgeBudgetProfile.lookup table V
      if 0 < before ∧ after ≤ 2 * before then
        some (RationalTunableEdgeFamily.factorTunedFamily k A w (max before after))
      else none
  else none

theorem guardedFactorTuned_spec {n multiplier : Nat} (vertices : 2 ≤ n)
    (A : Adjacency n) (w : Weights n) :
    let W := totalEdgeWeight (graph A) (weights w)
    let k := efg n W * multiplier
    let V := totalEdgeWeight (graph A) (weights (processed k w))
    let result := guardedFactorTunedUsing (fun _ => UniversalEdgeBudgetProfile.build n) multiplier A w
    (result.isSome = true ↔ 0 < multiplier ∧ (W < 1 ∨ efg n V ≤ 2 * efg n W)) ∧
    ∀ H ∈ result, 0 < H.cuts.length ∧
      H.cuts.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (RationalEdgeDecomposition.originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ H.cuts, Good A w X) ∧ ∀ e,
        (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ)/(H.cuts.length : ℝ) ≤
          16 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by
  dsimp only [guardedFactorTunedUsing]
  simp only [UniversalEdgeBudgetProfile.lookup_build, MeasuredActualTunedBudget.run_value,
    RationalTunableEdgeFamily.adjustedTotal_value, RationalTunableEdgeFamily.originalTotal_value]
  set W := totalEdgeWeight (graph A) (weights w)
  set V := totalEdgeWeight (graph A) (weights (processed (efg n W * multiplier) w))
  have small : RationalEdgeDecomposition.originalTotal A w < 1 ↔ W < 1 := by
    have casted := (NNRat.cast_lt (K := ℝ≥0) (p := RationalEdgeDecomposition.originalTotal A w) (q := 1)).symm
    simpa only [NNRat.cast_one, RationalTunableEdgeFamily.originalTotal_value] using casted
  by_cases positive : 0 < multiplier
  · rw [ite_eq_left positive]
    by_cases below : RationalEdgeDecomposition.originalTotal A w < 1
    · rw [ite_eq_left below]
      refine ⟨by simp [positive, small.mp below], ?_⟩
      intro H member
      have same : RationalTunableEdgeFamily.family multiplier A w 0 = H := by simpa using member
      subst H
      have good : Good A w ∅ := by
        refine ⟨Finset.empty_subset _, fun s t demand => ?_⟩
        exact TinyEdgePreprocessing.empty_cut_of_total_lt_one (graph A) (weights w)
          (small.mp below) s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp demand)
      refine ⟨by simp [RationalTunableEdgeFamily.family], ?_, by simp [RationalTunableEdgeFamily.family, good], ?_⟩
      · change 1 ≤ _
        omega
      · intro e
        simp [RationalTunableEdgeFamily.family]
        positivity
    · rw [ite_eq_right below]
      have enough : 1 ≤ W := le_of_not_gt fun h => below (small.mpr h)
      have active : 0 < efg n W := ExactFlowCutGap.efg_pos_of_big_budget vertices enough
      by_cases stable : efg n V ≤ 2 * efg n W
      · rw [ite_eq_left (show 0 < efg n W ∧ efg n V ≤ 2 * efg n W from ⟨active, stable⟩)]
        refine ⟨by simp [positive, stable], ?_⟩
        intro H member
        have same : RationalTunableEdgeFamily.factorTunedFamily (efg n W * multiplier) A w
            (max (efg n W) (efg n V)) = H := by simpa using member
        subst H
        exact RationalTunableEdgeFamily.factorTunedFamily_original vertices positive A w enough stable
      · rw [ite_eq_right (show ¬ (0 < efg n W ∧ efg n V ≤ 2 * efg n W) from fun h => stable h.2)]
        have large : ¬ W < 1 := not_lt_of_ge enough
        simp [positive, large, stable]
  · simp [positive]

def prepareFactorTuned (catalogue : Catalogue) (multiplier : Nat) (source : Bits) :
    Option (Σ n, RationalWeakFamily.History (Edge n)) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    if 2 ≤ n then (guardedFactorTunedUsing (fun _ => catalogue n) multiplier A w).map (fun H => ⟨n,H⟩)
    else none

def drawFactorTuned (catalogue : Catalogue) (multiplier : Nat) (source : Bits) (trials : Nat) (tape : Bits) :
    Option (Σ n, Draw n) :=
  (prepareFactorTuned catalogue multiplier source).map fun ⟨n,H⟩ =>
    ⟨n,EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape⟩

theorem prepareFactorTuned_outside_windows {source : Bits} {n multiplier : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (outside : ∀ level, 1 ≤ level → level ≤ (n-1).log2 →
      totalEdgeWeight (graph A) (weights w) ∉
        ExactFlowCutGap.criticalFactorWindow n (2^(level-1)*multiplier) level) :
    (prepareFactorTuned UniversalEdgeBudgetProfile.build multiplier source).isSome = true := by
  let W := totalEdgeWeight (graph A) (weights w)
  let k := efg n W * multiplier
  let V := totalEdgeWeight (graph A) (weights (processed k w))
  simp only [prepareFactorTuned, decoded, Option.bind_some, ite_eq_left vertices, Option.isSome_map]
  apply (guardedFactorTuned_spec (multiplier := multiplier) vertices A w).1.mpr
  refine ⟨positive, ?_⟩
  by_cases below : W < 1
  · exact Or.inl below
  · right
    by_contra! fails
    have upper : V ≤ ExactFlowCutGap.budgetScale k * W := by
      dsimp only [V, W]
      rw [RationalTunableEdgeFamily.processed_value]
      exact ExactFlowCutGap.budgetReweight_total k (graph A) (weights w)
    have threshold := fails.trans_le (ExactFlowCutGap.efg_mono_weight (by omega) upper)
    obtain ⟨level, first, last, member⟩ :=
      RationalTunableEdgeFamily.accelerated_exceptional_window vertices positive (le_of_not_gt below) threshold
    exact outside level first last member

private theorem drawFactorTuned_prepared {source : Bits} {catalogue : Catalogue} {n multiplier : Nat}
    {H : RationalWeakFamily.History (Edge n)} (prepared : prepareFactorTuned catalogue multiplier source = some ⟨n,H⟩)
    (trials : Nat) (tape : Bits) :
    drawFactorTuned catalogue multiplier source trials tape =
      some ⟨n,EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape⟩ := by
  simp only [drawFactorTuned, prepared, Option.map_some]

theorem drawFactorTuned_used {source : Bits} {catalogue : Catalogue} {n multiplier : Nat}
    {H : RationalWeakFamily.History (Edge n)} (prepared : prepareFactorTuned catalogue multiplier source = some ⟨n,H⟩)
    (trials : Nat) (tape : Bits) (enough : trials * FairBitWords.width H.cuts.length ≤ tape.length) :
    ∃ cut paid used, drawFactorTuned catalogue multiplier source trials tape =
      some ⟨n,some ((cut,paid),(tape.drop used,used))⟩ ∧ used ≤ trials * FairBitWords.width H.cuts.length := by
  obtain ⟨cut,paid,used,result,bounded⟩ := BinaryFamilySampler.choose_used H.cuts trials tape enough
  exact ⟨cut,paid,used,by rw [drawFactorTuned_prepared prepared,result],bounded⟩

private theorem prepareFactorTuned_from_guard {source : Bits} {n multiplier : Nat} {A : Adjacency n} {w : Weights n}
    {H : RationalWeakFamily.History (Edge n)} (vertices : 2 ≤ n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : guardedFactorTunedUsing (fun _ => UniversalEdgeBudgetProfile.build n) multiplier A w = some H) :
    prepareFactorTuned UniversalEdgeBudgetProfile.build multiplier source = some ⟨n,H⟩ := by
  simp only [prepareFactorTuned, decoded, Option.bind_some, ite_eq_left vertices, selected, Option.map_some]

theorem drawFactorTuned_valid {source : Bits} {n multiplier : Nat} {A : Adjacency n} {w : Weights n}
    {H : RationalWeakFamily.History (Edge n)} (vertices : 2 ≤ n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : guardedFactorTunedUsing (fun _ => UniversalEdgeBudgetProfile.build n) multiplier A w = some H)
    {trials paid used : Nat} {tape rest : Bits} {cut : Finset (Edge n)}
    (output : drawFactorTuned UniversalEdgeBudgetProfile.build multiplier source trials tape =
      some ⟨n,some ((some cut,paid),(rest,used))⟩) : Good A w cut := by
  rw [drawFactorTuned_prepared (prepareFactorTuned_from_guard vertices decoded selected)] at output
  have observed : EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape =
      some ((some cut,paid),(rest,used)) := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj output)).2
  have supported := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary H.cuts trials) observed
  have listed := (BinaryFamilySampler.choose_supported H.cuts trials supported).1 cut (by simp)
  have spec := (guardedFactorTuned_spec (multiplier := multiplier) vertices A w).2 H (by simp [selected])
  exact spec.2.2.1 cut listed

theorem drawFactorTuned_law {source : Bits} {n multiplier : Nat} {A : Adjacency n} {w : Weights n}
    {H : RationalWeakFamily.History (Edge n)} (vertices : 2 ≤ n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : guardedFactorTunedUsing (fun _ => UniversalEdgeBudgetProfile.build n) multiplier A w = some H)
    (trials : Nat) :
    let W := totalEdgeWeight (graph A) (weights w)
    let q := trials * FairBitWords.width H.cuts.length
    let p := (EncodedSolverBits.fairTape q).map
      (fun tape => cutOutput n (drawFactorTuned UniversalEdgeBudgetProfile.build multiplier source trials tape))
    p none = BoundedBitRejection.law H.cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        16 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by
  have prepared := prepareFactorTuned_from_guard vertices decoded selected
  have spec := (guardedFactorTuned_spec (multiplier := multiplier) vertices A w).2 H (by simp [selected])
  exact lawOfPrepared H.cuts trials (drawFactorTuned UniversalEdgeBudgetProfile.build multiplier source trials) _
    (drawFactorTuned_prepared prepared trials) spec.1 spec.2.2.2

def preparePaidResidual (catalogue : Catalogue) (multiplier : Nat) (source : Bits) :
    Option (Σ n, List (Finset (Edge n))) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    if 2 ≤ n then (RationalFactorTunedResidual.guardedUsing (fun _ => catalogue n) multiplier A w).map (fun cuts => ⟨n,cuts⟩)
    else none

def drawPaidResidual (catalogue : Catalogue) (multiplier : Nat) (source : Bits) (trials : Nat) (tape : Bits) :
    Option (Σ n, Draw n) :=
  (preparePaidResidual catalogue multiplier source).map fun ⟨n,cuts⟩ =>
    ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape⟩

theorem preparePaidResidual_guard {source : Bits} {n multiplier : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 2 ≤ n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let W := totalEdgeWeight (graph A) (weights w)
    let a := efg n W
    let R := HeavyResidualSurplusQuota.remove A (RationalFactorTunedResidual.paidEdges A w a)
    let V := totalEdgeWeight (graph R) (weights (processed (a*multiplier) w))
    (preparePaidResidual UniversalEdgeBudgetProfile.build multiplier source).isSome = true ↔
      0 < multiplier ∧ (W < 1 ∨ V ≤ W) := by
  simpa only [preparePaidResidual, decoded, Option.bind_some, ite_eq_left vertices, Option.isSome_map] using
    (RationalFactorTunedResidual.guardedUsing_spec (multiplier := multiplier) vertices A w).1

private theorem drawPaidResidual_prepared {source : Bits} {catalogue : Catalogue} {n multiplier : Nat}
    {cuts : List (Finset (Edge n))}
    (prepared : preparePaidResidual catalogue multiplier source = some ⟨n,cuts⟩) (trials : Nat) (tape : Bits) :
    drawPaidResidual catalogue multiplier source trials tape =
      some ⟨n,EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape⟩ := by
  simp only [drawPaidResidual, prepared, Option.map_some]

theorem drawPaidResidual_used {source : Bits} {catalogue : Catalogue} {n multiplier : Nat}
    {cuts : List (Finset (Edge n))}
    (prepared : preparePaidResidual catalogue multiplier source = some ⟨n,cuts⟩)
    (trials : Nat) (tape : Bits) (enough : trials * FairBitWords.width cuts.length ≤ tape.length) :
    ∃ cut paid used, drawPaidResidual catalogue multiplier source trials tape =
      some ⟨n,some ((cut,paid),(tape.drop used,used))⟩ ∧ used ≤ trials * FairBitWords.width cuts.length := by
  obtain ⟨cut,paid,used,result,bounded⟩ := BinaryFamilySampler.choose_used cuts trials tape enough
  exact ⟨cut,paid,used,by rw [drawPaidResidual_prepared prepared,result],bounded⟩

private theorem preparePaidResidual_from_guard {source : Bits} {n multiplier : Nat} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Edge n))} (vertices : 2 ≤ n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : RationalFactorTunedResidual.guardedUsing (fun _ => UniversalEdgeBudgetProfile.build n)
      multiplier A w = some cuts) :
    preparePaidResidual UniversalEdgeBudgetProfile.build multiplier source = some ⟨n,cuts⟩ := by
  simp only [preparePaidResidual, decoded, Option.bind_some, ite_eq_left vertices, selected, Option.map_some]

theorem drawPaidResidual_valid {source : Bits} {n multiplier : Nat} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Edge n))} (vertices : 2 ≤ n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : RationalFactorTunedResidual.guardedUsing (fun _ => UniversalEdgeBudgetProfile.build n)
      multiplier A w = some cuts)
    {trials paid used : Nat} {tape rest : Bits} {cut : Finset (Edge n)}
    (output : drawPaidResidual UniversalEdgeBudgetProfile.build multiplier source trials tape =
      some ⟨n,some ((some cut,paid),(rest,used))⟩) : Good A w cut := by
  rw [drawPaidResidual_prepared (preparePaidResidual_from_guard vertices decoded selected)] at output
  have observed : EncodedSolverBits.run (BinaryFamilySampler.choose cuts trials) tape =
      some ((some cut,paid),(rest,used)) := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj output)).2
  have supported := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary cuts trials) observed
  have listed := (BinaryFamilySampler.choose_supported cuts trials supported).1 cut (by simp)
  have spec := (RationalFactorTunedResidual.guardedUsing_spec (multiplier := multiplier) vertices A w).2 cuts
    (by simp [selected])
  exact spec.2.2.1 cut listed

theorem drawPaidResidual_law {source : Bits} {n multiplier : Nat} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Edge n))} (vertices : 2 ≤ n)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (selected : RationalFactorTunedResidual.guardedUsing (fun _ => UniversalEdgeBudgetProfile.build n)
      multiplier A w = some cuts) (trials : Nat) :
    let W := totalEdgeWeight (graph A) (weights w)
    let q := trials * FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map
      (fun tape => cutOutput n (drawPaidResidual UniversalEdgeBudgetProfile.build multiplier source trials tape))
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(efg n W : ℝ)*(originalWeight A w e : ℝ) := by
  have prepared := preparePaidResidual_from_guard vertices decoded selected
  have spec := (RationalFactorTunedResidual.guardedUsing_spec (multiplier := multiplier) vertices A w).2 cuts
    (by simp [selected])
  exact lawOfPrepared cuts trials (drawPaidResidual UniversalEdgeBudgetProfile.build multiplier source trials) _
    (drawPaidResidual_prepared prepared trials) spec.1 spec.2.2.2

/-- Decode the original graph and return one checked paid cut. A singleton
family has a deterministic law and uses no random bits. -/
def drawSingletonPaid (catalogue : Catalogue) (source tape : Bits) :
    Option (Σ n, Finset (Edge n) × Bits) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨n,A,w⟩ =>
    if 2 ≤ n then
      (RationalFactorTunedResidual.singletonPaidUsing (fun _ => catalogue n) A w).map
        (fun cut => ⟨n,(cut,tape)⟩)
    else none

theorem drawSingletonPaid_tape (catalogue : Catalogue) (source first second : Bits) :
    drawSingletonPaid catalogue source second =
      (drawSingletonPaid catalogue source first).map (fun ⟨n,cut,_⟩ => ⟨n,(cut,second)⟩) := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none => simp [drawSingletonPaid, decoded]
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    by_cases enough : 2 ≤ n
    · simp only [drawSingletonPaid, decoded, Option.bind_some, ite_eq_left enough, Option.map_map,
        Function.comp_def]
    · simp [drawSingletonPaid, decoded, enough]

theorem drawSingletonPaid_guard {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 2 ≤ n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits) :
    let W := totalEdgeWeight (graph A) (weights w)
    (drawSingletonPaid UniversalEdgeBudgetProfile.build source tape).isSome = true ↔
      W < 1 ∨ Good A w (RationalFactorTunedResidual.paidEdges A w (efg n W)) := by
  simpa only [drawSingletonPaid, decoded, Option.bind_some, ite_eq_left vertices, Option.isSome_map] using
    (RationalFactorTunedResidual.singletonPaidUsing_spec A w).1

theorem drawSingletonPaid_spec {source tape rest : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 2 ≤ n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    {cut : Finset (Edge n)}
    (output : drawSingletonPaid UniversalEdgeBudgetProfile.build source tape = some ⟨n,(cut,rest)⟩) :
    let a := efg n (totalEdgeWeight (graph A) (weights w))
    rest = tape ∧ Good A w cut ∧ ∀ e ∈ cut, 1 ≤ 8*(a : ℝ)*(originalWeight A w e : ℝ) := by
  simp only [drawSingletonPaid, decoded, Option.bind_some, ite_eq_left vertices] at output
  cases prepared : RationalFactorTunedResidual.singletonPaidUsing (fun _ => UniversalEdgeBudgetProfile.build n) A w with
  | none => simp [prepared] at output
  | some X =>
    rw [prepared, Option.map_some] at output
    have fields : (X,tape) = (cut,rest) :=
      eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj output)).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj fields
    exact ⟨rfl, (RationalFactorTunedResidual.singletonPaidUsing_spec A w).2 X (by simp [prepared])⟩

private def drawSingletonPaidWithWork
    (meter : (n : Nat) → Adjacency n → Weights n → Option (Finset (Edge n)) × Nat)
    (source tape : Bits) : Option (Σ n, Finset (Edge n) × Bits) × Nat :=
  let input := MeasuredRescaleWire.unpackPaid source
  match input.1 with
  | none => (none, input.2 + 3)
  | some ⟨n,A,w⟩ =>
    if 2 ≤ n then
      let result := meter n A w
      (result.1.map (fun cut => ⟨n,(cut,tape)⟩), input.2 + result.2 + 4)
    else (none, input.2 + 3)

/-- Record source parsing and the reached demand/closure calls of the
deterministic singleton entry. The output includes the original unread tape. -/
def drawSingletonPaidWork (catalogue : Catalogue) (source tape : Bits) :
    Option (Σ n, Finset (Edge n) × Bits) × Nat :=
  drawSingletonPaidWithWork
    (fun n => RationalFactorTunedResidual.singletonPaidWork (fun _ => catalogue n)) source tape

private def singletonDemandClosureBudget (n width : Nat) : Nat :=
  ChargedEdgeThresholdDemands.demandBudget n width +
    3 * MeasuredDirectDemandClosure.packedChecksBudget n (n*n)

def singletonWireWorkBudget (n width : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n width + singletonDemandClosureBudget n width + 4

theorem drawSingletonPaidWork_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none)
    (catalogue : Catalogue) (tape : Bits) :
    drawSingletonPaidWork catalogue source tape = (none, (MeasuredRescaleWire.unpackPaid source).2 + 3) := by
  simp [drawSingletonPaidWork, drawSingletonPaidWithWork, MeasuredRescaleWire.unpackPaid_value, invalid]

private theorem drawSingletonPaidWithWork_spec (catalogue : Catalogue)
    (meter : (n : Nat) → Adjacency n → Weights n → Option (Finset (Edge n)) × Nat)
    (bodyBudget : Nat → Nat → Nat) (source tape : Bits)
    (same : ∀ n (A : Adjacency n) (w : Weights n), 2 ≤ n →
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
      (meter n A w).1 = RationalFactorTunedResidual.singletonPaidUsing (fun _ => catalogue n) A w)
    (paid : ∀ n (A : Adjacency n) (w : Weights n), 2 ≤ n →
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ →
      (meter n A w).2 ≤ bodyBudget n source.length) :
    let n := (((MeasuredRescaleWire.unpackPaid source).1.map Sigma.fst).getD 0)
    (drawSingletonPaidWithWork meter source tape).1 = drawSingletonPaid catalogue source tape ∧
      (drawSingletonPaidWithWork meter source tape).2 ≤
        MeasuredRescaleWire.unpackBudget n source.length + bodyBudget n source.length + 4 := by
  have parserBound := MeasuredRescaleWire.unpackPaid_paid source
  cases parsed : (MeasuredRescaleWire.unpackPaid source).1 with
  | none =>
    have invalid : MeasuredRescaleWire.unpack source = none := by
      rwa [← MeasuredRescaleWire.unpackPaid_value]
    simp only [drawSingletonPaidWithWork, parsed, drawSingletonPaid, invalid, Option.bind_none,
      Option.map_none, Option.getD_none, true_and]
    simp only [parsed, Option.map_none, Option.getD_none] at parserBound
    omega
  | some packet =>
    obtain ⟨n,A,w⟩ := packet
    have decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ := by
      rwa [← MeasuredRescaleWire.unpackPaid_value]
    simp only [parsed, Option.map_some, Option.getD_some] at parserBound
    by_cases enough : 2 ≤ n
    · have metered := paid n A w enough decoded
      have output := same n A w enough decoded
      simp only [drawSingletonPaidWithWork, parsed, enough, ite_true, drawSingletonPaid, decoded,
        Option.bind_some, Option.map_some, Option.getD_some, output, true_and]
      omega
    · simp only [drawSingletonPaidWithWork, parsed, enough, ite_false, drawSingletonPaid, decoded,
        Option.bind_some, Option.map_some, Option.getD_some, true_and]
      omega

theorem drawSingletonPaidWork_spec (catalogue : Catalogue) (source tape : Bits) :
    (drawSingletonPaidWork catalogue source tape).1 = drawSingletonPaid catalogue source tape ∧
      (drawSingletonPaidWork catalogue source tape).2 ≤ singletonWireWorkBudget
        (((MeasuredRescaleWire.unpackPaid source).1.map Sigma.fst).getD 0) source.length := by
  apply drawSingletonPaidWithWork_spec (bodyBudget := singletonDemandClosureBudget)
  · exact fun n A w _ _ => RationalFactorTunedResidual.singletonPaidWork_value (fun _ => catalogue n) A w
  · intro n A w _ decoded
    exact RationalFactorTunedResidual.singletonPaidWork_width_bound (fun _ => catalogue n) A w
      (MeasuredRescaleWire.unpack_fields decoded).2

/-- Also include original-weight aggregation and the binary subunit test. -/
def drawSingletonPaidBudgetWork (catalogue : Catalogue) (source tape : Bits) :
    Option (Σ n, Finset (Edge n) × Bits) × Nat :=
  drawSingletonPaidWithWork
    (fun n => RationalFactorTunedResidual.singletonPaidBudgetWork (fun _ => catalogue n)) source tape

private def singletonBudgetBodyCost (n width : Nat) : Nat :=
  RationalFactorTunedResidual.singletonOriginalBudgetCost n width + singletonDemandClosureBudget n width

def singletonBudgetWireWorkBudget (n width : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n width + singletonBudgetBodyCost n width + 4

theorem drawSingletonPaidBudgetWork_spec (catalogue : Catalogue) (source tape : Bits) :
    (drawSingletonPaidBudgetWork catalogue source tape).1 = drawSingletonPaid catalogue source tape ∧
      (drawSingletonPaidBudgetWork catalogue source tape).2 ≤ singletonBudgetWireWorkBudget
        (((MeasuredRescaleWire.unpackPaid source).1.map Sigma.fst).getD 0) source.length := by
  apply drawSingletonPaidWithWork_spec (bodyBudget := singletonBudgetBodyCost)
  · exact fun n A w _ _ => RationalFactorTunedResidual.singletonPaidBudgetWork_value (fun _ => catalogue n) A w
  · intro n A w vertices decoded
    obtain ⟨size, fits⟩ := MeasuredRescaleWire.unpack_fields decoded
    have fee := RationalFactorTunedResidual.singletonPaidBudgetWork_bound
      (fun _ => catalogue n) A w (by omega : 1 ≤ source.length) fits
    simpa only [singletonBudgetBodyCost, singletonDemandClosureBudget, Nat.add_assoc] using fee

abbrev PackedCatalogue := (n : Nat) → Vector MeasuredEdgeBudgetLookup.Entry (n-1)

/-- The recorded ledger includes the source, stored sum, factor-one guard,
reached demands and closure checks, and a lookup on a supplied packed catalogue. -/
def drawSingletonPaidPreparedWork (catalogue : PackedCatalogue) (source tape : Bits) :
    Option (Σ n, Finset (Edge n) × Bits) × Nat :=
  drawSingletonPaidWithWork
    (fun n => RationalFactorTunedResidual.singletonPaidPreparedWork (fun _ => catalogue n)) source tape

def singletonPreparedWireWorkBudget (n width profileWidth : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n width +
    RationalFactorTunedResidual.singletonPreparedWorkBudget n width profileWidth + 4

private theorem packedEntry_fits_mono {entry : MeasuredEdgeBudgetLookup.Entry} {a b : Nat}
    (fits : entry.fits a) (order : a ≤ b) : entry.fits b := by
  cases entry with
  | never | always => trivial
  | finite budget _ => exact RawNonnegativeRational.Code.bounded_mono fits order

theorem drawSingletonPaidPreparedWork_spec (catalogue : Catalogue) (profileWidth : Nat → Nat)
    (source tape : Bits)
    (entries : ∀ n i, (MeasuredEdgeBudgetLookup.selected
      (MeasuredEdgeBudgetLookup.pack (catalogue n)) i).fits (profileWidth n)) :
    let n := (((MeasuredRescaleWire.unpackPaid source).1.map Sigma.fst).getD 0)
    let drawn := drawSingletonPaidPreparedWork (fun d => MeasuredEdgeBudgetLookup.pack (catalogue d)) source tape
    drawn.1 = drawSingletonPaid catalogue source tape ∧
      drawn.2 ≤ singletonPreparedWireWorkBudget n source.length (profileWidth n) := by
  have parserBound := MeasuredRescaleWire.unpackPaid_paid source
  cases parsed : (MeasuredRescaleWire.unpackPaid source).1 with
  | none =>
    have invalid : MeasuredRescaleWire.unpack source = none := by
      rwa [← MeasuredRescaleWire.unpackPaid_value]
    simp only [drawSingletonPaidPreparedWork, drawSingletonPaidWithWork, parsed,
      drawSingletonPaid, invalid, Option.bind_none, Option.map_none, Option.getD_none,
      singletonPreparedWireWorkBudget, true_and]
    simp only [parsed, Option.map_none, Option.getD_none] at parserBound
    omega
  | some packet =>
    obtain ⟨n,A,w⟩ := packet
    have decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ := by
      rwa [← MeasuredRescaleWire.unpackPaid_value]
    simp only [parsed, Option.map_some, Option.getD_some] at parserBound
    by_cases enough : 2 ≤ n
    · obtain ⟨size, fits⟩ := MeasuredRescaleWire.unpack_fields decoded
      have equal := (RationalFactorTunedResidual.singletonPaidPreparedWork_refines
        (fun _ => catalogue n) A w fits).1.trans
        (RationalFactorTunedResidual.singletonPaidBudgetWork_value (fun _ => catalogue n) A w)
      have metered := RationalFactorTunedResidual.singletonPaidPreparedWork_paid
        (fun _ => catalogue n) A w (by omega : 1 ≤ source.length) fits
        (fun i => packedEntry_fits_mono (entries n i) (le_max_right _ _))
      simp only [drawSingletonPaidPreparedWork, drawSingletonPaidWithWork, parsed, enough, ite_true,
        drawSingletonPaid, decoded, Option.bind_some, Option.map_some, Option.getD_some,
        singletonPreparedWireWorkBudget, equal, true_and]
      omega
    · simp only [drawSingletonPaidPreparedWork, drawSingletonPaidWithWork, parsed, enough, ite_false,
        drawSingletonPaid, decoded, Option.bind_some, Option.map_some, Option.getD_some,
        singletonPreparedWireWorkBudget, true_and]
      omega

theorem drawSingletonPaidPreparedWork_exactProfile (source tape : Bits) :
    let n := (((MeasuredRescaleWire.unpackPaid source).1.map Sigma.fst).getD 0)
    let drawn := drawSingletonPaidPreparedWork
      (fun d => MeasuredEdgeBudgetLookup.pack (UniversalEdgeBudgetProfile.build d)) source tape
    drawn.1 = drawSingletonPaid UniversalEdgeBudgetProfile.build source tape ∧
      drawn.2 ≤ singletonPreparedWireWorkBudget n source.length
        (RationalEdgeBudgetThreshold.thresholdBits n) :=
  drawSingletonPaidPreparedWork_spec UniversalEdgeBudgetProfile.build
    RationalEdgeBudgetThreshold.thresholdBits source tape MeasuredEdgeBudgetLookup.selected_profile_fits

/-- Use the shared factor-one residual and paid masks until an accepted
candidate must be materialized. The input catalogue is already packed. -/
def drawSingletonPaidCompleteWork (catalogue : PackedCatalogue) (source tape : Bits) :
    Option (Σ n, Finset (Edge n) × Bits) × Nat :=
  drawSingletonPaidWithWork
    (fun n => RationalFactorTunedResidual.singletonPaidCompleteWork (fun _ => catalogue n)) source tape

def singletonCompleteWireWorkBudget (n width profileWidth : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n width +
    RationalFactorTunedResidual.singletonCompleteWorkBudget n width profileWidth + 4

theorem drawSingletonPaidCompleteWork_spec (catalogue : Catalogue) (profileWidth : Nat → Nat)
    (source tape : Bits)
    (entries : ∀ n i, (MeasuredEdgeBudgetLookup.selected
      (MeasuredEdgeBudgetLookup.pack (catalogue n)) i).fits (profileWidth n)) :
    let n := (((MeasuredRescaleWire.unpackPaid source).1.map Sigma.fst).getD 0)
    let drawn := drawSingletonPaidCompleteWork (fun d => MeasuredEdgeBudgetLookup.pack (catalogue d)) source tape
    drawn.1 = drawSingletonPaid catalogue source tape ∧
      drawn.2 ≤ singletonCompleteWireWorkBudget n source.length (profileWidth n) := by
  apply drawSingletonPaidWithWork_spec
    (bodyBudget := fun n width => RationalFactorTunedResidual.singletonCompleteWorkBudget n width (profileWidth n))
  · intro n A w vertices decoded
    exact RationalFactorTunedResidual.singletonPaidCompleteWork_value vertices (fun _ => catalogue n) A w
      (MeasuredRescaleWire.unpack_fields decoded).2
  · intro n A w vertices decoded
    obtain ⟨size, fits⟩ := MeasuredRescaleWire.unpack_fields decoded
    exact RationalFactorTunedResidual.singletonPaidCompleteWork_paid (profileWidth := profileWidth n)
      vertices (fun _ => MeasuredEdgeBudgetLookup.pack (catalogue n)) A w
      (by omega : 1 ≤ source.length) fits
      (fun i => packedEntry_fits_mono (entries n i) (le_max_right _ _))

theorem drawSingletonPaidCompleteWork_exactProfile (source tape : Bits) :
    let n := (((MeasuredRescaleWire.unpackPaid source).1.map Sigma.fst).getD 0)
    let drawn := drawSingletonPaidCompleteWork
      (fun d => MeasuredEdgeBudgetLookup.pack (UniversalEdgeBudgetProfile.build d)) source tape
    drawn.1 = drawSingletonPaid UniversalEdgeBudgetProfile.build source tape ∧
      drawn.2 ≤ singletonCompleteWireWorkBudget n source.length
        (RationalEdgeBudgetThreshold.thresholdBits n) :=
  drawSingletonPaidCompleteWork_spec UniversalEdgeBudgetProfile.build
    RationalEdgeBudgetThreshold.thresholdBits source tape MeasuredEdgeBudgetLookup.selected_profile_fits

theorem drawSingletonPaidCompleteWork_value (catalogue : Catalogue) (source tape : Bits) :
    (drawSingletonPaidCompleteWork (fun d => MeasuredEdgeBudgetLookup.pack (catalogue d)) source tape).1 =
      drawSingletonPaid catalogue source tape := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp [drawSingletonPaidCompleteWork, drawSingletonPaidWithWork, MeasuredRescaleWire.unpackPaid_value,
      drawSingletonPaid, decoded]
  | some frame =>
    obtain ⟨n, A, w⟩ := frame
    by_cases vertices : 2 ≤ n
    · have same := RationalFactorTunedResidual.singletonPaidCompleteWork_value vertices
        (fun _ => catalogue n) A w (MeasuredRescaleWire.unpack_fields decoded).2
      simp [drawSingletonPaidCompleteWork, drawSingletonPaidWithWork, MeasuredRescaleWire.unpackPaid_value,
        drawSingletonPaid, decoded, vertices, same]
    · simp [drawSingletonPaidCompleteWork, drawSingletonPaidWithWork, MeasuredRescaleWire.unpackPaid_value,
        drawSingletonPaid, decoded, vertices]

theorem drawSingletonPaidCompleteWork_guard {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 2 ≤ n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits) :
    let W := totalEdgeWeight (graph A) (weights w)
    let result := drawSingletonPaidCompleteWork
      (fun d => MeasuredEdgeBudgetLookup.pack (UniversalEdgeBudgetProfile.build d)) source tape
    result.1.isSome = true ↔ W < 1 ∨ Good A w (RationalFactorTunedResidual.paidEdges A w (efg n W)) := by
  simpa only [drawSingletonPaidCompleteWork_value] using drawSingletonPaid_guard vertices decoded tape

theorem drawSingletonPaidCompleteWork_valid {source tape rest : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (vertices : 2 ≤ n) (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    {cut : Finset (Edge n)}
    (output : (drawSingletonPaidCompleteWork
      (fun d => MeasuredEdgeBudgetLookup.pack (UniversalEdgeBudgetProfile.build d)) source tape).1 =
      some ⟨n,(cut,rest)⟩) :
    let a := efg n (totalEdgeWeight (graph A) (weights w))
    rest = tape ∧ Good A w cut ∧ ∀ e ∈ cut, 1 ≤ 8*(a : ℝ)*(originalWeight A w e : ℝ) := by
  rw [drawSingletonPaidCompleteWork_value] at output
  exact drawSingletonPaid_spec vertices decoded output

end DirectedFlowCutGap.RationalTunableEdgeWire
