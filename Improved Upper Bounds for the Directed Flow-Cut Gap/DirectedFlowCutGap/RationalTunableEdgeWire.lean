import DirectedFlowCutGap.RationalTunableEdgeFamily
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

private theorem lawOfPrepared {n : Nat} (H : RationalWeakFamily.History (Edge n)) (trials : Nat)
    (sampler : Bits → Option (Σ m, Draw m)) (ceiling : Edge n → ℝ)
    (visible : ∀ tape, sampler tape = some ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape⟩)
    (positive : 0 < H.cuts.length)
    (marginal : ∀ e, (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) ≤ ceiling e) :
    let q := trials * FairBitWords.width H.cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (sampler tape))
    p none = BoundedBitRejection.law H.cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ ceiling e := by
  let q := trials * FairBitWords.width H.cuts.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (sampler tape))
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have observe (tape : Bits) : cutOutput n (sampler tape) =
      ((EncodedSolverBits.run (BinaryFamilySampler.choose H.cuts trials) tape).map (fun r => r.1.1)).join := by
    simp [visible tape,cutOutput]
  have eq : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose H.cuts trials)).map Prod.fst := by
    have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within H.cuts trials)
        (BinaryFamilySampler.choose_binary H.cuts trials))
    simp only [p,q,observe]
    simpa only [PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some] using law
  rw [eq]
  refine ⟨BinaryFamilySampler.choose_failure H.cuts positive trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal H.cuts positive trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) := by positivity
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
  exact lawOfPrepared H trials (draw UniversalEdgeBudgetProfile.build k source trials) _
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
  exact lawOfPrepared H trials (drawActual UniversalEdgeBudgetProfile.build k source trials) _
    (drawActual_prepared prepared trials) spec.1 spec.2.2.2

end DirectedFlowCutGap.RationalTunableEdgeWire
