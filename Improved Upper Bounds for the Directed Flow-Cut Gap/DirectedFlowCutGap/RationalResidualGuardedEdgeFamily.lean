import DirectedFlowCutGap.RationalResidualBudgetEdgeFamily
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeFamily

/-! Select a singleton or a vertex-count family using the original rational
budget and the weight remaining after paid heavy arcs are removed. -/
namespace DirectedFlowCutGap.RationalResidualGuardedEdgeFamily

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le originalTotal_cast)
open RationalResidualBudgetEdgeFamily (heavy residualTotal)
open ExactFlowCutGap (efg)

def singleton {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  if originalTotal A w < 1 then some ∅
  else
    let lower := certifiedLower A w
    if residualTotal A w lower < 1 then some (heavy A w lower) else none

theorem singleton_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (chosen : singleton A w = some X) :
    Good A w X ∧ ∀ e, (if e ∈ X then (1 : ℝ) else 0) ≤
      2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  by_cases small : originalTotal A w < 1
  · have empty : (∅ : Finset (Edge n)) = X := by
      simpa only [singleton,ite_eq_left small,Option.some.injEq] using chosen
    have total : totalEdgeWeight (graph A) (weights w) < 1 := by
      rw [← originalTotal_cast A w]
      exact_mod_cast small
    rw [← empty]
    refine ⟨⟨Finset.empty_subset _,fun s t demand => ?_⟩,fun e => ?_⟩
    · exact TinyEdgePreprocessing.empty_cut_of_total_lt_one (graph A) (weights w) total s t
        ((demands_iff A w (s,t)).mp demand)
    · simp only [Finset.notMem_empty,ite_false]
      positivity
  · by_cases remaining : residualTotal A w (certifiedLower A w) < 1
    · have same : heavy A w (certifiedLower A w) = X := by
        simpa only [singleton,ite_eq_right small,ite_eq_left remaining,Option.some.injEq] using chosen
      rw [← same]
      exact RationalResidualBudgetEdgeFamily.heavy_spec A w (certifiedLower_le A w) remaining
    · simp only [singleton,ite_eq_right small,ite_eq_right remaining,reduceCtorEq] at chosen

def useResidualBudget {n : ℕ} (A : Adjacency n) (w : Weights n) : Bool :=
  decide (0<n ∧ residualTotal A w (certifiedLower A w) ≤ originalTotal A w)

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  match singleton A w with
  | some X => [X]
  | none =>
    if useResidualBudget A w then (RationalLargeBudgetEdgeFamily.family A w).cuts
    else (RationalGuardedLargeBudgetEdgeFamily.family A w).cuts

private theorem forResidual {n : ℕ} (A : Adjacency n) (w : Weights n)
    (selected : useResidualBudget A w = true) :
    let L := (RationalLargeBudgetEdgeFamily.family A w).cuts
    0 < L.length ∧ L.length ≤ RationalWeakFamily.edgeRounds n (originalTotal A w) ∧
      (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) :=
  let h : 0<n ∧ residualTotal A w (certifiedLower A w) ≤ originalTotal A w :=
    of_decide_eq_true selected
  RationalResidualBudgetEdgeFamily.family_at_original_factor h.1 A w (certifiedLower_le A w) h.2

theorem cuts_compact {n : ℕ} (A : Adjacency n) (w : Weights n)
    (selected : (singleton A w).isSome ∨ useResidualBudget A w = true ∨
      RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w = true) :
    (cuts A w).length ≤ RationalWeakFamily.edgeRounds n (originalTotal A w) := by
  cases found : singleton A w with
  | some X =>
    simp only [cuts,found,List.length_singleton]
    exact Nat.succ_le_of_lt (RationalWeakFamily.edgeRounds_pos n (originalTotal A w))
  | none =>
    by_cases residual : useResidualBudget A w = true
    · simpa only [cuts,found,ite_eq_left residual] using (forResidual A w residual).2.1
    · have enough : RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w = true := by
        simpa only [found,Option.isSome_none,Bool.false_eq_true,false_or,residual] using selected
      simpa only [cuts,found,ite_eq_right residual] using
        (RationalGuardedLargeBudgetEdgeFamily.family_when_selected A w enough).2.1

theorem cuts_spec {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let L := cuts A w
    0 < L.length ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  dsimp only
  cases found : singleton A w with
  | some X =>
    obtain ⟨valid,cap⟩ := singleton_spec A w found
    simp only [cuts,found,List.length_singleton,Nat.zero_lt_one,true_and,List.mem_singleton]
    refine ⟨fun Y same => same.symm ▸ valid,fun e => ?_⟩
    have count : (([X].countP (fun Y => decide (e ∈ Y)) : ℕ) : ℝ) =
        if e ∈ X then 1 else 0 := by
      by_cases member : e ∈ X <;> simp [member]
    rw [count,Nat.cast_one,div_one]
    have scale : (2 : ℝ)*(originalWeight A w e : ℝ) ≤ 8*(originalWeight A w e : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (NNRat.cast_nonneg _)
    exact (cap e).trans (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _))
  | none =>
    by_cases residual : useResidualBudget A w = true
    · obtain ⟨positive,_,valid,cap⟩ := forResidual A w residual
      simpa only [cuts,found,ite_eq_left residual] using And.intro positive (And.intro valid cap)
    · simpa only [cuts,found,ite_eq_right residual] using
        RationalGuardedLargeBudgetEdgeFamily.family_spec A w

def drawSingle {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : List Bool) :
    Option (Finset (Edge n) × List Bool) :=
  (singleton A w).map fun X => (X,tape)

theorem drawSingle_spec {n : ℕ} (A : Adjacency n) (w : Weights n)
    {tape suffix : List Bool} {X : Finset (Edge n)} (found : drawSingle A w tape = some (X,suffix)) :
    suffix=tape ∧ Good A w X ∧ ∀ e, (if e ∈ X then (1 : ℝ) else 0) ≤
      2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  cases chosen : singleton A w with
  | none => simp only [drawSingle,chosen,Option.map_none,reduceCtorEq] at found
  | some Y =>
    simp only [drawSingle,chosen,Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
    obtain ⟨same,tapeEq⟩ := found
    subst X
    exact ⟨tapeEq.symm,singleton_spec A w chosen⟩

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : List Bool) :
    Option ((Option (Finset (Edge n)) × ℕ) × EncodedSolverBits.Tape) :=
  EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape

theorem draw_used {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : List Bool)
    (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ cut paid used, draw A w trials tape = some ((cut,paid),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width (cuts A w).length :=
  BinaryFamilySampler.choose_used _ _ _ enough

theorem draw_valid {n : ℕ} (A : Adjacency n) (w : Weights n) {trials : ℕ}
    {tape rest : List Bool} {cut : Finset (Edge n)} {paid used : ℕ}
    (played : draw A w trials tape = some ((some cut,paid),(rest,used))) : Good A w cut := by
  let L := cuts A w
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials) played
  exact (cuts_spec A w).2.1 cut ((BinaryFamilySampler.choose_supported L trials seen).1 cut (by simp))

theorem draw_law {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) :
    let L := cuts A w
    let q := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let L := cuts A w
  let q := trials*FairBitWords.width L.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have specs := cuts_spec A w
  have eq : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
        (BinaryFamilySampler.choose_binary L trials))
    simpa only [p,q,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,draw,L] using law
  rw [eq]
  refine ⟨BinaryFamilySampler.choose_failure L specs.1 trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L specs.1 trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) := by
    positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (specs.2.2 e)

end DirectedFlowCutGap.RationalResidualGuardedEdgeFamily
