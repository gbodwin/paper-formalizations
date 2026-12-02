import DirectedFlowCutGap.BinaryFamilySampler
import DirectedFlowCutGap.RationalLargeBudgetEdgeFamily

/-! Sample a cut from the executable large-budget family and preserve the
literal unread random tape. -/
namespace DirectedFlowCutGap.RationalLargeBudgetEdgeFamilyTape

open scoped NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (Good originalWeight)
open RationalLargeBudgetEdgeFamily (family family_length family_spec family_at_original_factor)
open ExactFlowCutGap (efg)

variable {n : ℕ}

def draw (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : List Bool) :
    Option ((Option (Finset (Edge n)) × ℕ) × EncodedSolverBits.Tape) :=
  EncodedSolverBits.run (BinaryFamilySampler.choose (family A w).cuts trials) tape

theorem draw_used (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : List Bool)
    (enough : trials*FairBitWords.width (family A w).cuts.length ≤ tape.length) :
    ∃ cut paid used, draw A w trials tape = some ((cut,paid),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width (family A w).cuts.length :=
  BinaryFamilySampler.choose_used _ _ _ enough

theorem draw_valid (hn : 0 < n) (A : Adjacency n) (w : Weights n) {trials : ℕ} {tape rest : List Bool}
    {cut : Finset (Edge n)} {paid used : ℕ}
    (played : draw A w trials tape = some ((some cut,paid),(rest,used))) : Good A w cut := by
  let cuts := (family A w).cuts
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary cuts trials) played
  exact (family_spec hn A w).1 cut ((BinaryFamilySampler.choose_supported cuts trials seen).1 cut (by simp))

theorem draw_law_from_marginal {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat)
    (bound : Edge n → ℝ)
    (marginal : let cuts := (family A w).cuts
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤ bound e) :
    let cuts := (family A w).cuts
    let q := trials * FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ bound e := by
  let cuts := (family A w).cuts
  let q := trials * FairBitWords.width cuts.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have nonempty : 0 < cuts.length := (family_length A w).1
  have eq : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose cuts trials)).map Prod.fst := by
    have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within cuts trials)
        (BinaryFamilySampler.choose_binary cuts trials))
    simpa only [p,q,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,draw] using law
  rw [eq]
  refine ⟨BinaryFamilySampler.choose_failure cuts nonempty trials, fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal cuts nonempty trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginal e)

theorem draw_law_at_original_factor {multiplier : ℕ} (hn : 0 < n) (scale : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (trials : ℕ)
    (positive : 0 < efg n (totalEdgeWeight (graph A) (weights w)))
    (enough : ((n*(n-1) : ℕ) : ℝ≥0) ≤
      totalEdgeWeight (graph A) (weights w)*((multiplier*efg n (totalEdgeWeight (graph A) (weights w)) : ℕ) : ℝ≥0)) :
    let cuts := (family A w).cuts
    let q := trials*FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(multiplier : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) :=
  draw_law_from_marginal A w trials _ (family_at_original_factor hn scale A w positive enough).2.2.2

end DirectedFlowCutGap.RationalLargeBudgetEdgeFamilyTape
