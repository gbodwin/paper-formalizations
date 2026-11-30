import DirectedFlowCutGap.RationalZeroContraction
import DirectedFlowCutGap.RationalPositiveArcEdgeFamily
import DirectedFlowCutGap.ExactEdgeWeightPadding

/-! Apply the existing rational instance oracle to the projected graph and
lift every listed cut before the standard bounded fair-tape draw. -/
namespace DirectedFlowCutGap.RationalZeroClassFamily

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalZeroContraction (run pullback pullback_value pullback_cut)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open ExactFlowCutGap (efg)
open BinaryArithmetic

private abbrev Edge (n : ℕ) := Fin n × Fin n

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let Q := run A w
  (RationalPositiveArcEdgeFamily.family Q.adjacency Q.weights).cuts.map (pullback A Q)

theorem cuts_nonempty {n : ℕ} (A : Adjacency n) (w : Weights n) : 0 < (cuts A w).length := by
  simp only [cuts,List.length_map]
  exact RationalPositiveArcEdgeFamily.family_nonempty _ _

theorem cuts_length {n : ℕ} (hn : 0<n) (A : Adjacency n) (w : Weights n) :
    let Q := run A w
    (cuts A w).length ≤ RationalOriginalEdgeFamily.horizon Q.adjacency Q.weights
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℚ≥0) (RationalPositiveArcEdgeFamily.count Q.adjacency Q.weights) := by
  let Q := run A w
  have smaller := ExactFlowCutGap.efg_mono_weight hn (RationalZeroContraction.total_le A w)
  rw [cuts,List.length_map]
  refine (RationalPositiveArcEdgeFamily.length_le_original_factor Q.adjacency Q.weights).trans ?_
  unfold RationalOriginalEdgeFamily.horizon RationalWeakFamily.edgeRounds RationalWeakFamily.edgeMagnitude
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.size_le_size
  apply Nat.ceil_mono
  gcongr

theorem cuts_valid {n : ℕ} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n))
    (listed : X ∈ cuts A w) : Good A w X := by
  let Q := run A w
  obtain ⟨seen,mem,rfl⟩ := List.mem_map.mp listed
  have valid := (RationalPositiveArcEdgeFamily.family_spec Q.adjacency Q.weights).1 seen mem
  have projected : IsIntegralEdgeCut (graph Q.adjacency) seen (edgeThresholdDemands (graph Q.adjacency) (weights Q.weights)) := by
    intro s t demand
    exact valid.2 s t ((RationalEdgeThresholds.demands_iff Q.adjacency Q.weights (s,t)).mpr demand)
  have original := pullback_cut A w seen projected
  refine ⟨by rw [pullback_value]; exact (RationalZeroClasses.partition A w).pullback_subset _,?_⟩
  intro s t listed
  exact original s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp listed)

theorem cuts_marginal {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    ((cuts A w).countP (fun X => decide (e∈X)) : ℝ)/((cuts A w).length : ℝ) ≤
      8*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(weights w e : ℝ) := by
  let Q := run A w
  let P := RationalZeroClasses.partition A w
  let L := (RationalPositiveArcEdgeFamily.family Q.adjacency Q.weights).cuts
  change ((L.map (pullback A Q)).countP (fun X => decide (e∈X)) : ℝ)/((L.map (pullback A Q)).length : ℝ) ≤ _
  rw [List.length_map,List.countP_map]
  by_cases arc : (graph A).Adj e.1 e.2
  · let p := P.project e
    have hits : (fun X => decide (e∈X)) ∘ pullback A Q=(fun X => decide (p∈X)) := by
      funext X
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply,decide_eq_true_eq]
      change e∈pullback A (run A w) X ↔ p∈X
      rw [pullback_value]
      exact (P.mem_pullback X e).trans (and_iff_right arc)
    rw [hits]
    have weight : (originalWeight Q.adjacency Q.weights p : ℝ) ≤ (weights w e : ℝ) := by
      have small := (originalWeight_eq Q.adjacency Q.weights p).trans_le
        (RationalZeroContraction.projected_weight_le A w e arc)
      exact_mod_cast small
    have fact : (efg n (totalEdgeWeight (graph Q.adjacency) (weights Q.weights)) : ℝ) ≤
        (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
      exact_mod_cast ExactFlowCutGap.efg_mono_weight (Nat.zero_lt_of_lt e.1.isLt) (RationalZeroContraction.total_le A w)
    have found := (RationalPositiveArcEdgeFamily.family_spec Q.adjacency Q.weights).2 p
    refine found.trans ?_
    calc
      _ ≤ 8*(weights w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by gcongr
      _ = _ := by ring
  · have absent : (fun X => decide (e∈X)) ∘ pullback A Q=(fun _ => false) := by
      funext X
      apply Bool.eq_false_iff.mpr
      intro chosen
      have found : e∈pullback A (run A w) X := of_decide_eq_true chosen
      rw [pullback_value] at found
      exact arc ((P.mem_pullback X e).mp found).1
    rw [absent,List.countP_false]
    simp only [Function.const_apply,Nat.cast_zero,zero_div]
    positivity

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : Bits) :
    Option ((Option (Finset (Edge n)) × ℕ) × EncodedSolverBits.Tape) :=
  EncodedSolverBits.run (BinaryFamilySampler.choose (cuts A w) trials) tape

theorem draw_used {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : Bits)
    (enough : trials*FairBitWords.width (cuts A w).length ≤ tape.length) :
    ∃ cut paid used, draw A w trials tape = some ((cut,paid),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width (cuts A w).length :=
  BinaryFamilySampler.choose_used _ _ _ enough

theorem draw_valid {n : ℕ} (A : Adjacency n) (w : Weights n) {trials : ℕ} {tape rest : Bits}
    {cut : Finset (Edge n)} {paid used : ℕ}
    (success : draw A w trials tape=some ((some cut,paid),(rest,used))) : Good A w cut := by
  have supported := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary (cuts A w) trials) success
  exact cuts_valid A w cut ((BinaryFamilySampler.choose_supported (cuts A w) trials supported).1 cut (by simp))

theorem draw_law {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) :
    let L := cuts A w
    let bits := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape bits).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none=BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X∈o, e∈X) ≤
        8*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(weights w e : ℝ) := by
  let L := cuts A w
  let bits := trials*FairBitWords.width L.length
  let p := (EncodedSolverBits.fairTape bits).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
  change p none=_ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X∈o, e∈X) ≤ _
  have eq : p=(FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    have h := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
        (BinaryFamilySampler.choose_binary L trials))
    simpa only [p,bits,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,draw] using h
  rw [eq]
  refine ⟨BinaryFamilySampler.choose_failure L (cuts_nonempty A w) trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L (cuts_nonempty A w) trials (fun X => e∈X)]
  have nonneg : (0 : ℝ) ≤ (L.countP (fun X => decide (e∈X)) : ℝ)/(L.length : ℝ) := by positivity
  exact (mul_le_of_le_one_left nonneg (sub_le_self _ ENNReal.toReal_nonneg)).trans (cuts_marginal A w e)

end DirectedFlowCutGap.RationalZeroClassFamily
