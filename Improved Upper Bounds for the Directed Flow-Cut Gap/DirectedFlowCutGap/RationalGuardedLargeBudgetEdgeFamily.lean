import DirectedFlowCutGap.RationalLargeBudgetEdgeFamilyTape
import DirectedFlowCutGap.ExactFourCycleEdgeFactor
import DirectedFlowCutGap.RationalDerivedEdgeFamily

/-! Select the vertex-count family when the rational input budget and proved
small-graph lower bounds certify the original factor. In the other cases use
the original-weight family. Both branches use the same loss coefficient. -/
namespace DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeFamily

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap

private def factorLowerBound (n : ℕ) (W : ℚ≥0) : ℕ :=
  if 4 ≤ n ∧ 1 < W then 2
  else if 3 ≤ n ∧ (3/2 : ℚ≥0) ≤ W then 2
  else if 2 ≤ n ∧ 1 ≤ W then 1 else 0

private theorem factorLowerBound_valid (n : ℕ) (W : ℚ≥0) :
    factorLowerBound n W ≤ efg n (W : ℝ≥0) := by
  unfold factorLowerBound
  split
  · rename_i enough
    exact two_le_efg_of_four_le_of_one_lt enough.1 (by exact_mod_cast enough.2)
  split
  · rename_i enough
    have casted : (((3/2 : ℚ≥0) : ℝ≥0)) ≤ (W : ℝ≥0) := NNRat.cast_le.mpr enough.2
    have mass : (3/2 : ℝ≥0) ≤ (W : ℝ≥0) := by simpa only [NNRat.cast_div,NNRat.cast_ofNat] using casted
    exact two_le_efg_three_half.trans ((efg_mono_vertex_count enough.1 _).trans
      (efg_mono_weight (by omega) mass))
  split
  · rename_i enough
    exact efg_pos_of_big_budget enough.1 (by exact_mod_cast enough.2)
  · exact Nat.zero_le _

private theorem total_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (originalTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (weights w) := by
  simp only [originalTotal,NNRat.cast_sum,RationalEdgeDecomposition.originalWeight_eq]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum]
  exact WeakDecomposition.sum_actualEdgeWeight (graph A) (weights w)

def useLargeBudget {n : ℕ} (A : Adjacency n) (w : Weights n) : Bool :=
  let W := originalTotal A w
  let lower := factorLowerBound n W
  decide (0 < n ∧ 0 < lower ∧ ((n*(n-1) : ℕ) : ℚ≥0) ≤ W*(lower : ℚ≥0))

private theorem useLargeBudget_spec {n : ℕ} (A : Adjacency n) (w : Weights n)
    (accepted : useLargeBudget A w = true) :
    let W := totalEdgeWeight (graph A) (weights w)
    0 < n ∧ 0 < efg n W ∧ ((n*(n-1) : ℕ) : ℝ≥0) ≤ W*(efg n W : ℝ≥0) := by
  obtain ⟨nonempty,positive,enough⟩ := of_decide_eq_true accepted
  let q := originalTotal A w
  have lower := factorLowerBound_valid n q
  have paid : ((n*(n-1) : ℕ) : ℝ≥0) ≤ (q : ℝ≥0)*(factorLowerBound n q : ℝ≥0) := by
    exact_mod_cast enough
  have up : (factorLowerBound n q : ℝ≥0) ≤ (efg n (q : ℝ≥0) : ℝ≥0) := Nat.cast_le.mpr lower
  rw [total_value A w] at lower up paid
  exact ⟨nonempty,positive.trans_le lower,paid.trans (mul_le_mul_of_nonneg_left up bot_le)⟩

def family {n : ℕ} (A : Adjacency n) (w : Weights n) : RationalWeakFamily.History (Edge n) :=
  if useLargeBudget A w then RationalLargeBudgetEdgeFamily.family A w
  else RationalDerivedEdgeFamily.family A w

theorem family_when_selected {n : ℕ} (A : Adjacency n) (w : Weights n)
    (accepted : useLargeBudget A w = true) :
    let L := (family A w).cuts
    0 < L.length ∧ L.length ≤ RationalWeakFamily.edgeRounds n (originalTotal A w) ∧
    (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨nonempty,positive,enough⟩ := useLargeBudget_spec A w accepted
  have spec := RationalLargeBudgetEdgeFamily.family_at_original_factor nonempty (Nat.one_pos)
    A w positive (by simpa only [one_mul] using enough)
  simpa only [family,ite_eq_left accepted,Nat.cast_one,mul_one] using spec

theorem family_spec {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let L := (family A w).cuts
    0 < L.length ∧ (∀ X ∈ L, Good A w X) ∧
    ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  by_cases accepted : useLargeBudget A w = true
  · obtain ⟨nonempty,_,valid,marginal⟩ := family_when_selected A w accepted
    exact ⟨nonempty,valid,marginal⟩
  · simpa only [family,ite_eq_right accepted] using RationalDerivedEdgeFamily.family_spec A w

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : List Bool) :
    Option ((Option (Finset (Edge n)) × ℕ) × EncodedSolverBits.Tape) :=
  EncodedSolverBits.run (BinaryFamilySampler.choose (family A w).cuts trials) tape

theorem draw_used {n : ℕ} (A : Adjacency n) (w : Weights n) (trials : ℕ) (tape : List Bool)
    (enough : trials*FairBitWords.width (family A w).cuts.length ≤ tape.length) :
    ∃ cut paid used, draw A w trials tape = some ((cut,paid),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width (family A w).cuts.length :=
  BinaryFamilySampler.choose_used _ _ _ enough

theorem draw_valid {n : ℕ} (A : Adjacency n) (w : Weights n) {trials : ℕ} {tape rest : List Bool}
    {cut : Finset (Edge n)} {paid used : ℕ}
    (played : draw A w trials tape = some ((some cut,paid),(rest,used))) : Good A w cut := by
  let cuts := (family A w).cuts
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary cuts trials) played
  exact (family_spec A w).2.1 cut ((BinaryFamilySampler.choose_supported cuts trials seen).1 cut (by simp))

theorem draw_law {n : ℕ} (hn : 0<n) (A : Adjacency n) (w : Weights n) (trials : ℕ) :
    let cuts := (family A w).cuts
    let q := trials*FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  dsimp only [draw]
  by_cases accepted : useLargeBudget A w = true
  · obtain ⟨_,positive,enough⟩ := useLargeBudget_spec A w accepted
    have law := RationalLargeBudgetEdgeFamilyTape.draw_law_at_original_factor hn Nat.one_pos A w trials
      positive (by simpa only [one_mul] using enough)
    have chosen : family A w = RationalLargeBudgetEdgeFamily.family A w := ite_eq_left accepted
    rw [chosen]
    simpa only [RationalLargeBudgetEdgeFamilyTape.draw,Nat.cast_one,mul_one] using law
  · have chosen : family A w = RationalDerivedEdgeFamily.family A w := ite_eq_right accepted
    rw [chosen]
    exact RationalDerivedEdgeFamily.draw_law hn A w trials

def certifiedLower {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  factorLowerBound n (originalTotal A w)

theorem certifiedLower_le {n : ℕ} (A : Adjacency n) (w : Weights n) :
    certifiedLower A w ≤ efg n (totalEdgeWeight (graph A) (weights w)) := by
  rw [← total_value A w]
  exact factorLowerBound_valid n (originalTotal A w)

theorem originalTotal_cast {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (originalTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (weights w) :=
  total_value A w

end DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeFamily
