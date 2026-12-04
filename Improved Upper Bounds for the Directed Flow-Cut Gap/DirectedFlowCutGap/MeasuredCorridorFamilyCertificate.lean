import DirectedFlowCutGap.StoredCorridorMarginalCount
import DirectedFlowCutGap.StoredCorridorMaskEvaluation
import DirectedFlowCutGap.RationalCheckedCorridorFamily

/-! Check demand closures and exact arc marginals on stored masks. A nonedge
has zero allowance, so the marginal check also certifies actual arc support. -/
namespace DirectedFlowCutGap.MeasuredCorridorFamilyCertificate

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask toCut)
open BinaryRational (Fraction StoredBounded)
open ExactFlowCutGap (efg)

private def allWithWork {α : Type} (test : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true, 0)
  | x :: xs =>
    let reached := test x
    if reached.1 then
      let remaining := allWithWork test xs
      (remaining.1, reached.2 + remaining.2 + 2)
    else (false, reached.2 + 2)

private theorem allWithWork_sound {α : Type} (test : α → Bool × ℕ) (items : List α)
    (accepted : (allWithWork test items).1 = true) : ∀ x ∈ items, (test x).1 = true := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp only [allWithWork] at accepted
    split at accepted
    · rename_i first
      intro y member
      rcases List.mem_cons.mp member with same | later
      · exact same ▸ first
      · exact ih accepted y later
    · contradiction

private theorem allWithWork_complete {α : Type} (test : α → Bool × ℕ) (items : List α)
    (accepted : ∀ x ∈ items, (test x).1 = true) : (allWithWork test items).1 = true := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    have first := accepted x (List.mem_cons_self ..)
    have rest := ih (fun y later => accepted y (List.mem_cons_of_mem _ later))
    simp only [allWithWork, ite_eq_left first, rest]

private theorem allWithWork_paid {α : Type} (test : α → Bool × ℕ) (items : List α) (cap : ℕ)
    (bounded : ∀ x ∈ items, (test x).2 ≤ cap) : (allWithWork test items).2 ≤ items.length * (cap + 2) := by
  induction items with
  | nil => simp [allWithWork]
  | cons x xs ih =>
    have first := bounded x (List.mem_cons_self ..)
    have rest := ih (fun y later => bounded y (List.mem_cons_of_mem _ later))
    simp only [allWithWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

private def storedWeight {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) : Fraction :=
  if A[e.1.val][e.2.val] then w[e.1.val][e.2.val] else BinaryRational.zero

private theorem storedWeight_value {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (BinaryRational.decode (storedWeight A w e)).value = originalWeight A w e := by
  unfold storedWeight originalWeight RationalEdgeDecomposition.weightQ
  split <;> simp [BinaryFractionalWalkOracle.decodeCost, RationalEdgeThresholds.cost]

private theorem storedWeight_fit {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) {width : ℕ}
    (positive : 1 ≤ width) (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    StoredBounded (storedWeight A w e) width := by
  unfold storedWeight
  split
  · exact fit e.1 e.2
  · exact BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored positive

/-- The charge counts the reached closure checks, allowance encoding and
marginal checks. Computing the original demand list has its own cost. -/
def check {n : ℕ} (A : Adjacency n) (w : Weights n) (factor slots : ℕ) (masks : List (Mask n)) : Bool × ℕ :=
  if 0 < masks.length ∧ masks.length ≤ slots then
    let closed := allWithWork (StoredCorridorMaskEvaluation.check A (demands A w)) masks
    if closed.1 then
      let allowance := BinaryNaturalView.encode (16 * factor * masks.length)
      let marginals := allWithWork (fun e =>
        StoredCorridorMarginalCount.check e masks allowance.1 (storedWeight A w e)) (RetainedTapeInput.allPairs n)
      (marginals.1, closed.2 + allowance.2 + marginals.2 + 4)
    else (false, closed.2 + 2)
  else (false, 2)

theorem check_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (factor slots : ℕ) (masks : List (Mask n))
    (accepted : (check A w factor slots masks).1 = true) :
    let cuts := masks.map toCut
    0 < cuts.length ∧ cuts.length ≤ slots ∧ (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  let cuts := masks.map toCut
  let tested := StoredCorridorMaskEvaluation.check A (demands A w)
  let allowed := BinaryNaturalView.encode (16 * factor * masks.length)
  let marginal e := StoredCorridorMarginalCount.check e masks allowed.1 (storedWeight A w e)
  have sizes : 0 < masks.length ∧ masks.length ≤ slots := by
    by_contra refused
    simp only [check, ite_eq_right refused, Bool.false_eq_true] at accepted
  have closed : (allWithWork tested masks).1 = true := by
    by_contra refused
    have no : ¬ (allWithWork (StoredCorridorMaskEvaluation.check A (demands A w)) masks).1 = true := refused
    simp only [check, ite_eq_left sizes, ite_eq_right no, Bool.false_eq_true] at accepted
  have compared : (allWithWork marginal (RetainedTapeInput.allPairs n)).1 = true := by
    simpa only [check, ite_eq_left sizes, ite_eq_left closed, tested, marginal, allowed] using accepted
  have bound (e : Edge n) : (cuts.countP (fun X => decide (e ∈ X)) : ℚ≥0) ≤
      16 * originalWeight A w e * (factor : ℚ≥0) * (cuts.length : ℚ≥0) := by
    have reached := allWithWork_sound marginal _ compared e (RetainedTapeInput.mem_allPairs e)
    have numeric := (StoredCorridorMarginalCount.check_value e masks allowed.1 (storedWeight A w e)).mp reached
    simpa only [allowed, BinaryNaturalView.encode_value, storedWeight_value, Nat.cast_mul, Nat.cast_ofNat,
      cuts, List.length_map, mul_assoc, mul_left_comm, mul_comm] using numeric
  have positive : 0 < cuts.length := by simpa only [cuts, List.length_map] using sizes.1
  refine ⟨positive, by simpa only [cuts, List.length_map] using sizes.2, ?_, fun e => ?_⟩
  · intro X member
    obtain ⟨mask, here, rfl⟩ := List.mem_map.mp member
    refine ⟨?_, ?_⟩
    · intro e selected
      rw [mem_graphEdges]
      by_contra missing
      have none : originalWeight A w e = 0 := by
        have absent : ¬ A[e.1.val][e.2.val] = true := missing
        simp [originalWeight, absent]
      have impossible := bound e
      rw [none, mul_zero, zero_mul, zero_mul] at impossible
      have countPos : 0 < cuts.countP (fun Y => decide (e ∈ Y)) :=
        List.countP_pos_iff.mpr ⟨toCut mask, List.mem_map.mpr ⟨mask, here, rfl⟩, decide_eq_true_eq.mpr selected⟩
      exact (not_lt_of_ge impossible) (by exact_mod_cast countPos)
    · have found := allWithWork_sound tested masks closed mask here
      rw [show tested = StoredCorridorMaskEvaluation.check A (demands A w) from rfl,
        StoredCorridorMaskEvaluation.check_value] at found
      exact (RationalExactEdgeOracle.corridorFeasible_iff A (demands A w) (toCut mask)).mp found
  · rw [div_le_iff₀ (Nat.cast_pos.mpr positive : (0 : ℝ) < cuts.length)]
    exact_mod_cast bound e

theorem check_complete {n : ℕ} (A : Adjacency n) (w : Weights n) (factor slots : ℕ) (masks : List (Mask n))
    (positive : 0 < masks.length) (size : masks.length ≤ slots)
    (valid : ∀ X ∈ masks.map toCut, Good A w X)
    (marginal : ∀ e, (((masks.map toCut).countP (fun X => decide (e ∈ X))) : ℝ) / (masks.length : ℝ) ≤
      16 * (originalWeight A w e : ℝ) * (factor : ℝ)) : (check A w factor slots masks).1 = true := by
  let tested := StoredCorridorMaskEvaluation.check A (demands A w)
  let allowed := BinaryNaturalView.encode (16 * factor * masks.length)
  let compare e := StoredCorridorMarginalCount.check e masks allowed.1 (storedWeight A w e)
  have closed : (allWithWork tested masks).1 = true := by
    apply allWithWork_complete
    intro mask member
    have good := (valid (toCut mask) (List.mem_map.mpr ⟨mask, member, rfl⟩)).2
    exact (StoredCorridorMaskEvaluation.check_value A (demands A w) mask).trans
      ((RationalExactEdgeOracle.corridorFeasible_iff A (demands A w) (toCut mask)).mpr good)
  have allMarginals : (allWithWork compare (RetainedTapeInput.allPairs n)).1 = true := by
    apply allWithWork_complete
    intro e _
    apply (StoredCorridorMarginalCount.check_value e masks allowed.1 (storedWeight A w e)).mpr
    rw [storedWeight_value]
    have real := (div_le_iff₀ (Nat.cast_pos.mpr positive : (0 : ℝ) < masks.length)).mp (marginal e)
    have numeric : (((masks.map toCut).countP (fun X => decide (e ∈ X))) : ℚ≥0) ≤
        16 * (originalWeight A w e : ℚ≥0) * (factor : ℚ≥0) * (masks.length : ℚ≥0) := by
      exact_mod_cast real
    simpa only [allowed, BinaryNaturalView.encode_value, Nat.cast_mul, Nat.cast_ofNat,
      mul_assoc, mul_left_comm, mul_comm] using numeric
  exact (show (check A w factor slots masks).1 = true by
    simp only [check, ite_eq_left (And.intro positive size), ite_eq_left closed, tested, allowed, compare, allMarginals])

/-- Use the verified constant lower bound without evaluating the original factor. -/
theorem check_original {n : ℕ} (A : Adjacency n) (w : Weights n) (slots : ℕ) (masks : List (Mask n))
    (accepted : (check A w (RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) slots masks).1 = true) :
    let cuts := masks.map toCut
    0 < cuts.length ∧ cuts.length ≤ slots ∧ (∀ X ∈ cuts, Good A w X) ∧
      ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨positive, bounded, valid, marginal⟩ := check_sound A w _ slots masks accepted
  have lower : RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) ≤
      efg n (totalEdgeWeight (graph A) (weights w)) := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
    exact RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)
  refine ⟨positive, bounded, valid, fun e => (marginal e).trans ?_⟩
  gcongr

def budget (n slots demandCount width : ℕ) : ℕ :=
  slots * (StoredCorridorMaskEvaluation.checkBudget n demandCount + 2) + 16*(width+1)^2 +
    n*n * (StoredCorridorMarginalCount.budget slots width + 2) + 4

theorem check_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (factor slots : ℕ) (masks : List (Mask n))
    {width : ℕ} (positive : 1 ≤ width) (countFits : masks.length.size ≤ width)
    (allowanceFits : (16 * factor * masks.length).size ≤ width)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (check A w factor slots masks).2 ≤ budget n masks.length (demands A w).length width := by
  let closed := allWithWork (StoredCorridorMaskEvaluation.check A (demands A w)) masks
  let allowance := BinaryNaturalView.encode (16 * factor * masks.length)
  let marginal e := StoredCorridorMarginalCount.check e masks allowance.1 (storedWeight A w e)
  have closurePaid : closed.2 ≤ masks.length * (StoredCorridorMaskEvaluation.checkBudget n (demands A w).length + 2) :=
    allWithWork_paid _ _ _ (fun mask _ => StoredCorridorMaskEvaluation.check_paid A (demands A w) mask)
  have encodingPaid : allowance.2 ≤ 16*(width+1)^2 :=
    (BinaryNaturalView.encode_paid (16 * factor * masks.length)).trans (by gcongr)
  have allowanceWidth : allowance.1.length ≤ width := by
    simpa only [allowance, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len] using allowanceFits
  have pairPaid : (allWithWork marginal (RetainedTapeInput.allPairs n)).2 ≤
      n*n * (StoredCorridorMarginalCount.budget masks.length width + 2) := by
    have reached := allWithWork_paid marginal (RetainedTapeInput.allPairs n) _ (fun e _ =>
      StoredCorridorMarginalCount.check_paid e masks allowance.1 _ positive countFits allowanceWidth
        (storedWeight_fit A w e positive fit))
    simpa only [RetainedTapeInput.allPairs, List.length_ofFn] using reached
  unfold check
  split
  · dsimp only
    split
    · change closed.2 + allowance.2 + (allWithWork marginal (RetainedTapeInput.allPairs n)).2 + 4 ≤ _
      unfold budget
      omega
    · change closed.2 + 2 ≤ _
      unfold budget
      omega
  · unfold budget
    omega

end DirectedFlowCutGap.MeasuredCorridorFamilyCertificate
