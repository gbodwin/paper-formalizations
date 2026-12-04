import DirectedFlowCutGap.DistancePotentialCover
import DirectedFlowCutGap.DefaultFamilySampler

/-! A finite-tape draw from an accepted vertex-sized grouped-aligned family. -/
namespace DirectedFlowCutGap.GroupedAlignedDefaultDraw

open scoped BigOperators NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open DistancePotentialCover.Grouped (edgeCheckedAlignedFamily edgeCheckedAlignedFamily_sound)
open FiniteAmplification (probability probability_eq_sum)
open ExactFlowCutGap (efg)

abbrev Result (n : Nat) := (Finset (Edge n) × Bool) × EncodedSolverBits.Tape

private theorem positive {n : Nat} {A : Adjacency n} {w : Weights n} {cuts : List (Finset (Edge n))}
    (selected : edgeCheckedAlignedFamily A w = some cuts) : 0 < cuts.length :=
  (edgeCheckedAlignedFamily_sound A w selected).1 ▸ Nat.zero_lt_succ n

def tapeBudget (n : Nat) : Nat := DefaultFamilySampler.tapeBudget (n+1)

/-- The outer option records whether the input passed the structural guard. -/
def draw {n : Nat} (A : Adjacency n) (w : Weights n) (tape : Bits) : Option (Option (Result n)) :=
  match selected : edgeCheckedAlignedFamily A w with
  | none => none
  | some cuts => some (DefaultFamilySampler.draw cuts (positive selected) tape)

theorem draw_selected {n : Nat} {A : Adjacency n} {w : Weights n} {cuts : List (Finset (Edge n))}
    (selected : edgeCheckedAlignedFamily A w = some cuts) (tape : Bits) :
    draw A w tape = some (DefaultFamilySampler.draw cuts (positive selected) tape) := by
  unfold draw
  split
  · rename_i refused
    simp only [selected, reduceCtorEq] at refused
  · rename_i found same
    rw [selected] at same
    obtain rfl := Option.some.inj same
    rfl

private theorem good_of_member {n : Nat} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Edge n))} (selected : edgeCheckedAlignedFamily A w = some cuts)
    {X : Finset (Edge n)} (member : X ∈ cuts) : Good A w X := by
  obtain ⟨edges, covered⟩ := (edgeCheckedAlignedFamily_sound A w selected).2.1 X member
  exact ⟨edges,fun s t h => covered s t ((demands_iff A w (s,t)).mp h)⟩

theorem draw_enough {n : Nat} {A : Adjacency n} {w : Weights n} {cuts : List (Finset (Edge n))}
    (selected : edgeCheckedAlignedFamily A w = some cuts) (tape : Bits) (enough : tapeBudget n ≤ tape.length) :
    ∃ X defaulted used, draw A w tape = some (some ((X,defaulted),(tape.drop used,used))) ∧
      Good A w X ∧ used ≤ tapeBudget n := by
  have length := (edgeCheckedAlignedFamily_sound A w selected).1
  have budget : DefaultFamilySampler.tapeBudget cuts.length = tapeBudget n :=
    congrArg DefaultFamilySampler.tapeBudget length
  obtain ⟨X,defaulted,used,result,used_le⟩ :=
    DefaultFamilySampler.draw_enough cuts (positive selected) tape (budget ▸ enough)
  exact ⟨X,defaulted,used,by rw [draw_selected selected,result],
    good_of_member selected (DefaultFamilySampler.draw_member cuts (positive selected) result),budget ▸ used_le⟩

private theorem count_get {A : Type} (rows : List A) (P : A → Prop) [DecidablePred P] :
    (∑ i : Fin rows.length, if P (rows.get i) then (1 : ℕ) else 0) =
      rows.countP (fun x => decide (P x)) := by
  induction rows with
  | nil => simp
  | cons a tail ih =>
    simp only [List.length_cons,List.countP_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero,List.get_cons_succ',ih,decide_eq_true_eq,Nat.add_comm]
    split <;> simp_all

private theorem uniform_marginal {A : Type} (rows : List A) (nonempty : 0 < rows.length)
    (P : A → Prop) [DecidablePred P] :
    probability (FiniteDrawTrees.uniformDraw rows.length nonempty) (fun i => P (rows.get i)) =
      (rows.countP (fun x => decide (P x)) : ℝ) / (rows.length : ℝ) := by
  have each (i : Fin rows.length) :
      (if P (rows.get i) then ((rows.length : ℝ)⁻¹) else 0) =
        ((if P (rows.get i) then 1 else 0 : ℕ) : ℝ)*(rows.length : ℝ)⁻¹ := by
    split <;> simp_all
  unfold FiniteDrawTrees.uniformDraw
  rw [probability_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp_rw [each]
  rw [← Finset.sum_mul,← Nat.cast_sum,count_get,div_eq_mul_inv]

noncomputable def law {n : Nat} (A : Adjacency n) (w : Weights n) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape (tapeBudget n)).map fun tape =>
    (draw A w tape).join.map fun outcome => outcome.1.1

private theorem law_eq {n : Nat} {A : Adjacency n} {w : Weights n} {cuts : List (Finset (Edge n))}
    (selected : edgeCheckedAlignedFamily A w = some cuts) :
    law A w = (EncodedSolverBits.fairTape (DefaultFamilySampler.tapeBudget cuts.length)).map
      (fun tape => (DefaultFamilySampler.draw cuts (positive selected) tape).map (fun outcome => outcome.1.1)) := by
  have length := (edgeCheckedAlignedFamily_sound A w selected).1
  simp only [law, draw_selected selected, Option.join_some]
  rw [show tapeBudget n = DefaultFamilySampler.tapeBudget cuts.length from congrArg _ length.symm]

theorem law_no_failure {n : Nat} {A : Adjacency n} {w : Weights n} {cuts : List (Finset (Edge n))}
    (selected : edgeCheckedAlignedFamily A w = some cuts) : law A w none = 0 := by
  by_contra nonzero
  have supported := (PMF.mem_support_iff _ _).mpr nonzero
  rw [law_eq selected, DefaultFamilySampler.fairTape_value_law, PMF.mem_support_map_iff] at supported
  obtain ⟨i,_,impossible⟩ := supported
  exact Option.some_ne_none (cuts.get i) impossible

theorem law_marginal {n : Nat} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Edge n))} (selected : edgeCheckedAlignedFamily A w = some cuts) (e : Edge n) :
    probability (law A w) (fun out => out.elim False (fun X => e ∈ X)) ≤
      16*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨length,valid,marginal⟩ := edgeCheckedAlignedFamily_sound A w selected
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  have cost : (cuts.countP (fun X => decide (e ∈ X)) : ℝ) ≤
      (cuts.length : ℝ)*(8*(originalWeight A w e : ℝ)*(α : ℝ)) := by
    by_cases actual : e ∈ graphEdges (graph A)
    · have weight := originalWeight_eq A w e
      rw [actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual)] at weight
      have cap : (cuts.countP (fun X => decide (e ∈ X)) : ℝ) ≤
          (n+1 : ℕ)*(8*(α : ℝ))*weights w e := by exact_mod_cast marginal e actual
      rw [length]
      have weightReal : (originalWeight A w e : ℝ) = (weights w e : ℝ) := by
        exact congrArg (fun q : ℝ≥0 => (q : ℝ)) weight
      rw [weightReal]
      exact cap.trans_eq (by ring)
    · have noMem : ∀ X ∈ cuts, ¬ e ∈ X := by
        intro X inside found
        exact actual ((valid X inside).1 found)
      have zero : cuts.countP (fun X => decide (e ∈ X)) = 0 :=
        List.countP_eq_zero.mpr (fun X inside => by simpa only [decide_eq_true_eq] using noMem X inside)
      rw [zero, Nat.cast_zero]
      positivity
  have event := DefaultFamilySampler.fairTape_event cuts (positive selected) (fun X => e ∈ X)
  rw [uniform_marginal cuts (positive selected) (fun X => e ∈ X)] at event
  have lengthPos : (0 : ℝ) < cuts.length := by exact_mod_cast positive selected
  have ratio := (div_le_iff₀ lengthPos).mpr (cost.trans_eq (mul_comm _ _))
  rw [law_eq selected]
  refine event.trans ((mul_le_mul_of_nonneg_left ratio (by norm_num)).trans_eq ?_)
  change 2 * (8 * (originalWeight A w e : ℝ) * (α : ℝ)) = 16 * (originalWeight A w e : ℝ) * (α : ℝ)
  ring

end DirectedFlowCutGap.GroupedAlignedDefaultDraw
