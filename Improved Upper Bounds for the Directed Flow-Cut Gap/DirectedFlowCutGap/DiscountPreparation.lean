import DirectedFlowCutGap.FactorFreeFloorFamily

/-! Keep the actual adjusted matrix chosen by the distance search.
Both the search and the output matrix share the same table. -/
namespace DirectedFlowCutGap.DiscountPreparation

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (arcSet_value)
open RationalClippedThresholdDistance (rows read thresholdDemands_eq)
open RationalPotentialDiscount (realH floor_cast)
open AutomaticDistanceDiscount (Source choose demands found)
open DiscountDistanceHeight (height)
open DiscountAuxiliaryGraph (complete costs)
open VertexDiscountPaths (discount floorAt)
open VertexDiscountFamily (flat twice_floor)
open PotentialDiscountPaths (path_allowance)
open PotentialDiscountFamily (shift bounds_at)

variable {n : ℕ}

def output (A : Adjacency n) (w : Weights n) : Source n → Weights n
  | .flat => RationalVertexDiscount.matrix w
  | .rooted i => RationalPotentialDiscount.matrix (height A (demands A w) i) w

def prepare (A : Adjacency n) (w : Weights n) : Option (Weights n) :=
  let base := originalTotal A w
  let simple := RationalVertexDiscount.matrix w
  if originalTotal A simple ≤ base then some simple else
    let D := demands A w
    let table := rows (complete n) (costs A D)
    let trial := fun i => RationalPotentialDiscount.matrix (read table i) w
    let root := (List.finRange n).find? fun i => decide (originalTotal A (trial i) ≤ base)
    root.map trial

theorem prepare_eq (A : Adjacency n) (w : Weights n) :
    prepare A w = (choose A w).map (output A w) := by
  simp only [prepare,choose,RationalVertexDiscount.accept,decide_eq_true_eq]
  split
  · rfl
  · rw [Option.map_map]
    rfl

structure Ready (A : Adjacency n) (w q : Weights n) : Prop where
  total : originalTotal A q ≤ originalTotal A w
  keep : edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) (weights q)
  bound : ∀ e, weights q e ≤ 2*weights w e ∧ (0 < weights q e → floorAt n ≤ weights q e)

theorem flat_ready (pos : 0 < n) (A : Adjacency n) (w : Weights n)
    (yes : RationalVertexDiscount.accept A w = true) : Ready A w (RationalVertexDiscount.matrix w) := by
  have allow (e : Fin n × Fin n) : floorAt n ≤ discount (flat n) 0 e := by
    simp only [discount,flat,Pi.zero_apply,add_zero,← twice_floor]
    exact le_mul_of_one_le_left bot_le (by norm_num)
  refine ⟨of_decide_eq_true yes,?_,?_⟩
  · rw [RationalVertexDiscount.matrix_eq]
    apply VertexDiscountPaths.preserve
    simp only [flat,Pi.zero_apply,Finset.sum_const,mul_zero,add_zero,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_inv_cancel₀ (by exact_mod_cast pos.ne' : (n : ℝ≥0) ≠ 0)).le
  · rw [RationalVertexDiscount.matrix_eq]
    exact VertexDiscountPaths.bounds pos (weights w) (flat n) 0 allow

theorem shifted_ready (pos : 0 < n) (A : Adjacency n) (w : Weights n) (h : Fin n → ℚ≥0)
    (yes : RationalPotentialDiscount.accept A w h = true) :
    Ready A w (RationalPotentialDiscount.matrix h w) := by
  simp only [RationalPotentialDiscount.accept,RationalPotentialDiscount.steps,
    RationalPotentialDiscount.ordered,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    thresholdDemands_eq,arcSet_value] at yes
  obtain ⟨⟨legal,terminal⟩,mass⟩ := yes
  refine ⟨mass,?_,?_⟩
  · rw [RationalPotentialDiscount.matrix_eq]
    apply PotentialDiscountPaths.preserve
    intro s t demand p
    apply path_allowance p (fun _ => (n : ℝ≥0)⁻¹) (fun _ => 0) (realH h)
    · intro e he
      have fit : floorAt n + realH h e.2 ≤ (n : ℝ≥0)⁻¹ + realH h e.1 := by
        simpa only [realH,NNRat.cast_add,NNRat.cast_inv,NNRat.cast_natCast,floor_cast] using
          (NNRat.cast_le (K:=ℝ≥0)).mpr (legal e he)
      have nonneg : realH h e.2 ≤ (n : ℝ≥0)⁻¹ + realH h e.1 :=
        (le_add_of_nonneg_left bot_le).trans fit
      simp only [discount,add_zero,shift,max_eq_right ((le_tsub_iff_right nonneg).mpr fit),
        tsub_add_cancel_of_le nonneg,le_refl]
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,
        add_zero,mul_inv_cancel₀ (by exact_mod_cast pos.ne' : (n : ℝ≥0) ≠ 0)]
      exact add_le_add le_rfl (NNRat.cast_le.mpr (terminal (s,t) ((demands_iff A w (s,t)).mpr demand)))
  · rw [RationalPotentialDiscount.matrix_eq]
    exact fun e => bounds_at pos (weights w) _ e (le_max_left ..)

theorem ready (pos : 0 < n) {A : Adjacency n} {w q : Weights n}
    (selected : prepare A w = some q) : Ready A w q := by
  rw [prepare_eq,choose] at selected
  split at selected
  · rename_i yes
    cases selected
    exact flat_ready pos A w yes
  · cases hit : AutomaticDistanceDiscount.search A w with
    | none => simp [hit] at selected
    | some i =>
      rw [hit] at selected
      cases selected
      exact shifted_ready pos A w _ (found hit)

end DirectedFlowCutGap.DiscountPreparation
