import DirectedFlowCutGap.HalfConflictFactor
import DirectedFlowCutGap.ConflictParity
import DirectedFlowCutGap.PaidOriginalDemandFactor

/-! A closure-based exact factor on the uniform half-weight class in which
no genuine two-step walk has a direct shortcut. -/
namespace DirectedFlowCutGap.RationalHalfConflictFactor

open scoped BigOperators NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalEdgeDecomposition (originalWeight originalWeight_eq)
open RationalInstanceEdgeFactor (least least_valid least_le_of_factor emptyCutAccepted_iff emptyCutAccepted_zero)

private def pairs {n : ℕ} (A : Adjacency n) : Finset (Edge n × Edge n) :=
  (arcSet A ×ˢ arcSet A).filter (fun p => p.1.2 = p.2.1 ∧ p.1.1 ≠ p.2.2)

private theorem pairs_eq {n : ℕ} (A : Adjacency n) : pairs A = HalfConflictFactor.twoStepConflicts (graph A) := by
  simp only [pairs, arcSet_value, HalfConflictFactor.twoStepConflicts]

private def checked {n : ℕ} (A : Adjacency n) (w : Weights n) (P : Finset (Edge n × Edge n)) : Bool :=
  decide (∀ e ∈ arcSet A, originalWeight A w e = 1 / 2) &&
    decide (∀ p ∈ P, A[p.1.1.val][p.2.2.val] = false)

private theorem checked_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (h : checked A w (pairs A) = true) :
    (∀ e ∈ graphEdges (graph A), weights w e = 1 / 2) ∧
    (∀ s u t, s ≠ t → (graph A).Adj s u → (graph A).Adj u t → ¬ (graph A).Adj s t) := by
  simp only [checked, Bool.and_eq_true] at h
  have isHalf : ∀ e ∈ arcSet A, originalWeight A w e = 1 / 2 := of_decide_eq_true h.1
  have absent : ∀ p ∈ pairs A, A[p.1.1.val][p.2.2.val] = false := of_decide_eq_true h.2
  constructor
  · intro e actual
    have half : originalWeight A w e = 1 / 2 := isHalf e (arcSet_value A ▸ actual)
    have cast := congrArg (fun x : ℚ≥0 => (x : ℝ≥0)) half
    rw [originalWeight_eq, actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual)] at cast
    norm_num at cast
    exact cast
  · intro s u t different first second shortcut
    have member : ((s,u),(u,t)) ∈ pairs A := Finset.mem_filter.mpr ⟨
      Finset.mem_product.mpr ⟨(arcSet_value A).symm ▸ (mem_graphEdges _ _).mpr first,
        (arcSet_value A).symm ▸ (mem_graphEdges _ _).mpr second⟩, rfl, different⟩
    have noShortcut := absent _ member
    have cell : A[s.val][t.val] = true := shortcut
    rw [cell] at noShortcut
    cases noShortcut

private def numberedPairs {n : ℕ} (P : Finset (Edge n × Edge n)) : Finset (ConflictParity.Pair (n*n)) :=
  P.image fun p => (finProdFinEquiv p.1,finProdFinEquiv p.2)

private theorem factor_one_test {n : ℕ} (A : Adjacency n) (w : Weights n)
    (h : checked A w (pairs A) = true) :
    ConflictParity.accepts (numberedPairs (pairs A)) = true ↔
      HasEdgeRoundingFactor (graph A) (weights w) 1 := by
  obtain ⟨half,free⟩ := checked_spec A w h
  rw [ConflictParity.accepts_iff, HalfConflictFactor.factor_one_iff_twoStep _ _ half free, ← pairs_eq]
  constructor
  · rintro ⟨color,proper⟩
    refine ⟨(arcSet A).filter (fun e => color (finProdFinEquiv e) = 1), ?_, ?_⟩
    · rw [← arcSet_value]
      exact Finset.filter_subset _ _
    · intro p member
      have actual := Finset.mem_product.mp (Finset.mem_filter.mp member).1
      have colors := proper _ (Finset.mem_image_of_mem _ member)
      simp only [Finset.mem_filter, actual.1, actual.2, true_and] at ⊢
      simp only [Fin.ext_iff] at colors ⊢
      omega
  · rintro ⟨X,actual,cuts⟩
    classical
    let color : Fin (n*n) → Fin 2 := fun i => if finProdFinEquiv.symm i ∈ X then 1 else 0
    refine ⟨color, fun p member => ?_⟩
    obtain ⟨q,conflict,rfl⟩ := Finset.mem_image.mp member
    have split := cuts q conflict
    simp only [color, finProdFinEquiv.symm_apply_apply]
    by_cases first : q.1 ∈ X
    · have second : q.2 ∉ X := split.mp first
      simp [first,second]
    · have second : q.2 ∈ X := by by_contra absent; exact first (split.mpr absent)
      simp [first,second]

private theorem zero_test {n : ℕ} (A : Adjacency n) (w : Weights n)
    (h : checked A w (pairs A) = true) : pairs A = ∅ ↔ least A w = 0 := by
  obtain ⟨half,free⟩ := checked_spec A w h
  rw [← emptyCutAccepted_zero, emptyCutAccepted_iff, HalfConflictFactor.valid_iff_twoStep _ _ half free, ← pairs_eq]
  simp [Finset.eq_empty_iff_forall_notMem]

private theorem factor_two {n : ℕ} (A : Adjacency n) (w : Weights n)
    (half : ∀ e ∈ graphEdges (graph A), weights w e = 1 / 2) :
    HasEdgeRoundingFactor (graph A) (weights w) 2 := by
  let G := graph A
  let paid := graphEdges G
  have fits : ∀ e ∈ paid, 1 ≤ (2 : ℝ) * ((weights w e : ℝ≥0) : ℝ) := by
    intro e member
    norm_num [half e member, NNReal.coe_div]
  apply (PaidOriginalDemandFactor.residual_iff G (weights w) 2 (by norm_num) paid (fun _ h => h) fits).mpr
  intro c
  refine ⟨∅,Finset.empty_subset _,?_,?_⟩
  · intro s t demand path
    have different : s ≠ t := by
      intro same
      subst t
      have far : (1 : ℝ≥0∞) ≤ edgeDistance G (weights w) s s := demand
      rw [edgeDistance_self] at far
      norm_num at far
    have walk := (nonempty_simplePath_iff_directedWalk (G := edgeDeletedGraph G paid) (s := s) (t := t)).mp ⟨path⟩
    obtain ⟨route⟩ := walk
    exfalso
    cases route with
    | refl => exact different rfl
    | cons h _ => exact h.2 ((mem_graphEdges G _).mpr h.1)
  · simp only [edgeCutCost,Finset.filter_empty,Finset.sum_empty,NNReal.coe_zero]
    positivity

/-- Recognize the shortcut-free uniform half-weight class and decide its
least exact integer factor using one conflict-graph closure. -/
def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : Option ℕ :=
  let P := pairs A
  if checked A w P then
    if P = ∅ then some 0
    else if ConflictParity.accepts (numberedPairs P) then some 1 else some 2
  else none

theorem evaluate_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {k : ℕ}
    (accepted : evaluate A w = some k) : least A w = k := by
  unfold evaluate at accepted
  dsimp only at accepted
  split at accepted
  · rename_i valid
    by_cases empty : pairs A = ∅
    · rw [ite_eq_left empty] at accepted
      cases accepted
      exact (zero_test A w valid).mp empty
    · rw [ite_eq_right empty] at accepted
      have positive : 1 ≤ least A w := Nat.one_le_iff_ne_zero.mpr fun zero => empty ((zero_test A w valid).mpr zero)
      split at accepted
      · rename_i twoColors
        cases accepted
        have one : HasEdgeRoundingFactor (graph A) (weights w) (1 : ℕ) := by
          simpa only [Nat.cast_one] using (factor_one_test A w valid).mp twoColors
        exact le_antisymm (least_le_of_factor A w 1 one) positive
      · rename_i noColor
        cases accepted
        have upper : least A w ≤ 2 := least_le_of_factor A w 2 (factor_two A w (checked_spec A w valid).1)
        have notOne : least A w ≠ 1 := by
          intro eq
          have factor := least_valid A w
          rw [eq, Nat.cast_one] at factor
          exact noColor ((factor_one_test A w valid).mpr factor)
        omega
  · cases accepted

/-- Pay for unit-or-longer arcs before checking the half-weight class.
This preserves the zero branch and clamps a nonempty instance at one. -/
def evaluateAfterUnitPayment {n : ℕ} (A : Adjacency n) (w : Weights n) : Option ℕ :=
  if RationalInstanceEdgeFactor.emptyCutAccepted A w then some 0
  else (evaluate (PaidOriginalDemandFactor.unitResidual A w) w).map (max 1)

theorem evaluateAfterUnitPayment_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {k : ℕ}
    (accepted : evaluateAfterUnitPayment A w = some k) : least A w = k := by
  unfold evaluateAfterUnitPayment at accepted
  split at accepted
  · rename_i empty
    cases accepted
    exact (emptyCutAccepted_zero A w).mp empty
  · rename_i requiresCut
    obtain ⟨residual, found, rfl⟩ := Option.map_eq_some_iff.mp accepted
    have original := (PaidOriginalDemandFactor.evaluate_eq A w).symm
    simp only [PaidOriginalDemandFactor.evaluate, ite_eq_right requiresCut,
      RationalCheckedReplacementFactor.evaluate_eq, evaluate_spec _ _ found] at original
    exact original

end DirectedFlowCutGap.RationalHalfConflictFactor
