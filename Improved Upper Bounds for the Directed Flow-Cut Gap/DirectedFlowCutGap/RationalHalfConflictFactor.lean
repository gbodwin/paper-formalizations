import DirectedFlowCutGap.HalfConflictFactor
import DirectedFlowCutGap.ConflictParity
import DirectedFlowCutGap.HalfWeightScan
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

private def arcs {n : ℕ} (A : Adjacency n) : List (Edge n) :=
  RetainedTapeInput.activeList A

private theorem mem_arcs {n : ℕ} (A : Adjacency n) (e : Edge n) :
    e ∈ arcs A ↔ e ∈ arcSet A := by
  rw [arcs, RetainedTapeInput.mem_activeList, RetainedGridState.mem_remainingSet,
    arcSet_value, mem_graphEdges]
  rfl

private theorem arcs_card {n : ℕ} (A : Adjacency n) : (arcs A).length = (arcSet A).card := by
  have arcs_set : (arcs A).toFinset = arcSet A := by
    ext e
    simp only [List.mem_toFinset, mem_arcs]
  rw [← arcs_set]
  exact (List.toFinset_card_of_nodup (RetainedTapeInput.activeList_nodup A)).symm

private def followers {n : ℕ} (A : Adjacency n) (e : Edge n) : List (Fin n) :=
  (List.finRange n).filter fun t => decide (e.1 ≠ t) && A[e.2.val][t.val]

private def conflicts {n : ℕ} (A : Adjacency n) (edges : List (Edge n)) : List (Edge n × Edge n) :=
  edges.flatMap fun e => (followers A e).map (fun t => (e, (e.2, t)))

private theorem mem_conflicts {n : ℕ} (A : Adjacency n) (p : Edge n × Edge n) :
    p ∈ conflicts A (arcs A) ↔
      p.1 ∈ arcSet A ∧ p.2 ∈ arcSet A ∧ p.1.2 = p.2.1 ∧ p.1.1 ≠ p.2.2 := by
  rcases p with ⟨⟨s,u⟩,⟨v,t⟩⟩
  simp only [conflicts, List.mem_flatMap, List.mem_map, followers, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, mem_arcs, Prod.mk.injEq]
  have secondArc : (v,t) ∈ arcSet A ↔ A[v.val][t.val] = true := by
    rw [arcSet_value, mem_graphEdges]
    rfl
  rw [secondArc]
  change (∃ e : Edge n, e ∈ arcSet A ∧ ∃ x : Fin n,
    (e.1 ≠ x ∧ A[e.2.val][x.val] = true) ∧ e = (s,u) ∧ e.2 = v ∧ x = t) ↔ _
  constructor
  · rintro ⟨e, first, x, ⟨different, second⟩, rfl, rfl, rfl⟩
    exact ⟨first, second, rfl, different⟩
  · rintro ⟨first, second, rfl, different⟩
    exact ⟨(s,u), first, t, ⟨different, second⟩, rfl, rfl, rfl⟩

private def pairs {n : ℕ} (A : Adjacency n) : Finset (Edge n × Edge n) :=
  (conflicts A (arcs A)).toFinset

private theorem mem_pairs {n : ℕ} (A : Adjacency n) (p : Edge n × Edge n) :
    p ∈ pairs A ↔ p.1 ∈ arcSet A ∧ p.2 ∈ arcSet A ∧ p.1.2 = p.2.1 ∧ p.1.1 ≠ p.2.2 := by
  rw [pairs, List.mem_toFinset, mem_conflicts]

private theorem pairs_eq {n : ℕ} (A : Adjacency n) : pairs A = HalfConflictFactor.twoStepConflicts (graph A) := by
  ext p
  simp [mem_pairs, HalfConflictFactor.twoStepConflicts, arcSet_value, and_assoc]

/-- Check the actual arc weights using stored binary fractions. The result
records the reached matrix reads and comparisons after forming the arc list. -/
def weightGuardWithWork {n : ℕ} (A : Adjacency n) (w : Weights n) : Bool × ℕ :=
  HalfWeightScan.check w (arcs A)

theorem weightGuardWithWork_paid {n fieldWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (fits : ∀ e ∈ arcSet A, BinaryRational.StoredBounded w[e.1.val][e.2.val] fieldWidth) :
    (weightGuardWithWork A w).2 ≤ HalfWeightScan.checkBudget (arcSet A).card n.size fieldWidth := by
  have work := HalfWeightScan.check_paid w (arcs A) (fun e actual => fits e ((mem_arcs A e).mp actual))
  rw [arcs_card] at work
  exact work

private def noShortcuts {n : ℕ} (A : Adjacency n) (P : List (Edge n × Edge n)) : Bool :=
  P.all fun p => !A[p.1.1.val][p.2.2.val]

theorem weightGuardWithWork_iff {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (weightGuardWithWork A w).1 = true ↔ ∀ e ∈ arcSet A, originalWeight A w e = 1 / 2 := by
  rw [weightGuardWithWork, HalfWeightScan.check_value]
  have actualWeight (e : Edge n) (actual : e ∈ arcSet A) :
      originalWeight A w e = (BinaryRational.decode w[e.1.val][e.2.val]).value := by
    have adjacent : A[e.1.val][e.2.val] = true :=
      (mem_graphEdges (graph A) e).mp (arcSet_value A ▸ actual)
    rcases e with ⟨u,v⟩
    rw [originalWeight, ite_eq_left adjacent]
    rfl
  constructor
  · intro half e actual
    rw [actualWeight e actual]
    exact half e ((mem_arcs A e).mpr actual)
  · intro half e actual
    have edge := (mem_arcs A e).mp actual
    rw [← actualWeight e edge]
    exact half e edge

private theorem noShortcuts_iff {n : ℕ} (A : Adjacency n) :
    noShortcuts A (conflicts A (arcs A)) = true ↔
      ∀ p ∈ pairs A, A[p.1.1.val][p.2.2.val] = false := by
  simp only [noShortcuts, List.all_eq_true, Bool.not_eq_true', pairs, List.mem_toFinset]

private theorem conflicts_length_le {n : ℕ} (A : Adjacency n) (edges : List (Edge n)) :
    (conflicts A edges).length ≤ edges.length * n := by
  induction edges with
  | nil => simp [conflicts]
  | cons e rest ih =>
    have row : (followers A e).length ≤ n :=
      (List.length_filter_le _ _).trans_eq List.length_finRange
    simp only [conflicts, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

/-- Each actual first arc inspects one row of possible followers. The
materialized conflict count is at most this number of follower checks. -/
theorem conflictCount_le {n : ℕ} (A : Adjacency n) :
    (HalfConflictFactor.twoStepConflicts (graph A)).card ≤ (arcSet A).card * n := by
  rw [← pairs_eq]
  exact (List.toFinset_card_le _).trans ((conflicts_length_le A (arcs A)).trans_eq (congrArg (· * n) (arcs_card A)))

private theorem half_of_guard {n : ℕ} (A : Adjacency n) (w : Weights n)
    (half : (weightGuardWithWork A w).1 = true) :
    ∀ e ∈ graphEdges (graph A), weights w e = 1 / 2 := by
  rw [weightGuardWithWork_iff] at half
  intro e actual
  have good : originalWeight A w e = 1 / 2 := half e (arcSet_value A ▸ actual)
  have cast := congrArg (fun x : ℚ≥0 => (x : ℝ≥0)) good
  rw [originalWeight_eq, actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual)] at cast
  norm_num at cast
  exact cast

private theorem checked_spec {n : ℕ} (A : Adjacency n) (w : Weights n)
    (half : (weightGuardWithWork A w).1 = true) (free : noShortcuts A (conflicts A (arcs A)) = true) :
    (∀ e ∈ graphEdges (graph A), weights w e = 1 / 2) ∧
    (∀ s u t, s ≠ t → (graph A).Adj s u → (graph A).Adj u t → ¬ (graph A).Adj s t) := by
  simp only [noShortcuts, List.all_eq_true, Bool.not_eq_true'] at free
  constructor
  · exact half_of_guard A w half
  · intro s u t different first second shortcut
    have member : ((s,u),(u,t)) ∈ conflicts A (arcs A) := (mem_conflicts A _).mpr ⟨
      (arcSet_value A).symm ▸ (mem_graphEdges _ _).mpr first,
      (arcSet_value A).symm ▸ (mem_graphEdges _ _).mpr second, rfl, different⟩
    have noShortcut := free _ member
    have cell : A[s.val][t.val] = true := shortcut
    rw [cell] at noShortcut
    cases noShortcut

private def numberedPairs {n : ℕ} (P : Finset (Edge n × Edge n)) : Finset (ConflictParity.Pair (n*n)) :=
  P.image fun p => (finProdFinEquiv p.1,finProdFinEquiv p.2)

private theorem colors_of_split {n : ℕ} {P : Finset (Edge n × Edge n)}
    {X : Finset (Edge n)} (cuts : ∀ p ∈ P, p.1 ∈ X ↔ p.2 ∉ X) :
    ∃ color : Fin (n * n) → Fin 2, ∀ p ∈ numberedPairs P, color p.1 ≠ color p.2 := by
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

private theorem factor_one_test {n : ℕ} (A : Adjacency n) (w : Weights n)
    (halfGood : (weightGuardWithWork A w).1 = true)
    (shortcutFree : noShortcuts A (conflicts A (arcs A)) = true) :
    ConflictParity.accepts (numberedPairs (pairs A)) = true ↔
      HasEdgeRoundingFactor (graph A) (weights w) 1 := by
  obtain ⟨half,free⟩ := checked_spec A w halfGood shortcutFree
  rw [ConflictParity.accepts_iff, HalfConflictFactor.factor_one_iff_twoStep _ _ half free, ← pairs_eq]
  constructor
  · rintro ⟨color,proper⟩
    refine ⟨(arcSet A).filter (fun e => color (finProdFinEquiv e) = 1), ?_, ?_⟩
    · rw [← arcSet_value]
      exact Finset.filter_subset _ _
    · intro p member
      have actual := (mem_pairs A p).mp member
      have colors := proper _ (Finset.mem_image_of_mem _ member)
      simp only [Finset.mem_filter, actual.1, actual.2.1, true_and] at ⊢
      simp only [Fin.ext_iff] at colors ⊢
      omega
  · rintro ⟨X,_,cuts⟩
    exact colors_of_split cuts

private theorem zero_test {n : ℕ} (A : Adjacency n) (w : Weights n)
    (halfGood : (weightGuardWithWork A w).1 = true)
    (shortcutFree : noShortcuts A (conflicts A (arcs A)) = true) : pairs A = ∅ ↔ least A w = 0 := by
  obtain ⟨half,free⟩ := checked_spec A w halfGood shortcutFree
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
  let edges := arcs A
  if (HalfWeightScan.check w edges).1 then
    let P := conflicts A edges
    if noShortcuts A P then
      if P.isEmpty then some 0
      else if (ConflictParity.acceptsWithClosureWork (numberedPairs P.toFinset)).1 then some 1 else some 2
    else none
  else none

/-- The actual-arc and follower scans preserve both acceptance and refusal
of the two finite set conditions, as well as the exact returned factor. -/
theorem evaluate_eq_finiteConditions {n : ℕ} (A : Adjacency n) (w : Weights n) :
    evaluate A w =
      if (∀ e ∈ arcSet A, originalWeight A w e = 1 / 2) ∧
          (∀ p ∈ pairs A, A[p.1.1.val][p.2.2.val] = false) then
        if pairs A = ∅ then some 0
        else if ConflictParity.accepts (numberedPairs (pairs A)) then some 1 else some 2
      else none := by
  have empty_iff : (conflicts A (arcs A)).isEmpty = true ↔ pairs A = ∅ := by simp [pairs]
  have guard := weightGuardWithWork_iff A w
  change (HalfWeightScan.check w (arcs A)).1 = true ↔ _ at guard
  unfold evaluate
  dsimp only
  simp only [ConflictParity.acceptsWithClosureWork_value, guard, noShortcuts_iff, empty_iff]
  by_cases half : ∀ e ∈ arcSet A, originalWeight A w e = 1 / 2
  · by_cases free : ∀ p ∈ pairs A, A[p.1.1.val][p.2.2.val] = false
    · rw [ite_eq_left half, ite_eq_left free, ite_eq_left (And.intro half free)]
      rfl
    · rw [ite_eq_left half, ite_eq_right free, ite_eq_right (fun both => free both.2)]
  · rw [ite_eq_right half, ite_eq_right (fun both => half both.1)]

theorem evaluate_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {k : ℕ}
    (accepted : evaluate A w = some k) : least A w = k := by
  unfold evaluate at accepted
  dsimp only at accepted
  simp only [ConflictParity.acceptsWithClosureWork_value] at accepted
  split at accepted
  · rename_i halfGood
    split at accepted
    · rename_i shortcutFree
      have empty_iff : (conflicts A (arcs A)).isEmpty = true ↔ pairs A = ∅ := by simp [pairs]
      split at accepted
      · rename_i empty
        cases accepted
        exact (zero_test A w halfGood shortcutFree).mp (empty_iff.mp empty)
      · rename_i nonempty
        have positive : 1 ≤ least A w := Nat.one_le_iff_ne_zero.mpr fun zero =>
          nonempty (empty_iff.mpr ((zero_test A w halfGood shortcutFree).mpr zero))
        split at accepted
        · rename_i twoColors
          cases accepted
          have one : HasEdgeRoundingFactor (graph A) (weights w) (1 : ℕ) := by
            simpa only [Nat.cast_one] using (factor_one_test A w halfGood shortcutFree).mp twoColors
          exact le_antisymm (least_le_of_factor A w 1 one) positive
        · rename_i noColor
          cases accepted
          have upper : least A w ≤ 2 := least_le_of_factor A w 2
            (factor_two A w (checked_spec A w halfGood shortcutFree).1)
          have notOne : least A w ≠ 1 := by
            intro eq
            have factor := least_valid A w
            rw [eq, Nat.cast_one] at factor
            exact noColor ((factor_one_test A w halfGood shortcutFree).mpr factor)
          omega
    · cases accepted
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

private def demandPairs {n : ℕ} (A : Adjacency n) : Finset (Edge n × Edge n) :=
  ((conflicts A (arcs A)).filter fun p => !A[p.1.1.val][p.2.2.val]).toFinset

private theorem demandPairs_eq {n : ℕ} (A : Adjacency n) :
    demandPairs A = HalfConflictFactor.demandTwoStepConflicts (graph A) := by
  classical
  ext p
  simp only [demandPairs, List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
    HalfConflictFactor.demandTwoStepConflicts, Finset.mem_filter]
  rw [← pairs_eq]
  simp only [pairs, List.mem_toFinset]
  change _ ↔ _ ∧ ¬ A[p.1.1.val][p.2.2.val] = true
  simp

/-- Failure of the parity test on the demand-realizing two-step conflicts
certifies exact factor two even when there are shortcuts elsewhere. -/
theorem least_two_of_demandParity {n : ℕ} (A : Adjacency n) (w : Weights n)
    (half : (weightGuardWithWork A w).1 = true)
    (obstruction : ConflictParity.accepts (numberedPairs (demandPairs A)) ≠ true) :
    least A w = 2 := by
  have uniform := half_of_guard A w half
  have valid := least_valid A w
  have upper := least_le_of_factor A w 2 (factor_two A w uniform)
  have lower : ¬ least A w ≤ 1 := by
    intro low
    have one : HasEdgeRoundingFactor (graph A) (weights w) 1 := by
      refine ⟨zero_le_one, fun c => ?_⟩
      obtain ⟨X,actual,cut,price⟩ := valid.round c
      have cap : (least A w : ℝ) ≤ 1 := by exact_mod_cast low
      exact ⟨X,actual,cut,price.trans (mul_le_mul_of_nonneg_right cap (NNReal.coe_nonneg _))⟩
    obtain ⟨X,_,split⟩ := HalfConflictFactor.split_demandTwoStep_of_factor_one _ _ uniform one
    rw [← demandPairs_eq] at split
    exact obstruction ((ConflictParity.accepts_iff _).mpr (colors_of_split split))
  omega

/-- Try the checked shortcut-free evaluator first. On other half-weight
graphs the demand-conflict obstruction can still certify exact factor two. -/
def evaluateWithOddObstruction {n : ℕ} (A : Adjacency n) (w : Weights n) : Option ℕ :=
  match evaluate A w with
  | some k => some k
  | none =>
    if (weightGuardWithWork A w).1 then
      if (ConflictParity.acceptsWithClosureWork (numberedPairs (demandPairs A))).1 then none
      else some 2
    else none

theorem evaluateWithOddObstruction_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {k : ℕ}
    (accepted : evaluateWithOddObstruction A w = some k) : least A w = k := by
  unfold evaluateWithOddObstruction at accepted
  split at accepted
  · rename_i value result
    cases accepted
    exact evaluate_spec A w result
  · split at accepted
    · rename_i half
      simp only [ConflictParity.acceptsWithClosureWork_value] at accepted
      split at accepted
      · cases accepted
      · rename_i rejects
        cases accepted
        exact least_two_of_demandParity A w half rejects
    · cases accepted

private def coloredCut {n : ℕ} (A : Adjacency n) (color : Fin (n * n) → Fin 2) : Finset (Edge n) :=
  (arcSet A).filter fun e => color (finProdFinEquiv e) = 1

private def checkComplementary {n : ℕ} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n)) : Bool :=
  let D := RationalEdgeThresholds.demands A w
  RationalExactEdgeOracle.checkDemandCut A D X &&
    RationalExactEdgeOracle.checkDemandCut A D (arcSet A \ X)

private theorem checkComplementary_factor {n : ℕ} (A : Adjacency n) (w : Weights n)
    (half : (weightGuardWithWork A w).1 = true) (X : Finset (Edge n))
    (checked : checkComplementary A w X = true) : HasEdgeRoundingFactor (graph A) (weights w) 1 := by
  simp only [checkComplementary, Bool.and_eq_true, RationalExactEdgeOracle.checkDemandCut_original_iff] at checked
  have demandSet : {e | e ∈ RationalEdgeThresholds.demands A w} = edgeThresholdDemands (graph A) (weights w) := by
    ext e
    exact RationalEdgeThresholds.demands_iff A w e
  obtain ⟨⟨actual, first⟩, ⟨_, second⟩⟩ := checked
  rw [demandSet] at first second
  rw [arcSet_value] at second
  exact HalfConflictFactor.factor_one_of_complementary _ _ (half_of_guard A w half) X actual first second

/-- Use a candidate parity coloring on half-weight graphs with shortcuts.
Verify both complementary cuts against every original demand before
returning factor one. An unverified candidate leaves the result optional. -/
def evaluateWithComplementaryCertificate {n : ℕ} (A : Adjacency n) (w : Weights n) : Option ℕ :=
  match evaluate A w with
  | some k => some k
  | none =>
      if (weightGuardWithWork A w).1 then
        if RationalInstanceEdgeFactor.emptyCutAccepted A w then some 0
        else
          match ConflictParity.coloring (numberedPairs (demandPairs A)) with
          | none => some 2
          | some colors => if checkComplementary A w (coloredCut A colors) then some 1 else none
      else none

theorem evaluateWithComplementaryCertificate_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {k : ℕ}
    (accepted : evaluateWithComplementaryCertificate A w = some k) : least A w = k := by
  unfold evaluateWithComplementaryCertificate at accepted
  split at accepted
  · rename_i prior found
    cases accepted
    exact evaluate_spec A w found
  · split at accepted
    · rename_i half
      split at accepted
      · rename_i empty
        cases accepted
        exact (RationalInstanceEdgeFactor.emptyCutAccepted_zero A w).mp empty
      · rename_i nonempty
        split at accepted
        · rename_i rejected
          cases accepted
          exact least_two_of_demandParity A w half ((ConflictParity.coloring_none_iff _).mp rejected)
        · rename_i colors found
          split at accepted
          · rename_i valid
            cases accepted
            have positive : 1 ≤ least A w := Nat.one_le_iff_ne_zero.mpr fun zero =>
              nonempty ((RationalInstanceEdgeFactor.emptyCutAccepted_zero A w).mpr zero)
            have one : HasEdgeRoundingFactor (graph A) (weights w) (1 : ℕ) := by
              simpa only [Nat.cast_one] using checkComplementary_factor A w half (coloredCut A colors) valid
            exact le_antisymm (least_le_of_factor A w 1 one) positive
          · cases accepted
    · cases accepted

/-- Use the checked half-weight branches before and after unit payment,
with the existing exact finite evaluator as a total fallback. -/
def evaluateExact {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  match evaluateWithComplementaryCertificate A w with
  | some k => k
  | none =>
      if RationalInstanceEdgeFactor.emptyCutAccepted A w then 0
      else
        let residual := PaidOriginalDemandFactor.unitResidual A w
        match evaluateWithComplementaryCertificate residual w with
        | some k => max 1 k
        | none => max 1 (RationalCheckedReplacementFactor.evaluate residual w)

theorem evaluateExact_eq {n : ℕ} (A : Adjacency n) (w : Weights n) : evaluateExact A w = least A w := by
  unfold evaluateExact
  split
  · rename_i result found
    exact (evaluateWithComplementaryCertificate_spec A w found).symm
  · rw [← PaidOriginalDemandFactor.evaluate_eq]
    unfold PaidOriginalDemandFactor.evaluate
    split
    · rfl
    · dsimp only
      split
      · rename_i result found
        rw [RationalCheckedReplacementFactor.evaluate_eq, evaluateWithComplementaryCertificate_spec _ _ found]
      · rfl

end DirectedFlowCutGap.RationalHalfConflictFactor
