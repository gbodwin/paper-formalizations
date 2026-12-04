import DirectedFlowCutGap.CertifiedResidualClusterGuard
import DirectedFlowCutGap.IntegerShortestPaths

/-! Decide the short-residual-path condition using integer distances.
     A single reverse distance table serves all sources with the same target. -/
namespace DirectedFlowCutGap.CertifiedResidualHopGuard

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalCheckedCorridorFamily (lowerFactor)
open ExactFlowCutGap (efg)

private def oneCost {n : ℕ} (_ : Edge n) : ℕ := 1

private def targetWork {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (t : Fin n) : IntegerShortestPaths.Table (Fin n) × ℕ :=
  let vs := (IntegralNetworkFlow.ResidualSearch.Enumeration.fin n).vertices
  IntegerShortestPaths.rounds vs H oneCost t vs.length

private def targetTable {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (t : Fin n) : IntegerShortestPaths.Table (Fin n) := (targetWork H t).1

private def within (limit : ℕ) : WithTop ℕ → Bool
  | none => true
  | some d => decide (d ≤ limit)

/-- Accept when each reachable pair has a residual path with at most `limit` arcs. -/
def check {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj] (limit : ℕ) : Bool :=
  (List.finRange n).all fun t =>
    let table := targetTable H t
    (List.finRange n).all fun s => within limit (IntegerShortestPaths.read s table).1

private theorem table_distance {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj] (s t : Fin n) :
    IntegerShortestPaths.scaled 1 (IntegerShortestPaths.read s (targetTable H t)).1 =
      edgeDistance H (fun _ => 1) s t := by
  have exactDistance := IntegerShortestPaths.distance_correct
    (IntegralNetworkFlow.ResidualSearch.Enumeration.fin n) H oneCost 1 s t
  simpa only [IntegerShortestPaths.distance, targetTable, targetWork, oneCost, Nat.cast_one, div_one]
    using exactDistance

private theorem unit_path_weight {n : ℕ} {H : Digraph (Fin n)} {s t : Fin n}
    (p : SimplePath H s t) : p.edgeWeight (fun _ => 1) = p.edges.card := by
  simp [SimplePath.edgeWeight]

theorem check_iff {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj] (limit : ℕ) :
    check H limit = true ↔ ∀ s t, Nonempty (SimplePath H s t) →
      ∃ p : SimplePath H s t, p.edges.card ≤ limit := by
  simp only [check, List.all_eq_true, List.mem_finRange, forall_const]
  have pair (s t : Fin n) : within limit (IntegerShortestPaths.read s (targetTable H t)).1 = true ↔
      Nonempty (SimplePath H s t) → ∃ p : SimplePath H s t, p.edges.card ≤ limit := by
    have equal := table_distance H s t
    cases computed : (IntegerShortestPaths.read s (targetTable H t)).1 using WithTop.recTopCoe with
    | top =>
      rw [computed, IntegerShortestPaths.scaled_top] at equal
      have unreachable := (edgeDistance_eq_top_iff H (fun _ => 1) s t).mp equal.symm
      exact ⟨fun _ reached => False.elim (unreachable reached), fun _ => rfl⟩
    | coe hops =>
      rw [computed] at equal
      have distance : (hops : ℝ≥0∞) = edgeDistance H (fun _ => 1) s t := by
        simpa only [IntegerShortestPaths.scaled, Nat.cast_one, div_one, ENNReal.coe_natCast] using equal
      change decide (hops ≤ limit) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · intro bound reached
        obtain ⟨path, weight⟩ := edgeDistance_attained (fun _ => 1) reached
        have sameWeight : (hops : ℝ≥0∞) = (path.edgeWeight (fun _ => 1) : ℝ≥0∞) := by
          exact distance.trans weight
        rw [unit_path_weight, ENNReal.coe_natCast] at sameWeight
        have same : hops = path.edges.card := by exact_mod_cast sameWeight
        exact ⟨path, same ▸ bound⟩
      · intro bound
        have reachable : Nonempty (SimplePath H s t) := by
          by_contra absent
          have top := (edgeDistance_eq_top_iff H (fun _ => 1) s t).mpr absent
          rw [top] at distance
          exact ENNReal.natCast_ne_top hops distance
        obtain ⟨path, short⟩ := bound reachable
        have covered := edgeDistance_le_weight (fun _ => 1) path
        rw [← distance, unit_path_weight, ENNReal.coe_natCast] at covered
        exact (by exact_mod_cast covered : hops ≤ path.edges.card).trans short
  exact ⟨fun accepted s t => (pair s t).mp (accepted t s),
    fun short t s => (pair s t).mpr (short s t)⟩

private def scanSources {n : ℕ} (limit : ℕ) (table : IntegerShortestPaths.Table (Fin n)) :
    List (Fin n) → Bool × ℕ
  | [] => (true, 1)
  | s :: rest =>
    let row := IntegerShortestPaths.read s table
    if within limit row.1 then
      let continued := scanSources limit table rest
      (continued.1, row.2 + continued.2 + 3)
    else (false, row.2 + 3)

private def scanTargets {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj] (limit : ℕ) :
    List (Fin n) → Bool × ℕ
  | [] => (true, 1)
  | t :: rest =>
    let table := targetWork H t
    let sources := scanSources limit table.1 (List.finRange n)
    if sources.1 then
      let continued := scanTargets H limit rest
      (continued.1, table.2 + sources.2 + continued.2 + 3)
    else (false, table.2 + sources.2 + 3)

/-- Count the reached min-plus rows, table queries and outer guard steps.
  The table is built once per reached target, with short-circuit refusal. -/
def checkWithWork {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj] (limit : ℕ) : Bool × ℕ :=
  scanTargets H limit (List.finRange n)

private theorem scanSources_value {n : ℕ} (limit : ℕ) (table : IntegerShortestPaths.Table (Fin n))
    (vs : List (Fin n)) : (scanSources limit table vs).1 =
      vs.all (fun s => within limit (IntegerShortestPaths.read s table).1) := by
  induction vs with
  | nil => rfl
  | cons s rest ih =>
    cases allowed : within limit (IntegerShortestPaths.read s table).1 <;>
      simp [scanSources, allowed, ih]

private theorem scanTargets_value {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (limit : ℕ) (vs : List (Fin n)) : (scanTargets H limit vs).1 = vs.all (fun t =>
      (List.finRange n).all fun s => within limit (IntegerShortestPaths.read s (targetTable H t)).1) := by
  induction vs with
  | nil => rfl
  | cons t rest ih =>
    simp only [scanTargets, List.all_cons, scanSources_value, targetTable]
    cases (List.finRange n).all (fun s => within limit (IntegerShortestPaths.read s (targetWork H t).1).1) <;>
      simp [ih, targetTable]

theorem checkWithWork_value {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj] (limit : ℕ) :
    (checkWithWork H limit).1 = check H limit := scanTargets_value H limit _

private theorem scanSources_paid {n : ℕ} (limit : ℕ) (table : IntegerShortestPaths.Table (Fin n))
    (vs : List (Fin n)) : (scanSources limit table vs).2 ≤ vs.length * (2 * table.length + 3) + 1 := by
  induction vs with
  | nil => simp [scanSources]
  | cons s rest ih =>
    have query := IntegerShortestPaths.read_count_le s table
    unfold scanSources
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> dsimp only <;> omega

def targetBudget (n : ℕ) : ℕ := n + n * n * (3 * n + 2) + n * (2 * n + 3) + 4

private theorem scanTargets_paid {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (limit : ℕ) (vs : List (Fin n)) : (scanTargets H limit vs).2 ≤ vs.length * targetBudget n + 1 := by
  have target_length (t : Fin n) : (targetWork H t).1.length = n := by
    unfold targetWork
    rw [IntegerShortestPaths.rounds_length]
    exact (IntegralNetworkFlow.ResidualSearch.Enumeration.fin n).length_eq_card.trans (Fintype.card_fin n)
  have target_paid (t : Fin n) : (targetWork H t).2 ≤ n + n * n * (3 * n + 2) := by
    unfold targetWork
    have count := (IntegralNetworkFlow.ResidualSearch.Enumeration.fin n).length_eq_card.trans (Fintype.card_fin n)
    simpa only [count] using IntegerShortestPaths.rounds_count_le
      (IntegralNetworkFlow.ResidualSearch.Enumeration.fin n).vertices H oneCost t
      (IntegralNetworkFlow.ResidualSearch.Enumeration.fin n).vertices.length
  induction vs with
  | nil => simp [scanTargets]
  | cons t rest ih =>
    have table := target_paid t
    have query := scanSources_paid limit (targetWork H t).1 (List.finRange n)
    rw [List.length_finRange, target_length t] at query
    unfold scanTargets
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    unfold targetBudget at *
    split <;> dsimp only <;> omega

theorem checkWithWork_paid {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj] (limit : ℕ) :
    (checkWithWork H limit).2 ≤ n * targetBudget n + 1 := by
  simpa only [checkWithWork, List.length_finRange] using scanTargets_paid H limit (List.finRange n)

private theorem remove_graph {n : ℕ} (A : Adjacency n) (paid : Finset (Edge n)) :
    EncodedIntegerShortestPaths.graph (HeavyResidualSurplusQuota.remove A paid) =
      edgeDeletedGraph (graph A) paid := by
  ext s t
  change (HeavyResidualSurplusQuota.remove A paid)[s.val][t.val] = true ↔
    A[s.val][t.val] = true ∧ (s,t) ∉ paid
  simp [HeavyResidualSurplusQuota.remove]

private def checkFlags {n : ℕ} (A : Adjacency n) (limit : ℕ) : Bool :=
  check (EncodedIntegerShortestPaths.graph A) limit

private def checkFlagsWithWork {n : ℕ} (A : Adjacency n) (limit : ℕ) : Bool × ℕ :=
  checkWithWork (EncodedIntegerShortestPaths.graph A) limit

private theorem checkFlagsWithWork_value {n : ℕ} (A : Adjacency n) (limit : ℕ) :
    (checkFlagsWithWork A limit).1 = checkFlags A limit := checkWithWork_value _ _

/-- Check unit hop distances in the paid residual graph without querying original demands. -/
def tryCut {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  let factor := lowerFactor n (originalTotal A w)
  let paid := RationalFactorTunedResidual.paidEdges A w factor
  let residual := HeavyResidualSurplusQuota.remove A paid
  if decide (0 < factor) && checkFlags residual (8 * factor) then some paid else none

theorem tryCut_sound {n : ℕ} (A : Adjacency n) (w : Weights n)
    {cut : Finset (Edge n)} (output : tryCut A w = some cut) :
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  unfold tryCut at output
  dsimp only at output
  split at output
  · rename_i checked
    cases output
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    have short := (check_iff _ _).mp checked.2
    rw [remove_graph] at short
    refine CertifiedResidualNeighborGuard.paidEdges_sound_of_short A w ?_
    dsimp only
    intro s t reached
    obtain ⟨path, fits⟩ := short s t reached
    exact ⟨path, by exact_mod_cast fits⟩
  · simp at output

/-- Use the paid scan's residual adjacency and return its original-order paid flags.
The fee accounts for binary classification, the paid scan, and the reached hop check. -/
def tryMaskWithWork {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Adjacency n) × ℕ :=
  let prepared := MeasuredCertifiedPaidFactor.prepare A w
  let factor := prepared.1.1
  let scanned := RationalFactorTunedResidual.paidMaskWork A w factor
  let checked := checkFlagsWithWork scanned.1.2 (8 * factor)
  (if decide (0 < factor) && checked.1 then some scanned.1.1 else none,
    prepared.2 + scanned.2 + checked.2 + 4)

def budget (n width : ℕ) : ℕ :=
  MeasuredCertifiedPaidFactor.budget n width + RationalFactorTunedResidual.paidMaskWorkBudget n width +
    (n * targetBudget n + 1) + 4

private theorem factor_fits {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (MeasuredCertifiedPaidFactor.prepare A w).1.1 ≤ n := by
  rw [MeasuredCertifiedPaidFactor.prepare_value]
  exact (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
    ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))

theorem tryMaskWithWork_value {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (tryMaskWithWork A w).1.map MeasuredCommonArcs.maskSupport = tryCut A w := by
  have factorValue : (MeasuredCertifiedPaidFactor.prepare A w).1.1 = lowerFactor n (originalTotal A w) :=
    congrArg Prod.fst (MeasuredCertifiedPaidFactor.prepare_value A w)
  have scanned := RationalFactorTunedResidual.paidMaskWork_spec A w (factor_fits A w) fits
  rw [factorValue] at scanned
  simp only [tryMaskWithWork, tryCut, checkFlagsWithWork_value, factorValue]
  rw [scanned.2.1]
  split
  · exact congrArg some scanned.1
  · rfl

theorem tryMaskWithWork_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (tryMaskWithWork A w).2 ≤ budget n width := by
  have scanned := (RationalFactorTunedResidual.paidMaskWork_spec A w (factor_fits A w) fits).2.2
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (MeasuredCertifiedPaidFactor.prepare_paid A w positive fits) scanned)
      (checkWithWork_paid _ _)) 4

theorem tryMaskWithWork_sound {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) {mask : Adjacency n}
    (selected : (tryMaskWithWork A w).1 = some mask) :
    let cut := MeasuredCommonArcs.maskSupport mask
    Good A w cut ∧ ∀ e ∈ cut, (1 : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have same := (tryMaskWithWork_value A w fits).symm
  rw [selected, Option.map_some] at same
  exact tryCut_sound A w same

end DirectedFlowCutGap.CertifiedResidualHopGuard
