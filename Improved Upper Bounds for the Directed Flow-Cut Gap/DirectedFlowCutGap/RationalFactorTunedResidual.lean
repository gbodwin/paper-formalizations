import DirectedFlowCutGap.MeasuredResidualLift
import DirectedFlowCutGap.MeasuredEdgeBudgetLookup
import DirectedFlowCutGap.MeasuredHeavyMask
import DirectedFlowCutGap.MeasuredActualTunedBudget
import DirectedFlowCutGap.HeavyResidualSurplusQuota
import DirectedFlowCutGap.WeakDecompositionHeavyPathCut
import DirectedFlowCutGap.MeasuredDirectDemandClosure
import DirectedFlowCutGap.ChargedEdgeThresholdDemands

/-! Charge deterministic heavy arcs to their original marginal allowance,
then sample a shorter factor-tuned family for the remaining graph. -/
namespace DirectedFlowCutGap.RationalFactorTunedResidual

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq originalTotal)
open RationalTunableEdgeFamily (factorTunedFamily processed adjustedTotal)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open HeavyResidualSurplusQuota (remove join_good)
open ExactFlowCutGap (efg)

def paidEdges {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) : Finset (Edge n) :=
  (arcSet A).filter fun edge => 1 ≤ 8*(factor : ℚ≥0)*originalWeight A w edge

private theorem weight_remove_le {n : Nat} (A : Adjacency n) (w : Weights n)
    (paid : Finset (Edge n)) (edge : Edge n) :
    originalWeight (remove A paid) w edge ≤ originalWeight A w edge := by
  obtain ⟨u,v⟩ := edge
  by_cases selected : (u,v) ∈ paid <;> simp [remove, originalWeight, selected]

private def liftCuts {n : Nat} (k : Nat) (A : Adjacency n) (w : Weights n)
    (a : Nat) (paid : Finset (Edge n)) : List (Finset (Edge n)) :=
  ((factorTunedFamily k (remove A paid) w a).cuts).map fun cut => cut ∪ paid

/-- Query the original factor once. The transformed total of the residual
is compared with the original total using the measured binary sum. -/
def guardedUsing {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (multiplier : Nat) (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  let W := originalTotal A w
  if 0 < multiplier then
    if W < 1 then some [∅]
    else
      let a := UniversalEdgeBudgetProfile.lookup (table ()) W
      let k := a*multiplier
      let paid := paidEdges A w a
      let residual := remove A paid
      let V := (MeasuredActualTunedBudget.run residual w k).1.value
      if 0 < a ∧ V ≤ W then some (liftCuts k A w a paid) else none
  else none

private theorem liftCuts_spec {n multiplier a : Nat} (vertices : 0 < n) (positive : 0 < multiplier)
    (active : 0 < a) (dimension : a ≤ n) (A : Adjacency n) (w : Weights n)
    (cert : HasEdgeRoundingFactor (graph (remove A (paidEdges A w a)))
      (weights (processed (a*multiplier) w)) (a : ℝ)) :
    let cuts := liftCuts (a*multiplier) A w a (paidEdges A w a)
    0 < cuts.length ∧
      cuts.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ cuts, Good A w X) ∧ ∀ e,
        (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/(cuts.length : ℝ) ≤
          8*(a : ℝ)*(originalWeight A w e : ℝ) := by
  let paid := paidEdges A w a
  let R := remove A paid
  let k := a*multiplier
  let H := factorTunedFamily k R w a
  obtain ⟨len, good, marginal⟩ :=
    RationalTunableEdgeFamily.factorTunedFamily_spec vertices (Nat.mul_pos active positive) active R w cert
  have actual : paid ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  have nonempty : 0 < H.cuts.length := by
    rw [show H.cuts.length = _ from len]
    unfold RationalWeakFamily.factorRounds
    omega
  have fits : n*k ≤ (n*multiplier)*a := by
    dsimp only [k]
    rw [Nat.mul_comm a multiplier, Nat.mul_assoc]
  have cap : n*k ≤ n*(n*multiplier) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right multiplier dimension)
  have mass : originalTotal R w ≤ originalTotal A w :=
    Finset.sum_le_sum fun e _ => weight_remove_le A w paid e
  have depth : (⌈RationalWeakFamily.edgeMagnitude (n*k) (originalTotal R w)⌉₊).size ≤
      (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size := by
    apply Nat.size_le_size
    apply Nat.ceil_le_ceil
    unfold RationalWeakFamily.edgeMagnitude
    gcongr
  change 0 < (H.cuts.map fun cut => cut ∪ paid).length ∧ _ ∧
    (∀ X ∈ H.cuts.map (fun cut => cut ∪ paid), Good A w X) ∧
    ∀ e, ((H.cuts.map fun cut => cut ∪ paid).countP (fun X => decide (e ∈ X)) : ℝ)/
      ((H.cuts.map fun cut => cut ∪ paid).length : ℝ) ≤ _
  simp only [List.length_map]
  refine ⟨nonempty, ?_, ?_, ?_⟩
  · rw [liftCuts, List.length_map]
    change H.cuts.length ≤ _
    rw [show H.cuts.length = _ from len]
    exact (RationalWeakFamily.factorRounds_le_of_floorScale active fits (originalTotal R w)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ depth) 1)
  · intro X membership
    obtain ⟨cut, listed, rfl⟩ := List.mem_map.mp membership
    exact join_good A w paid cut actual (good cut listed)
  · intro e
    by_cases selected : e ∈ paid
    · have cap : (1 : ℚ≥0) ≤ 8*(a : ℚ≥0)*originalWeight A w e := (Finset.mem_filter.mp selected).2
      have casted : (1 : ℝ) ≤ 8*(a : ℝ)*(originalWeight A w e : ℝ) := by exact_mod_cast cap
      have nonzero : (H.cuts.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nonempty.ne'
      simp only [List.countP_map, Function.comp_def, Finset.mem_union, selected, or_true, decide_true,
        List.countP_true, div_self nonzero]
      exact casted
    · simp only [List.countP_map, Function.comp_def, Finset.mem_union, selected, or_false]
      have compare : (originalWeight R w e : ℝ) ≤ (originalWeight A w e : ℝ) := by
        exact_mod_cast weight_remove_le A w paid e
      calc
        _ ≤ 8*(originalWeight R w e : ℝ)*(a : ℝ) := marginal e
        _ = 8*(a : ℝ)*(originalWeight R w e : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left compare (by positivity)

theorem guardedUsing_spec {n multiplier : Nat} (vertices : 2 ≤ n) (A : Adjacency n) (w : Weights n) :
    let W := totalEdgeWeight (graph A) (weights w)
    let a := efg n W
    let R := remove A (paidEdges A w a)
    let V := totalEdgeWeight (graph R) (weights (processed (a*multiplier) w))
    let result := guardedUsing (fun _ => UniversalEdgeBudgetProfile.build n) multiplier A w
    (result.isSome = true ↔ 0 < multiplier ∧ (W < 1 ∨ V ≤ W)) ∧
    ∀ cuts ∈ result, 0 < cuts.length ∧
      cuts.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ cuts, Good A w X) ∧ ∀ e,
        (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/(cuts.length : ℝ) ≤
          8*(a : ℝ)*(originalWeight A w e : ℝ) := by
  dsimp only [guardedUsing]
  simp only [UniversalEdgeBudgetProfile.lookup_build, MeasuredActualTunedBudget.run_value,
    RationalTunableEdgeFamily.originalTotal_value]
  set W := totalEdgeWeight (graph A) (weights w)
  set a := efg n W
  set R := remove A (paidEdges A w a)
  set V := totalEdgeWeight (graph R) (weights (processed (a*multiplier) w))
  have small : originalTotal A w < 1 ↔ W < 1 := by
    have casted := (NNRat.cast_lt (K := ℝ≥0) (p := originalTotal A w) (q := 1)).symm
    simpa only [NNRat.cast_one, RationalTunableEdgeFamily.originalTotal_value] using casted
  have budget : adjustedTotal (a*multiplier) R w ≤ originalTotal A w ↔ V ≤ W := by
    have casted := (NNRat.cast_le (K := ℝ≥0) (p := adjustedTotal (a*multiplier) R w) (q := originalTotal A w)).symm
    simpa only [RationalTunableEdgeFamily.adjustedTotal_value, RationalTunableEdgeFamily.originalTotal_value] using casted
  by_cases positive : 0 < multiplier
  · rw [ite_eq_left positive]
    by_cases below : originalTotal A w < 1
    · rw [ite_eq_left below]
      refine ⟨by simp [positive, small.mp below], ?_⟩
      intro cuts member
      have same : [∅] = cuts := by simpa using member
      subst cuts
      have good : Good A w ∅ := by
        refine ⟨Finset.empty_subset _, fun s t demand => ?_⟩
        exact TinyEdgePreprocessing.empty_cut_of_total_lt_one (graph A) (weights w) (small.mp below)
          s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp demand)
      refine ⟨by simp, ?_, by simp [good], ?_⟩
      · change 1 ≤ _
        omega
      · intro e
        simp
        positivity
    · rw [ite_eq_right below]
      have enough : 1 ≤ W := le_of_not_gt fun h => below (small.mpr h)
      have active : 0 < a := ExactFlowCutGap.efg_pos_of_big_budget vertices enough
      by_cases fits : V ≤ W
      · rw [ite_eq_left (show 0 < a ∧ adjustedTotal (a*multiplier) R w ≤ originalTotal A w from
          ⟨active, budget.mpr fits⟩)]
        refine ⟨by simp [positive, fits], ?_⟩
        intro cuts member
        have same : liftCuts (a*multiplier) A w a (paidEdges A w a) = cuts := by simpa using member
        subst cuts
        have dimension : a ≤ n := (ExactFlowCutGap.efg_le_path_length n W).trans (Nat.sub_le ..)
        have cert : HasEdgeRoundingFactor (graph R) (weights (processed (a*multiplier) w)) (a : ℝ) :=
          ExactFlowCutGap.efg_round_atMost (by omega) (graph R) (weights (processed (a*multiplier) w)) fits
        exact liftCuts_spec (by omega) positive active dimension A w cert
      · rw [ite_eq_right (show ¬ (0 < a ∧ adjustedTotal (a*multiplier) R w ≤ originalTotal A w) from
          fun h => fits (budget.mp h.2))]
        simp [positive, not_lt_of_ge enough, fits]
  · simp [positive]

/-- Test whether each pair has a direct arc or a two-hop route. Equal
endpoints already have the empty path. -/
def hasTwoHopCover {n : Nat} (A : Adjacency n) : Bool :=
  (List.finRange n).all fun s => (List.finRange n).all fun t =>
    s == t || A[s.val][t.val] ||
      (List.finRange n).any fun u => A[s.val][u.val] && A[u.val][t.val]

private def scanQuantifier {α : Type} (stop : Bool) (test : α → Bool × Nat) : List α → Bool × Nat
  | [] => (!stop, 1)
  | x :: rest =>
    let result := test x
    if result.1 == stop then (stop, result.2 + 4)
    else
      let next := scanQuantifier stop test rest
      (next.1, result.2 + next.2 + 4)

private theorem scanQuantifier_all {α : Type} (test : α → Bool × Nat) (xs : List α) :
    (scanQuantifier false test xs).1 = xs.all (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases answer : (test x).1 <;> simp [scanQuantifier, answer, ih]

private theorem scanQuantifier_any {α : Type} (test : α → Bool × Nat) (xs : List α) :
    (scanQuantifier true test xs).1 = xs.any (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases answer : (test x).1 <;> simp [scanQuantifier, answer, ih]

private theorem scanQuantifier_paid {α : Type} {cap : Nat} (stop : Bool)
    (test : α → Bool × Nat) (paid : ∀ x, (test x).2 ≤ cap) (xs : List α) :
    (scanQuantifier stop test xs).2 ≤ xs.length * (cap + 4) + 1 := by
  induction xs with
  | nil => simp [scanQuantifier]
  | cons x rest ih =>
    have head := paid x
    simp only [scanQuantifier, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> dsimp only <;> omega

private def twoHopMiddle {n : Nat} (read : Fin n → Fin n → Bool × Nat) (s t u : Fin n) : Bool × Nat :=
  let first := read s u
  if first.1 then
    let second := read u t
    (second.1, first.2 + second.2 + 4)
  else (false, first.2 + 3)

private theorem twoHopMiddle_value {n : Nat} (read : Fin n → Fin n → Bool × Nat) (s t u : Fin n) :
    (twoHopMiddle read s t u).1 = ((read s u).1 && (read u t).1) := by
  cases result : (read s u).1 <;> simp [twoHopMiddle, result]

private theorem twoHopMiddle_paid {n cap : Nat} {read : Fin n → Fin n → Bool × Nat}
    (paid : ∀ i j, (read i j).2 ≤ cap) (s t u : Fin n) :
    (twoHopMiddle read s t u).2 ≤ 2*cap+4 := by
  have first := paid s u
  have second := paid u t
  simp only [twoHopMiddle]
  split <;> dsimp only <;> omega

private def twoHopPair {n : Nat} (read : Fin n → Fin n → Bool × Nat) (s t : Fin n) : Bool × Nat :=
  let same := MeasuredDirectDemandMask.labelEq s t
  if same.1 then (true, same.2 + 3)
  else
    let direct := read s t
    if direct.1 then (true, same.2 + direct.2 + 5)
    else
      let via := scanQuantifier true (twoHopMiddle read s t) (List.finRange n)
      (via.1, same.2 + direct.2 + via.2 + 6)

private theorem twoHopPair_value {n : Nat} (read : Fin n → Fin n → Bool × Nat) (s t : Fin n) :
    (twoHopPair read s t).1 =
      (s == t || (read s t).1 || (List.finRange n).any fun u => (read s u).1 && (read u t).1) := by
  by_cases same : s = t <;> cases direct : (read s t).1 <;>
    simp [twoHopPair, MeasuredDirectDemandMask.labelEq_value, same, direct, scanQuantifier_any,
      twoHopMiddle_value]

private def twoHopPairBudget (n cap : Nat) : Nat :=
  MeasuredDirectDemandMask.comparisonCap n + cap + (n*(2*cap+8)+1) + 6

private theorem twoHopPair_paid {n cap : Nat} {read : Fin n → Fin n → Bool × Nat}
    (paid : ∀ i j, (read i j).2 ≤ cap) (s t : Fin n) :
    (twoHopPair read s t).2 ≤ twoHopPairBudget n cap := by
  have same := MeasuredDirectDemandMask.labelEq_paid s t
  have direct := paid s t
  have via := scanQuantifier_paid true (twoHopMiddle read s t)
    (twoHopMiddle_paid paid s t) (List.finRange n)
  simp only [List.length_finRange, show 2*cap+4+4 = 2*cap+8 by omega] at via
  simp only [twoHopPair, twoHopPairBudget]
  split
  · dsimp only
    omega
  split <;> dsimp only <;> omega

/-- Use the existing packed Boolean matrix reads for the exact short-circuit
two-hop guard and account for all reached comparisons and reads. -/
def packedTwoHopCover {n : Nat} (A : Adjacency n) : Bool × Nat :=
  let stored := AddressedClosedBooleanMatrix.pack A []
  let read : Fin n → Fin n → Bool × Nat := AddressedClosedBooleanMatrix.read stored.1
  let result := scanQuantifier false
    (fun s => scanQuantifier false (twoHopPair read s) (List.finRange n)) (List.finRange n)
  (result.1, stored.2 + result.2 + 4)

theorem packedTwoHopCover_value {n : Nat} (A : Adjacency n) :
    (packedTwoHopCover A).1 = hasTwoHopCover A := by
  simp only [packedTwoHopCover, scanQuantifier_all, twoHopPair_value,
    AddressedClosedBooleanMatrix.read_value, hasTwoHopCover]

def packedTwoHopCoverBudget (n : Nat) : Nat :=
  AddressedClosedBooleanMatrix.packBudget n +
    (n * (n * (twoHopPairBudget n (AddressedClosedBooleanMatrix.readBudget n) + 4) + 5) + 1) + 4

theorem packedTwoHopCover_paid {n : Nat} (A : Adjacency n) :
    (packedTwoHopCover A).2 ≤ packedTwoHopCoverBudget n := by
  let stored := AddressedClosedBooleanMatrix.pack A []
  let read : Fin n → Fin n → Bool × Nat := AddressedClosedBooleanMatrix.read stored.1
  let cap := AddressedClosedBooleanMatrix.readBudget n
  have reads (i j : Fin n) : (read i j).2 ≤ cap :=
    AddressedClosedBooleanMatrix.read_paid A [] i j
  have row (s : Fin n) := scanQuantifier_paid false (twoHopPair read s)
    (twoHopPair_paid reads s) (List.finRange n)
  simp only [List.length_finRange] at row
  have all := scanQuantifier_paid false
    (fun s => scanQuantifier false (twoHopPair read s) (List.finRange n)) row (List.finRange n)
  simp only [List.length_finRange] at all
  have pack : stored.2 ≤ AddressedClosedBooleanMatrix.packBudget n :=
    AddressedClosedBooleanMatrix.pack_paid A []
  unfold packedTwoHopCoverBudget
  rw [show n * (twoHopPairBudget n cap + 4) + 1 + 4 =
    n * (twoHopPairBudget n cap + 4) + 5 by omega] at all
  exact Nat.add_le_add_right (Nat.add_le_add pack all) 4

/-- Scan the original paid arcs once and check the exact residual matrix
for two-hop routes. This accounts for the factor-one mask and the guard. -/
def unitPaidTwoHopCover {n : Nat} (A : Adjacency n) (w : Weights n) : Bool × Nat :=
  let paid := MeasuredHeavyMask.scan A w
  let cover := packedTwoHopCover paid.1.2
  (cover.1, paid.2 + cover.2 + 4)

private theorem unitPaid_eq_heavy {n : Nat} (A : Adjacency n) (w : Weights n) :
    paidEdges A w 1 = HeavyResidualSurplusQuota.heavy A w := by
  ext e
  simp only [paidEdges, HeavyResidualSurplusQuota.heavy, Finset.mem_filter, Nat.cast_one, mul_one]
  refine and_congr_right fun _ => ?_
  have positive : (0 : ℚ≥0) < 8 := by norm_num
  rw [div_le_iff₀ positive, mul_comm]

theorem unitPaidTwoHopCover_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fits : ∀ e : Edge n, BinaryRational.StoredBounded w[e.1.val][e.2.val] width) :
    (unitPaidTwoHopCover A w).1 = hasTwoHopCover (remove A (paidEdges A w 1)) ∧
      (unitPaidTwoHopCover A w).2 ≤ MeasuredHeavyMask.budget n width + packedTwoHopCoverBudget n + 4 := by
  obtain ⟨_, residual, paid⟩ := MeasuredHeavyMask.scan_spec A w fits
  constructor
  · simp only [unitPaidTwoHopCover, packedTwoHopCover_value, residual, unitPaid_eq_heavy]
  · exact Nat.add_le_add_right (Nat.add_le_add paid (packedTwoHopCover_paid _)) 4

private theorem hasTwoHopCover_paths {n : Nat} (A : Adjacency n) (cover : hasTwoHopCover A = true)
    (s t : Fin n) : ∃ p : SimplePath (graph A) s t, p.edges.card ≤ 2 := by
  have every := List.all_eq_true.mp cover s (List.mem_finRange s)
  have pair := List.all_eq_true.mp every t (List.mem_finRange t)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true] at pair
  rcases pair with (same | direct) | ⟨u,first,second⟩
  · subst t
    exact ⟨SimplePath.refl (graph A) s, by simp⟩
  · exact ExactFlowCutGap.exists_simple_path_of_two_hops (graph A) (Or.inl direct)
  · exact ExactFlowCutGap.exists_simple_path_of_two_hops (graph A) (Or.inr ⟨u,first,second⟩)

/-- A two-hop cover of all pairs in the residual graph rules out every
original threshold demand, so the literal shortcut returns the empty cut. -/
theorem empty_good_of_twoHopCover {n : Nat} (A : Adjacency n) (w : Weights n)
    (cover : hasTwoHopCover (remove A (paidEdges A w 1)) = true) : Good A w ∅ := by
  let paid := paidEdges A w 1
  have same : paid = ExactFlowCutGap.heavyEdges (graph A) (weights w) 8 := by
    ext e
    change e ∈ paidEdges A w 1 ↔ e ∈ ExactFlowCutGap.heavyEdges (graph A) (weights w) 8
    rw [ExactFlowCutGap.mem_heavyEdges, paidEdges, Finset.mem_filter, arcSet_value]
    refine and_congr_right fun present => ?_
    have counts := originalWeight_eq A w e
    rw [actualEdgeWeight_of_adj (graph A) (weights w) ((mem_graphEdges _ _).mp present)] at counts
    have countsR : (originalWeight A w e : ℝ) = (weights w e : ℝ) :=
      congrArg ((↑) : ℝ≥0 → ℝ) counts
    constructor
    · intro cap
      have casted : (1 : ℝ) ≤ 8 * (1 : ℝ) * (originalWeight A w e : ℝ) := by exact_mod_cast cap
      simpa only [mul_one, countsR] using casted
    · intro cap
      have casted : (1 : ℝ) ≤ 8 * (1 : ℝ) * (originalWeight A w e : ℝ) := by
        simpa only [mul_one, countsR] using cap
      exact_mod_cast casted
  have removed : graph (remove A paid) = edgeDeletedGraph (graph A) paid := by
    ext u v
    change (remove A paid)[u.val][v.val] = true ↔ A[u.val][v.val] = true ∧ (u,v) ∉ paid
    simp [remove]
  refine ⟨Finset.empty_subset _, fun s t far _ => ?_⟩
  have short : ∃ p : SimplePath (edgeDeletedGraph (graph A)
      (ExactFlowCutGap.heavyEdges (graph A) (weights w) 8)) s t, p.edges.card ≤ 2 := by
    rw [← same, ← removed]
    exact hasTwoHopCover_paths (remove A paid) cover s t
  obtain ⟨p, bound⟩ := short
  have demand := (RationalEdgeThresholds.demands_iff A w (s,t)).mp far
  have weight := (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp demand p.forgetEdgeDeletion
  have long := ExactFlowCutGap.heavyEdges_avoiding_path_card_gt (graph A) (weights w) 8 (by norm_num)
    p.forgetEdgeDeletion weight p.forgetEdgeDeletion_avoids
  have fewer : (p.forgetEdgeDeletion.edges.card : ℝ) ≤ 2 := by exact_mod_cast bound
  exact (by linarith : False).elim

theorem unitPaid_good_of_twoHopCover {n : Nat} (A : Adjacency n) (w : Weights n)
    (cover : hasTwoHopCover (remove A (paidEdges A w 1)) = true) : Good A w (paidEdges A w 1) := by
  have empty := empty_good_of_twoHopCover A w cover
  refine ⟨?_, fun s t far => edgeCutsPair_mono (Finset.empty_subset _) (empty.2 s t far)⟩
  rw [← arcSet_value]
  exact Finset.filter_subset _ _

private theorem unitPaid_at_original_factor {n : Nat} (A : Adjacency n) (w : Weights n)
    (vertices : 2 ≤ n) (enough : 1 ≤ totalEdgeWeight (graph A) (weights w))
    (good : Good A w (paidEdges A w 1)) :
    let a := efg n (totalEdgeWeight (graph A) (weights w))
    Good A w (paidEdges A w a) ∧
      ∀ e ∈ paidEdges A w 1, 1 ≤ 8*(a : ℝ)*(originalWeight A w e : ℝ) := by
  let a := efg n (totalEdgeWeight (graph A) (weights w))
  have baseFactor : 1 ≤ a := ExactFlowCutGap.efg_pos_of_big_budget vertices enough
  have includes : paidEdges A w 1 ⊆ paidEdges A w a := by
    intro e member
    obtain ⟨actualEdge, cap⟩ := Finset.mem_filter.mp member
    have compared : (1 : ℚ≥0) ≤ (a : ℚ≥0) := by exact_mod_cast baseFactor
    refine Finset.mem_filter.mpr ⟨actualEdge, cap.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left compared (by norm_num)) bot_le
  have actual : paidEdges A w a ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  refine ⟨⟨actual, fun s t far => edgeCutsPair_mono includes (good.2 s t far)⟩, fun e selected => ?_⟩
  have cap : (1 : ℚ≥0) ≤ 8*(a : ℚ≥0)*originalWeight A w e :=
    (Finset.mem_filter.mp (includes selected)).2
  exact_mod_cast cap

private def singletonPaidWithCheck {n : Nat}
    (demandList : Adjacency n → Weights n → List (Edge n))
    (check : List (Edge n) → Finset (Edge n) → Bool)
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  let W := originalTotal A w
  if W < 1 then some ∅
  else
    let unitPaid := paidEdges A w 1
    if 2 ≤ n ∧ hasTwoHopCover (remove A unitPaid) = true then some ∅
    else
      let D := demandList A w
      if check D ∅ then some ∅
      else
        if 2 ≤ n ∧ check D unitPaid = true then some unitPaid
        else
          let paid := paidEdges A w (UniversalEdgeBudgetProfile.lookup (table ()) W)
          if check D paid then some paid else none

/-- Try a two-hop certificate, then the empty and factor-one paid cuts
before querying the exact factor. Successful checks avoid all price rounds. -/
def singletonPaidUsing {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  singletonPaidWithCheck RationalEdgeThresholds.demands (RationalExactEdgeOracle.checkDemandCut A) table A w

theorem singletonPaidUsing_twoHop {n : Nat} (vertices : 2 ≤ n)
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n)
    (cover : hasTwoHopCover (remove A (paidEdges A w 1)) = true) :
    singletonPaidUsing table A w = some ∅ := by
  by_cases small : originalTotal A w < 1 <;>
    simp only [singletonPaidUsing, singletonPaidWithCheck, small, vertices, cover, true_and,
      ite_true, ite_false]

private def singletonPaidPacked {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) :=
  singletonPaidWithCheck
    (fun adj weights => (ChargedEdgeThresholdDemands.demands adj weights).1)
    (fun D X => (MeasuredDirectDemandClosure.packedChecks A D (DirectDemandWire.mask X)).1) table A w

private theorem packedCheck_eq {n : Nat} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n))
    (actual : X ⊆ graphEdges (graph A)) :
    RationalExactEdgeOracle.checkDemandCut A (RationalEdgeThresholds.demands A w) X =
      (MeasuredDirectDemandClosure.packedChecks A (RationalEdgeThresholds.demands A w)
        (DirectDemandWire.mask X)).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [RationalExactEdgeOracle.checkDemandCut_original_iff,
    MeasuredDirectDemandClosure.packedChecks_value, MeasuredDirectDemandClosure.checks_value]
  exact ⟨And.right, fun cuts => ⟨actual,cuts⟩⟩

/-- Reuse charged threshold demands and addressed closure for the compiled
singleton guard. The ordered demands and the exact returned cut agree. -/
@[csimp] theorem singletonPaid_compiler_eq : @singletonPaidUsing = @singletonPaidPacked := by
  funext n table A w
  have paid (a : Nat) : paidEdges A w a ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  have paidChecked (a : Nat) := packedCheck_eq A w (paidEdges A w a) (paid a)
  simp only [singletonPaidUsing, singletonPaidPacked, singletonPaidWithCheck,
    ChargedEdgeThresholdDemands.demands_value,
    packedCheck_eq A w ∅ (Finset.empty_subset _), paidChecked]

private def singletonPaidWorkWithStages {n : Nat}
    (belowUnit : Bool) (unitCover : Unit → Bool × Nat) (factor : Unit → Nat × Nat)
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) × Nat :=
  if belowUnit then (some ∅, 0)
  else
    let cover := if 2 ≤ n then unitCover () else (false, 0)
    if cover.1 then (some ∅, cover.2)
    else
      let demands := ChargedEdgeThresholdDemands.demands A w
      let check := fun X =>
        MeasuredDirectDemandClosure.packedChecks A demands.1 (DirectDemandWire.mask X)
      let empty := check ∅
      let firstWork := cover.2 + demands.2 + empty.2
      if empty.1 then (some ∅, firstWork)
      else
        let unitPaid := paidEdges A w 1
        let afterUnit := if 2 ≤ n then check unitPaid else (false, 0)
        let secondWork := firstWork + afterUnit.2
        if afterUnit.1 then (some unitPaid, secondWork)
        else
          let found := factor ()
          let paid := paidEdges A w found.1
          let final := check paid
          ((if final.1 then some paid else none), secondWork + found.2 + final.2)

private theorem singletonPaidWorkWithStages_fees {n coverFee factorFee : Nat}
    (below : Bool) (cover : Unit → Bool × Nat) (factor : Unit → Nat × Nat)
    (A : Adjacency n) (w : Weights n) (coverPaid : (cover ()).2 ≤ coverFee)
    (factorPaid : (factor ()).2 ≤ factorFee) :
    let measured := singletonPaidWorkWithStages below cover factor A w
    let plain := singletonPaidWorkWithStages below (fun _ => ((cover ()).1, 0))
      (fun _ => ((factor ()).1, 0)) A w
    measured.1 = plain.1 ∧ measured.2 ≤ plain.2 + coverFee + factorFee := by
  constructor
  · by_cases vertices : 2 ≤ n <;>
      simp [singletonPaidWorkWithStages, vertices, apply_ite Prod.fst]
  · cases below <;> by_cases vertices : 2 ≤ n
    · simp only [singletonPaidWorkWithStages, Bool.false_eq_true, ite_false, vertices, ite_true,
        Nat.zero_add, Nat.add_zero]
      split
      · dsimp only
        omega
      split
      · dsimp only
        omega
      split <;> dsimp only <;> omega
    · simp only [singletonPaidWorkWithStages, Bool.false_eq_true, vertices, ite_false,
        Nat.zero_add, Nat.add_zero]
      split <;> dsimp only <;> omega
    · simp [singletonPaidWorkWithStages]
    · simp [singletonPaidWorkWithStages]

private def singletonPaidWorkFromBudget {n : Nat}
    (belowUnit : Bool) (total : Unit → ℚ≥0)
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) × Nat :=
  singletonPaidWorkWithStages belowUnit
    (fun _ => (hasTwoHopCover (remove A (paidEdges A w 1)), 0))
    (fun _ => (UniversalEdgeBudgetProfile.lookup (table ()) (total ()), 0)) A w

/-- Record the work of the reached demand and closure calls. This ledger
excludes the two-hop guard, paid-mask preparation, and exact profile lookup. -/
def singletonPaidWork {n : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) × Nat :=
  let W := originalTotal A w
  singletonPaidWorkFromBudget (decide (W < 1)) (fun _ => W) table A w

theorem singletonPaidWork_value {n : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) :
    (singletonPaidWork table A w).1 = singletonPaidUsing table A w := by
  rw [congrFun (congrFun (congrFun (congrFun singletonPaid_compiler_eq n) table) A) w]
  by_cases vertices : 2 ≤ n <;>
    simp [singletonPaidWork, singletonPaidWorkFromBudget, singletonPaidWorkWithStages, singletonPaidPacked, singletonPaidWithCheck,
      vertices, apply_ite Prod.fst]

theorem singletonPaidWork_bound {n B : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] B) :
    (singletonPaidWork table A w).2 ≤ ChargedEdgeThresholdDemands.demandBudget n B +
      3 * MeasuredDirectDemandClosure.packedChecksBudget n
        (RationalEdgeThresholds.demands A w).length := by
  let D := ChargedEdgeThresholdDemands.demands A w
  let cap := MeasuredDirectDemandClosure.packedChecksBudget n
    (RationalEdgeThresholds.demands A w).length
  change (singletonPaidWork table A w).2 ≤ ChargedEdgeThresholdDemands.demandBudget n B + 3 * cap
  have demandBound : D.2 ≤ ChargedEdgeThresholdDemands.demandBudget n B :=
    ChargedEdgeThresholdDemands.demands_paid A w fits
  have checkBound (X : Finset (Edge n)) :
      (MeasuredDirectDemandClosure.packedChecks A D.1 (DirectDemandWire.mask X)).2 ≤ cap := by
    simpa only [D, cap, ChargedEdgeThresholdDemands.demands_value] using
      MeasuredDirectDemandClosure.packedChecks_paid A D.1 (DirectDemandWire.mask X)
  have emptyBound := checkBound ∅
  have unitBound := checkBound (paidEdges A w 1)
  have finalBound := checkBound
    (paidEdges A w (UniversalEdgeBudgetProfile.lookup (table ()) (originalTotal A w)))
  simp only [singletonPaidWork, singletonPaidWorkFromBudget, singletonPaidWorkWithStages, decide_eq_true_eq]
  dsimp only [D] at demandBound emptyBound unitBound finalBound
  split
  · simp
  by_cases vertices : 2 ≤ n
  · simp only [vertices, ite_true, Nat.zero_add, Nat.add_zero]
    split
    · dsimp only
      omega
    split
    · dsimp only
      omega
    split <;> dsimp only <;> omega
  · simp only [vertices, ite_false, Bool.false_eq_true, Nat.zero_add, Nat.add_zero]
    split <;> dsimp only <;> omega

theorem singletonPaidWork_twoHop {n : Nat} (vertices : 2 ≤ n)
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n)
    (cover : hasTwoHopCover (remove A (paidEdges A w 1)) = true) :
    singletonPaidWork table A w = (some ∅, 0) := by
  by_cases small : originalTotal A w < 1 <;>
    simp [singletonPaidWork, singletonPaidWorkFromBudget, singletonPaidWorkWithStages, small, vertices, cover]

theorem singletonPaidWork_width_bound {n B : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] B) :
    (singletonPaidWork table A w).2 ≤ ChargedEdgeThresholdDemands.demandBudget n B +
      3 * MeasuredDirectDemandClosure.packedChecksBudget n (n*n) := by
  have demandCount : (RationalEdgeThresholds.demands A w).length ≤ n*n := by
    unfold RationalEdgeThresholds.demands
    exact List.length_filter_le .. |>.trans (by simp [List.length_flatMap])
  refine (singletonPaidWork_bound table A w fits).trans ?_
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold MeasuredDirectDemandClosure.packedChecksBudget
  exact Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ demandCount) _) _) _

private def originalBelowUnit (total : BinaryRational.Fraction) : Bool × Nat :=
  let enough := BinaryRational.le BinaryRational.one total
  (!enough.1, enough.2)

private theorem originalBelowUnit_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (originalBelowUnit (MeasuredUnitBudgetPreparation.arcMass A w).1).1 =
      decide (originalTotal A w < 1) := by
  have enough : (BinaryRational.le BinaryRational.one
      (MeasuredUnitBudgetPreparation.arcMass A w).1).1 = true ↔ 1 ≤ originalTotal A w := by
    simp only [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
      BinaryRational.decode_one, RawNonnegativeRational.Code.value_one,
      MeasuredUnitBudgetPreparation.arcMass_value]
  apply Bool.eq_iff_iff.mpr
  simp only [originalBelowUnit, Bool.not_eq_true', decide_eq_true_eq]
  rw [← not_le, ← enough]
  cases (BinaryRational.le BinaryRational.one (MeasuredUnitBudgetPreparation.arcMass A w).1).1 <;> simp

/-- Also charge aggregation and the subunit decision using stored binary
weights. The total is converted to the profile argument only on its fallback. -/
def singletonPaidBudgetWork {n : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) × Nat :=
  let total := MeasuredUnitBudgetPreparation.arcMass A w
  let below := originalBelowUnit total.1
  let result := singletonPaidWorkFromBudget below.1 (fun _ => (BinaryRational.decode total.1).value) table A w
  (result.1, total.2 + below.2 + 20*n*n + 12*n + 4 + result.2)

theorem singletonPaidBudgetWork_value {n : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) :
    (singletonPaidBudgetWork table A w).1 = singletonPaidUsing table A w := by
  simpa only [singletonPaidBudgetWork, singletonPaidWork, originalBelowUnit_value,
    MeasuredUnitBudgetPreparation.arcMass_value] using singletonPaidWork_value table A w

def singletonOriginalBudgetCost (n width : Nat) : Nat :=
  BinaryFractionalRows.sumBound (n*n) width +
    2048*(n*n*(width+1)+2)^2 + 20*n*n+12*n+4

theorem singletonPaidBudgetWork_bound {n width : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (singletonPaidBudgetWork table A w).2 ≤ singletonOriginalBudgetCost n width +
      ChargedEdgeThresholdDemands.demandBudget n width +
      3 * MeasuredDirectDemandClosure.packedChecksBudget n (n*n) := by
  obtain ⟨total, sumFee⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds A w positive
    (fun e => fits e.1 e.2)
  have unit : BinaryRational.StoredBounded BinaryRational.one (n*n*(width+1)+1) := by
    constructor <;> simp [BinaryRational.one]
  have compareFee := BinaryRational.le_charge unit total
  have stages := singletonPaidWork_width_bound table A w fits
  simp only [singletonPaidBudgetWork, originalBelowUnit_value, MeasuredUnitBudgetPreparation.arcMass_value]
  change (MeasuredUnitBudgetPreparation.arcMass A w).2 + _ + 20*n*n + 12*n + 4 +
    (singletonPaidWork table A w).2 ≤ _
  unfold singletonOriginalBudgetCost
  change (BinaryRational.le BinaryRational.one (MeasuredUnitBudgetPreparation.arcMass A w).1).2 ≤ _ at compareFee
  dsimp only [originalBelowUnit]
  rw [show n*n*(width+1)+1+1 = n*n*(width+1)+2 by omega] at compareFee
  omega

/-- Query a supplied packed catalogue with the stored fraction directly.
The fee includes its binary conversion and every reached table comparison. -/
def lookupStoredFactor {m : Nat} (table : Vector MeasuredEdgeBudgetLookup.Entry m)
    (total : BinaryRational.Fraction) : Nat × Nat :=
  let raw := BinaryRawRational.decode total
  let factor := MeasuredEdgeBudgetLookup.lookup table raw.1
  (factor.1, raw.2 + factor.2 + 4)

theorem lookupStoredFactor_value {n : Nat}
    (table : Vector (Option RationalStrictBudget.Threshold) (n-1)) (total : BinaryRational.Fraction) :
    (lookupStoredFactor (MeasuredEdgeBudgetLookup.pack table) total).1 =
      UniversalEdgeBudgetProfile.lookup table (BinaryRational.decode total).value := by
  simp only [lookupStoredFactor, MeasuredEdgeBudgetLookup.lookup_value, BinaryRawRational.decode_value]

def storedFactorLookupBudget (entries totalWidth comparisonWidth : Nat) : Nat :=
  40*(totalWidth+1)^2 + (1 + entries*(BinaryRawRational.budget comparisonWidth+3)) + 4

theorem lookupStoredFactor_paid {m totalWidth comparisonWidth : Nat}
    (table : Vector MeasuredEdgeBudgetLookup.Entry m) (total : BinaryRational.Fraction)
    (fits : BinaryRational.StoredBounded total totalWidth) (width : totalWidth ≤ comparisonWidth)
    (entries : ∀ i, (MeasuredEdgeBudgetLookup.selected table i).fits comparisonWidth) :
    (lookupStoredFactor table total).2 ≤ storedFactorLookupBudget m totalWidth comparisonWidth := by
  have rawFits : (BinaryRawRational.decode total).1.Bounded comparisonWidth := by
    rw [BinaryRawRational.decode_value]
    exact RawNonnegativeRational.Code.bounded_mono (BinaryFractionalRows.stored_raw_bound fits) width
  have decodeFee := BinaryRawRational.decode_paid fits
  have lookupFee := MeasuredEdgeBudgetLookup.lookup_paid table (BinaryRawRational.decode total).1 rawFits entries
  exact Nat.add_le_add_right (Nat.add_le_add decodeFee lookupFee) 4

theorem lookupOriginalStoredFactor_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (table : Vector (Option RationalStrictBudget.Threshold) (n-1)) :
    (lookupStoredFactor (MeasuredEdgeBudgetLookup.pack table)
      (MeasuredUnitBudgetPreparation.arcMass A w).1).1 =
      UniversalEdgeBudgetProfile.lookup table (originalTotal A w) := by
  rw [lookupStoredFactor_value, MeasuredUnitBudgetPreparation.arcMass_value]

/-- Compose the stored budget test with the paid-mask guard and lazy
comparison against a supplied packed catalogue. -/
def singletonPaidPreparedWork {n : Nat}
    (table : Unit → Vector MeasuredEdgeBudgetLookup.Entry (n-1))
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) × Nat :=
  let total := MeasuredUnitBudgetPreparation.arcMass A w
  let below := originalBelowUnit total.1
  let guarded := singletonPaidWorkWithStages below.1 (fun _ => unitPaidTwoHopCover A w)
    (fun _ => lookupStoredFactor (table ()) total.1) A w
  (guarded.1, total.2 + below.2 + 20*n*n + 12*n + 4 + guarded.2)

theorem singletonPaidPreparedWork_refines {n width : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    let total := (MeasuredUnitBudgetPreparation.arcMass A w).1
    let prepared := singletonPaidPreparedWork (fun _ => MeasuredEdgeBudgetLookup.pack (table ())) A w
    let prior := singletonPaidBudgetWork table A w
    prepared.1 = prior.1 ∧ prepared.2 ≤ prior.2 + (unitPaidTwoHopCover A w).2 +
      (lookupStoredFactor (MeasuredEdgeBudgetLookup.pack (table ())) total).2 := by
  let total := MeasuredUnitBudgetPreparation.arcMass A w
  let below := originalBelowUnit total.1
  let cover := unitPaidTwoHopCover A w
  let factor := lookupStoredFactor (MeasuredEdgeBudgetLookup.pack (table ())) total.1
  have guard := (unitPaidTwoHopCover_spec A w (fun e => fits e.1 e.2)).1
  have lookup := lookupOriginalStoredFactor_value A w (table ())
  have stages := singletonPaidWorkWithStages_fees below.1 (fun _ => cover)
    (fun _ => factor) A w (Nat.le_refl _) (Nat.le_refl _)
  have refined : singletonPaidWorkWithStages below.1
      (fun _ => (cover.1,0)) (fun _ => (factor.1,0)) A w =
      singletonPaidWorkFromBudget below.1 (fun _ => (BinaryRational.decode total.1).value) table A w := by
    simp only [cover, guard, factor, total, lookupOriginalStoredFactor_value, singletonPaidWorkFromBudget,
      MeasuredUnitBudgetPreparation.arcMass_value]
  rw [refined] at stages
  constructor
  · exact stages.1
  · have combined := Nat.add_le_add_left stages.2 (total.2 + below.2 + 20*n*n + 12*n + 4)
    simpa only [singletonPaidPreparedWork, singletonPaidBudgetWork, total, below, cover, factor,
      Nat.add_assoc] using combined

def singletonPreparedWorkBudget (n width profileWidth : Nat) : Nat :=
  let totalWidth := n*n*(width+1)+1
  singletonOriginalBudgetCost n width + ChargedEdgeThresholdDemands.demandBudget n width +
    3 * MeasuredDirectDemandClosure.packedChecksBudget n (n*n) +
    (MeasuredHeavyMask.budget n width + packedTwoHopCoverBudget n + 4) +
    storedFactorLookupBudget (n-1) totalWidth (max totalWidth profileWidth)

theorem singletonPaidPreparedWork_paid {n width profileWidth : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    (entries : ∀ i, (MeasuredEdgeBudgetLookup.selected (MeasuredEdgeBudgetLookup.pack (table ())) i).fits
      (max (n*n*(width+1)+1) profileWidth)) :
    (singletonPaidPreparedWork (fun _ => MeasuredEdgeBudgetLookup.pack (table ())) A w).2 ≤
      singletonPreparedWorkBudget n width profileWidth := by
  have measured := (singletonPaidPreparedWork_refines table A w fits).2
  have prior := singletonPaidBudgetWork_bound table A w positive fits
  have cover := (unitPaidTwoHopCover_spec A w (fun e => fits e.1 e.2)).2
  have total := (MeasuredUnitBudgetPreparation.arcMass_bounds A w positive (fun e => fits e.1 e.2)).1
  have factor := lookupStoredFactor_paid (MeasuredEdgeBudgetLookup.pack (table ()))
    (MeasuredUnitBudgetPreparation.arcMass A w).1 total (le_max_left _ _) entries
  exact measured.trans (Nat.add_le_add (Nat.add_le_add prior cover) factor)

open BinaryArithmetic (value) in
private def paidThreshold (factor : Nat) (positive : 0 < factor) : BinaryRational.Fraction × Nat :=
  let word := BinaryNaturalView.encode factor
  let den := false :: false :: false :: word.1
  (⟨[true], den, by
    simp [den, value, word, BinaryNaturalView.encode_value]
    omega⟩, word.2 + 8)

private theorem paidThreshold_value (factor : Nat) (positive : 0 < factor) :
    (BinaryRational.decode (paidThreshold factor positive).1).value = 1 / (8*(factor : ℚ≥0)) := by
  simp [paidThreshold, BinaryRational.decode, RawNonnegativeRational.Code.value,
    BinaryArithmetic.value, BinaryNaturalView.encode_value]
  ring

private theorem paidThreshold_bound {n factor : Nat} (positive : 0 < factor) (fits : factor ≤ n) :
    BinaryRational.StoredBounded (paidThreshold factor positive).1 (n+3) ∧
      (paidThreshold factor positive).2 ≤ 16*(n+1)^2+8 := by
  have width : factor.size ≤ n := (Nat.size_le.mpr factor.lt_two_pow_self).trans fits
  have encodeFee := BinaryNaturalView.encode_paid factor
  have bound : 16*(factor.size+1)^2 ≤ 16*(n+1)^2 := by gcongr
  constructor
  · constructor
    · simp [paidThreshold]
    · simpa [paidThreshold, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using width
  · exact Nat.add_le_add_right (encodeFee.trans bound) 8

private def emptyPaidMask (n : Nat) : Adjacency n :=
  Vector.replicate n (Vector.replicate n false)

/-- Build the same closed paid mask at the chosen factor with bounded binary
comparisons. Factor zero has the empty mask and keeps all residual arcs. -/
def paidMaskWork {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    (Adjacency n × Adjacency n) × Nat :=
  if positive : 0 < factor then
    let threshold := paidThreshold factor positive
    let scanned := MeasuredHeavyMask.scanAt A w threshold.1
    (scanned.1, threshold.2 + scanned.2 + 4)
  else ((emptyPaidMask n, A), 6*n*n+8)

private theorem paidThreshold_cut {n : Nat} (A : Adjacency n) (w : Weights n)
    (factor : Nat) (positive : 0 < factor) :
    MeasuredHeavyMask.atThreshold A w (paidThreshold factor positive).1 = paidEdges A w factor := by
  ext e
  simp only [MeasuredHeavyMask.atThreshold, paidEdges, paidThreshold_value, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  have nonzero : (0 : ℚ≥0) < 8*(factor : ℚ≥0) := by positivity
  rw [div_le_iff₀ nonzero, mul_comm]

def paidMaskWorkBudget (n width : Nat) : Nat :=
  16*(n+1)^2+8+MeasuredHeavyMask.budgetAt n width (n+3)+4+(6*n*n+8)

theorem paidMaskWork_spec {n width factor : Nat} (A : Adjacency n) (w : Weights n)
    (factorFits : factor ≤ n) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    let result := paidMaskWork A w factor
    MeasuredCommonArcs.maskSupport result.1.1 = paidEdges A w factor ∧
      result.1.2 = remove A (paidEdges A w factor) ∧ result.2 ≤ paidMaskWorkBudget n width := by
  by_cases positive : 0 < factor
  · obtain ⟨word, fee⟩ := paidThreshold_bound positive factorFits
    obtain ⟨support, residual, scanFee⟩ :=
      MeasuredHeavyMask.scan_spec_at A w (paidThreshold factor positive).1 word (fun e => fits e.1 e.2)
    rw [paidThreshold_cut A w factor positive] at support residual
    simp only [paidMaskWork, positive, dite_true, support, residual, true_and]
    unfold paidMaskWorkBudget
    omega
  · have zero : factor = 0 := by omega
    subst factor
    have cut : paidEdges A w 0 = ∅ := by simp [paidEdges]
    have empty : MeasuredCommonArcs.maskSupport (emptyPaidMask n) = ∅ := by
      ext e
      simp [MeasuredCommonArcs.mem_maskSupport, emptyPaidMask]
    have same : remove A ∅ = A := by
      apply Vector.ext
      intro i hi
      apply Vector.ext
      intro j hj
      simp [remove]
    simp only [paidMaskWork, Nat.lt_irrefl, dite_false, cut, empty, same, true_and]
    unfold paidMaskWorkBudget
    omega

theorem lookupStoredFactor_le {m : Nat} (table : Vector MeasuredEdgeBudgetLookup.Entry m)
    (total : BinaryRational.Fraction) : (lookupStoredFactor table total).1 ≤ m := by
  unfold lookupStoredFactor MeasuredEdgeBudgetLookup.lookup
  dsimp only
  exact List.countP_le_length.trans (by simp)

theorem paidMaskWork_flags {n width factor : Nat} (A : Adjacency n) (w : Weights n)
    (factorFits : factor ≤ n) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (paidMaskWork A w factor).1.1 = DirectDemandWire.mask (paidEdges A w factor) := by
  have support := (paidMaskWork_spec A w factorFits fits).1
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  apply Bool.eq_iff_iff.mpr
  let e : Edge n := (⟨i,hi⟩,⟨j,hj⟩)
  have cell := (MeasuredCommonArcs.mem_maskSupport (paidMaskWork A w factor).1.1 e).symm
  rw [support] at cell
  simpa only [DirectDemandWire.mask, Vector.getElem_ofFn, decide_eq_true_eq] using cell

private def checkedPaidMask {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (mask : Adjacency n) : Option (Finset (Edge n)) × Nat :=
  let checked := MeasuredDirectDemandClosure.packedChecks A D mask
  if checked.1 then
    let output := MeasuredResidualLift.lift mask ∅
    (some output.1, checked.2 + output.2 + 4)
  else (none, checked.2 + 3)

private theorem checkedPaidMask_value {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (mask : Adjacency n) :
    (checkedPaidMask A D mask).1 = if (MeasuredDirectDemandClosure.packedChecks A D mask).1 then
      some (MeasuredCommonArcs.maskSupport mask) else none := by
  unfold checkedPaidMask
  dsimp only
  split <;> simp [MeasuredResidualLift.lift_value]

/-- Run the packed paid-cut branches with the reached stages recorded. The
factor-one residual and mask are shared between the guard and its cut check. -/
def singletonPaidCompleteWork {n : Nat}
    (table : Unit → Vector MeasuredEdgeBudgetLookup.Entry (n-1))
    (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n)) × Nat :=
  let total := MeasuredUnitBudgetPreparation.arcMass A w
  let below := originalBelowUnit total.1
  let initial := total.2 + below.2 + 20*n*n + 12*n + 4
  if below.1 then (some ∅, initial)
  else
    let unit := paidMaskWork A w 1
    let cover := packedTwoHopCover unit.1.2
    let guarded := initial + unit.2 + cover.2 + 4
    if cover.1 then (some ∅, guarded)
    else
      let demands := ChargedEdgeThresholdDemands.demands A w
      let first := MeasuredDirectDemandClosure.packedChecks A demands.1 (emptyPaidMask n)
      let firstFee := guarded + demands.2 + first.2 + 4
      if first.1 then (some ∅, firstFee)
      else
        let second := checkedPaidMask A demands.1 unit.1.1
        let secondFee := firstFee + second.2 + 4
        if second.1.isSome then (second.1, secondFee)
        else
          let factor := lookupStoredFactor (table ()) total.1
          let chosen := paidMaskWork A w factor.1
          let final := checkedPaidMask A demands.1 chosen.1.1
          (final.1, secondFee + factor.2 + chosen.2 + final.2 + 4)

theorem singletonPaidCompleteWork_value {n width : Nat} (vertices : 2 ≤ n)
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (singletonPaidCompleteWork (fun _ => MeasuredEdgeBudgetLookup.pack (table ())) A w).1 =
      singletonPaidUsing table A w := by
  let total := MeasuredUnitBudgetPreparation.arcMass A w
  let factor := lookupStoredFactor (MeasuredEdgeBudgetLookup.pack (table ())) total.1
  have factorCap : factor.1 ≤ n := (lookupStoredFactor_le _ _).trans (Nat.sub_le ..)
  have unitCap : (1 : Nat) ≤ n := by omega
  have one := paidMaskWork_spec A w unitCap fits
  have noMask : emptyPaidMask n = DirectDemandWire.mask (∅ : Finset (Edge n)) := by
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp [emptyPaidMask, DirectDemandWire.mask]
  have support (X : Finset (Edge n)) : MeasuredCommonArcs.maskSupport (DirectDemandWire.mask X) = X := by
    ext e
    simp [MeasuredCommonArcs.mem_maskSupport, DirectDemandWire.mask]
  have chosenFlags := paidMaskWork_flags A w factorCap fits
  simp only [factor, total, lookupOriginalStoredFactor_value] at chosenFlags
  simp only [singletonPaidCompleteWork, originalBelowUnit_value, decide_eq_true_eq, apply_ite Prod.fst,
    packedTwoHopCover_value, one.2.1, noMask, checkedPaidMask_value, lookupOriginalStoredFactor_value,
    paidMaskWork_flags A w unitCap fits, chosenFlags, support]
  rw [congrFun (congrFun (congrFun (congrFun singletonPaid_compiler_eq n) table) A) w]
  simp only [singletonPaidPacked, singletonPaidWithCheck, vertices, true_and]
  simp only [factor, total, lookupOriginalStoredFactor_value] at *
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split <;> simp_all

private theorem checkedPaidMask_paid {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (mask : Adjacency n) :
    (checkedPaidMask A D mask).2 ≤ MeasuredDirectDemandClosure.packedChecksBudget n D.length +
      MeasuredResidualLift.budget n + 4 := by
  have check := MeasuredDirectDemandClosure.packedChecks_paid A D mask
  have lift := MeasuredResidualLift.lift_paid mask ∅ (by simp)
  simp only [checkedPaidMask]
  split <;> dsimp only <;> omega

def singletonCompleteWorkBudget (n width profileWidth : Nat) : Nat :=
  let totalWidth := n*n*(width+1)+1
  singletonOriginalBudgetCost n width + 2 * paidMaskWorkBudget n width +
    packedTwoHopCoverBudget n + ChargedEdgeThresholdDemands.demandBudget n width +
    3 * MeasuredDirectDemandClosure.packedChecksBudget n (n*n) +
    2 * (MeasuredResidualLift.budget n + 4) +
    storedFactorLookupBudget (n-1) totalWidth (max totalWidth profileWidth) + 16

theorem singletonPaidCompleteWork_paid {n width profileWidth : Nat} (vertices : 2 ≤ n)
    (table : Unit → Vector MeasuredEdgeBudgetLookup.Entry (n-1))
    (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    (entries : ∀ i, (MeasuredEdgeBudgetLookup.selected (table ()) i).fits
      (max (n*n*(width+1)+1) profileWidth)) :
    (singletonPaidCompleteWork table A w).2 ≤ singletonCompleteWorkBudget n width profileWidth := by
  let total := MeasuredUnitBudgetPreparation.arcMass A w
  let factor := lookupStoredFactor (table ()) total.1
  let unit := paidMaskWork A w 1
  let chosen := paidMaskWork A w factor.1
  let D := ChargedEdgeThresholdDemands.demands A w
  let checkCap := MeasuredDirectDemandClosure.packedChecksBudget n (n*n)
  obtain ⟨totalFits, sumFee⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds A w positive
    (fun e => fits e.1 e.2)
  have one : BinaryRational.StoredBounded BinaryRational.one (n*n*(width+1)+1) := by
    constructor <;> simp [BinaryRational.one]
  have compareFee := BinaryRational.le_charge one totalFits
  rw [show n*n*(width+1)+1+1 = n*n*(width+1)+2 by omega] at compareFee
  have factorCap : factor.1 ≤ n := (lookupStoredFactor_le _ _).trans (Nat.sub_le ..)
  have factorFee := lookupStoredFactor_paid (table ()) total.1 totalFits (le_max_left _ _) entries
  have unitFee := (paidMaskWork_spec A w (factor := 1) (by omega) fits).2.2
  have chosenFee := (paidMaskWork_spec A w factorCap fits).2.2
  have coverFee := packedTwoHopCover_paid unit.1.2
  have demandFee := ChargedEdgeThresholdDemands.demands_paid A w fits
  have length : D.1.length ≤ n*n := by
    rw [ChargedEdgeThresholdDemands.demands_value]
    unfold RationalEdgeThresholds.demands
    exact List.length_filter_le .. |>.trans (by simp [List.length_flatMap])
  have checkBound : MeasuredDirectDemandClosure.packedChecksBudget n D.1.length ≤ checkCap := by
    unfold checkCap MeasuredDirectDemandClosure.packedChecksBudget
    exact Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) _) _) _
  have firstFee := (MeasuredDirectDemandClosure.packedChecks_paid A D.1 (emptyPaidMask n)).trans checkBound
  have secondFee := (checkedPaidMask_paid A D.1 unit.1.1).trans
    (Nat.add_le_add_right (Nat.add_le_add_right checkBound _) _)
  have finalFee := (checkedPaidMask_paid A D.1 chosen.1.1).trans
    (Nat.add_le_add_right (Nat.add_le_add_right checkBound _) _)
  dsimp only [total, factor, unit, chosen, D, checkCap] at factorFee chosenFee coverFee firstFee secondFee finalFee
  unfold singletonPaidCompleteWork singletonCompleteWorkBudget singletonOriginalBudgetCost
  dsimp only
  by_cases small : (originalBelowUnit (MeasuredUnitBudgetPreparation.arcMass A w).1).1 = true
  · rw [ite_eq_left small]
    dsimp only [originalBelowUnit]
    omega
  rw [ite_eq_right small]
  by_cases short : (packedTwoHopCover (paidMaskWork A w 1).1.2).1 = true
  · rw [ite_eq_left short]
    dsimp only [originalBelowUnit]
    omega
  rw [ite_eq_right short]
  by_cases empty : (MeasuredDirectDemandClosure.packedChecks A
      (ChargedEdgeThresholdDemands.demands A w).1 (emptyPaidMask n)).1 = true
  · rw [ite_eq_left empty]
    dsimp only [originalBelowUnit]
    omega
  rw [ite_eq_right empty]
  by_cases paid : (checkedPaidMask A (ChargedEdgeThresholdDemands.demands A w).1
      (paidMaskWork A w 1).1.1).1.isSome = true
  · rw [ite_eq_left paid]
    dsimp only [originalBelowUnit]
    omega
  · rw [ite_eq_right paid]
    dsimp only [originalBelowUnit]
    omega

theorem singletonPaidUsing_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let W := totalEdgeWeight (graph A) (weights w)
    let a := efg n W
    let result := singletonPaidUsing (fun _ => UniversalEdgeBudgetProfile.build n) A w
    (result.isSome = true ↔ W < 1 ∨ Good A w (paidEdges A w a)) ∧
    ∀ X ∈ result, Good A w X ∧ ∀ e ∈ X, 1 ≤ 8*(a : ℝ)*(originalWeight A w e : ℝ) := by
  dsimp only [singletonPaidUsing, singletonPaidWithCheck]
  simp only [UniversalEdgeBudgetProfile.lookup_build, RationalTunableEdgeFamily.originalTotal_value]
  let W := totalEdgeWeight (graph A) (weights w)
  let a := efg n W
  let paid := paidEdges A w a
  let unitPaid := paidEdges A w 1
  have actual : paid ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  have small : originalTotal A w < 1 ↔ W < 1 := by
    have casted := (NNRat.cast_lt (K := ℝ≥0) (p := originalTotal A w) (q := 1)).symm
    simpa only [NNRat.cast_one, RationalTunableEdgeFamily.originalTotal_value] using casted
  by_cases below : originalTotal A w < 1
  · rw [ite_eq_left below]
    refine ⟨⟨fun _ => Or.inl (small.mp below), fun _ => rfl⟩, ?_⟩
    intro X member
    have empty : (∅ : Finset (Edge n)) = X := by simpa using member
    subst X
    refine ⟨⟨Finset.empty_subset _, fun s t far => ?_⟩, by simp⟩
    exact TinyEdgePreprocessing.empty_cut_of_total_lt_one (graph A) (weights w) (small.mp below)
      s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp far)
  · rw [ite_eq_right below]
    have enough : ¬ W < 1 := fun h => below (small.mpr h)
    by_cases short : 2 ≤ n ∧ hasTwoHopCover (remove A unitPaid) = true
    case pos =>
      rw [ite_eq_left short]
      have valid := empty_good_of_twoHopCover A w short.2
      have paidGood : Good A w paid :=
        ⟨actual, fun s t far => edgeCutsPair_mono (Finset.empty_subset _) (valid.2 s t far)⟩
      refine ⟨⟨fun _ => Or.inr paidGood, fun _ => rfl⟩, ?_⟩
      intro X member
      have empty : (∅ : Finset (Edge n)) = X := by simpa using member
      subst X
      exact ⟨valid, by simp⟩
    rw [ite_eq_right short]
    by_cases emptyGood : Good A w ∅
    case pos =>
      rw [ite_eq_left ((RationalExactEdgeOracle.checkDemandCut_original_iff A w ∅).mpr emptyGood)]
      have paidGood : Good A w paid :=
        ⟨actual, fun s t far => edgeCutsPair_mono (Finset.empty_subset _) (emptyGood.2 s t far)⟩
      refine ⟨⟨fun _ => Or.inr paidGood, fun _ => rfl⟩, ?_⟩
      intro X member
      have empty : (∅ : Finset (Edge n)) = X := by simpa using member
      subst X
      exact ⟨emptyGood, by simp⟩
    have notEmpty : ¬ RationalExactEdgeOracle.checkDemandCut A (RationalEdgeThresholds.demands A w) ∅ = true :=
      fun h => emptyGood ((RationalExactEdgeOracle.checkDemandCut_original_iff A w ∅).mp h)
    rw [ite_eq_right notEmpty]
    have unitTest : (2 ≤ n ∧ RationalExactEdgeOracle.checkDemandCut A
        (RationalEdgeThresholds.demands A w) unitPaid = true) ↔ 2 ≤ n ∧ Good A w unitPaid :=
      and_congr_right fun _ => RationalExactEdgeOracle.checkDemandCut_original_iff A w unitPaid
    by_cases unitGood : 2 ≤ n ∧ Good A w unitPaid
    case pos =>
      rw [ite_eq_left (unitTest.mpr unitGood)]
      obtain ⟨paidGood, cap⟩ := unitPaid_at_original_factor A w unitGood.1 (le_of_not_gt enough) unitGood.2
      refine ⟨⟨fun _ => Or.inr paidGood, fun _ => rfl⟩, ?_⟩
      intro X member
      have chosen : unitPaid = X := by simpa using member
      subst X
      exact ⟨unitGood.2, cap⟩
    rw [ite_eq_right (fun h => unitGood (unitTest.mp h))]
    by_cases good : Good A w paid
    · rw [ite_eq_left ((RationalExactEdgeOracle.checkDemandCut_original_iff A w paid).mpr good)]
      refine ⟨⟨fun _ => Or.inr good, fun _ => rfl⟩, ?_⟩
      intro X member
      have chosen : paid = X := by simpa using member
      subst X
      refine ⟨good, fun e selected => ?_⟩
      have cap : (1 : ℚ≥0) ≤ 8*(a : ℚ≥0)*originalWeight A w e := (Finset.mem_filter.mp selected).2
      exact_mod_cast cap
    · have failed : ¬ RationalExactEdgeOracle.checkDemandCut A (RationalEdgeThresholds.demands A w) paid = true :=
        fun h => good ((RationalExactEdgeOracle.checkDemandCut_original_iff A w paid).mp h)
      rw [ite_eq_right failed]
      refine ⟨⟨fun h => Bool.noConfusion h, fun h => (h.elim enough good).elim⟩, by simp⟩

end DirectedFlowCutGap.RationalFactorTunedResidual
