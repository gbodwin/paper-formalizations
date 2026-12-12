import DirectedFlowCutGap.AddressedPositiveSupportWeights
import DirectedFlowCutGap.StoredDistanceTable

/-! Evaluate the positive-support condition with two charged stored
distance tables and exact rational comparisons. The charge combines
binary arithmetic and storage instructions in the existing cost model.
Concrete address widths and the Lean runtime are separate. -/
namespace DirectedFlowCutGap.AddressedPositiveSupportCheck

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open BinaryRational (Fraction StoredBounded)

private abbrev Table (n : ℕ) := Vector (Vector (Option Fraction) n) n

private def supportLimit (limit : ℕ) : Fraction × ℕ :=
  BinaryRawRational.encode (RawNonnegativeRational.Code.ofNat limit)

private def isDemand : Option Fraction → Bool × ℕ
  | none => (true,1)
  | some d => let tested := BinaryRational.le BinaryRational.one d; (tested.1,tested.2+2)

private def isShort (limit : Fraction) : Option Fraction → Bool × ℕ
  | none => (false,1)
  | some d => let tested := BinaryRational.le d limit; (tested.1,tested.2+2)

private def tests {n : ℕ} (demand support : Table n) (limit : Fraction) :
    Vector Bool (n*n) × ℕ :=
  EncodedRoundingInput.tabulate fun i =>
    let pair := (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n)).symm i
    let demandColumn := EncodedArrayStorage.readCallback demand pair.2
    let demandCell := EncodedArrayStorage.readCallback demandColumn.1 pair.1
    let supportColumn := EncodedArrayStorage.readCallback support pair.2
    let supportCell := EncodedArrayStorage.readCallback supportColumn.1 pair.1
    let demanded := isDemand demandCell.1
    let short := isShort limit supportCell.1
    (demanded.1 && short.1, demandColumn.2 + demandCell.2 + supportColumn.2 + supportCell.2 +
      demanded.2 + short.2 + 3)

def check {n : ℕ} (A : Adjacency n) (w q : Weights n) (limit : ℕ) : Bool × ℕ :=
  let prepared := AddressedPositiveSupportWeights.prepare q
  let original := StoredDistanceTable.binaryTable A w
  let support := StoredDistanceTable.binaryTable A prepared.1
  let bound := supportLimit limit
  let qualified := tests original.1 support.1 bound.1
  (qualified.1.any id,
    prepared.2 + original.2 + support.2 + bound.2 + qualified.2 + 10*(n*n) + 5)


private theorem distance_exact {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (dimension : n.size ≤ width) (bounded : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (s t : Fin n) :
    RationalSparsestEdgeDistances.observe
      ((((StoredDistanceTable.binaryTable A w).1.get t).get s).map fun d => (BinaryRational.decode d).value) =
      edgeDistance (graph A) (weights w) s t := by
  rw [(StoredDistanceTable.binaryTable_refines A w dimension bounded).1,
    CachedDistanceTable.binaryTable_value, RationalSparsestEdgeDistances.distance_exact]

private theorem isDemand_value (entry : Option Fraction) :
    (isDemand entry).1 = true ↔ 1 ≤
      RationalSparsestEdgeDistances.observe (entry.map fun d => (BinaryRational.decode d).value) := by
  cases entry with
  | none => simp [isDemand,RationalSparsestEdgeDistances.observe]
  | some d =>
    simp only [isDemand, BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
      BinaryRational.decode_one, RawNonnegativeRational.Code.value_one, Option.map_some,
      RationalSparsestEdgeDistances.observe, ← ENNReal.coe_one, ENNReal.coe_le_coe]
    have coe : ((1 : ℚ≥0) : ℝ≥0) ≤ ((BinaryRational.decode d).value : ℝ≥0) ↔
        1 ≤ (BinaryRational.decode d).value := NNRat.cast_le
    simpa only [NNRat.cast_one] using coe.symm

private theorem prepared_width {n : ℕ} (q : Weights n) :
    ∀ s t : Fin n, StoredBounded (AddressedPositiveSupportWeights.prepare q).1[s.val][t.val] (n+1) :=
  fun s t => BinaryFractionalWalkBounds.stored_mono
    (AddressedPositiveSupportWeights.preparedWeight_stored q s t) (by omega)

private theorem nat_size_le_succ (n : ℕ) : n.size ≤ n+1 :=
  (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)

private theorem metric_path {n : ℕ} (q : Weights n) {G : Digraph (Fin n)} {s t : Fin n}
    (p : SimplePath G s t) :
    p.edgeWeight (AddressedPositiveSupportWeights.metric q) =
      ((p.edges.filter fun e => 0 < weights q e).card : ℝ≥0) := by
  unfold SimplePath.edgeWeight AddressedPositiveSupportWeights.metric
  rw [← Finset.sum_filter]
  simp

private theorem support_iff {n : ℕ} (A : Adjacency n) (q : Weights n) (limit : ℕ) (s t : Fin n) :
    let table := (StoredDistanceTable.binaryTable A (AddressedPositiveSupportWeights.prepare q).1).1
    (isShort (supportLimit limit).1 ((table.get t).get s)).1 = true ↔
      ∃ p : SimplePath (graph A) s t, (p.edges.filter fun e => 0 < weights q e).card ≤ limit := by
  intro table
  let metric := AddressedPositiveSupportWeights.metric q
  have exactDistance := distance_exact A (AddressedPositiveSupportWeights.prepare q).1
    (nat_size_le_succ n) (prepared_width q) s t
  rw [AddressedPositiveSupportWeights.prepare_value] at exactDistance
  change RationalSparsestEdgeDistances.observe (((table.get t).get s).map
    (fun d => (BinaryRational.decode d).value)) = edgeDistance (graph A) metric s t at exactDistance
  cases got : (table.get t).get s with
  | none =>
    simp only [Option.map_none,RationalSparsestEdgeDistances.observe,got] at exactDistance
    have absent := (edgeDistance_eq_top_iff (graph A) metric s t).mp exactDistance.symm
    constructor
    · simp [isShort]
    · rintro ⟨p,_⟩
      exact False.elim (absent ⟨p⟩)
  | some d =>
    simp only [got,isShort,BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true,
      supportLimit,BinaryRawRational.encode_value,RawNonnegativeRational.Code.value_ofNat] at exactDistance ⊢
    change (((BinaryRational.decode d).value : ℝ≥0) : ℝ≥0∞) = _ at exactDistance
    constructor
    · intro bound
      have reachable : Nonempty (SimplePath (graph A) s t) := by
        by_contra absent
        rw [(edgeDistance_eq_top_iff (graph A) metric s t).mpr absent] at exactDistance
        exact ENNReal.coe_ne_top exactDistance
      obtain ⟨p, distance⟩ := edgeDistance_attained metric reachable
      have same := ENNReal.coe_injective (exactDistance.trans distance)
      change _ = p.edgeWeight (AddressedPositiveSupportWeights.metric q) at same
      rw [metric_path] at same
      have realBound : ((BinaryRational.decode d).value : ℝ≥0) ≤ (limit : ℝ≥0) := by exact_mod_cast bound
      rw [same] at realBound
      exact ⟨p,by exact_mod_cast realBound⟩
    · rintro ⟨p,short⟩
      have bound := edgeDistance_le_weight metric p
      change edgeDistance (graph A) metric s t ≤
        (p.edgeWeight (AddressedPositiveSupportWeights.metric q) : ℝ≥0∞) at bound
      rw [← exactDistance,metric_path] at bound
      have inside := (ENNReal.coe_le_coe.mp bound).trans
        (by exact_mod_cast short : ((p.edges.filter fun e => 0 < weights q e).card : ℝ≥0) ≤ limit)
      exact_mod_cast inside


theorem check_iff {n width : ℕ} (A : Adjacency n) (w q : Weights n) (limit : ℕ)
    (dimension : n.size ≤ width) (bounded : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (check A w q limit).1 = true ↔
      ∃ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) ∧
        ∃ p : SimplePath (graph A) s t, (p.edges.filter fun e => 0 < weights q e).card ≤ limit := by
  let equiv := (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n))
  let original := (StoredDistanceTable.binaryTable A w).1
  let support := (StoredDistanceTable.binaryTable A (AddressedPositiveSupportWeights.prepare q).1).1
  let bound := (supportLimit limit).1
  let qualified := (tests original support bound).1
  have pairCheck (s t : Fin n) :
      qualified[(equiv (s,t)).val] = true ↔
        (s,t) ∈ edgeThresholdDemands (graph A) (weights w) ∧
          ∃ p : SimplePath (graph A) s t, (p.edges.filter fun e => 0 < weights q e).card ≤ limit := by
    have cell : qualified[(equiv (s,t)).val] =
        ((isDemand ((original.get t).get s)).1 && (isShort bound ((support.get t).get s)).1) := by
      unfold qualified tests
      rw [EncodedRoundingInput.tabulate_get]
      have same : (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n)).symm (equiv (s,t)) = (s,t) :=
        Equiv.symm_apply_apply equiv (s,t)
      simp only [same, EncodedArrayStorage.readCallback]
      rfl
    have demand : (isDemand ((original.get t).get s)).1 = true ↔
        (s,t) ∈ edgeThresholdDemands (graph A) (weights w) := by
      rw [isDemand_value]
      change 1 ≤ RationalSparsestEdgeDistances.observe
        ((((StoredDistanceTable.binaryTable A w).1.get t).get s).map fun d => (BinaryRational.decode d).value) ↔ _
      rw [distance_exact A w dimension bounded]
      rfl
    rw [cell,Bool.and_eq_true,demand]
    exact and_congr_right fun _ => support_iff A q limit s t
  change qualified.any id = true ↔ _
  rw [Vector.any_eq_true]
  constructor
  · rintro ⟨index,inside,found⟩
    let i : Fin (n*n) := ⟨index,inside⟩
    let pair := equiv.symm i
    have equal : equiv pair = i := Equiv.apply_symm_apply equiv i
    exact ⟨pair.1,pair.2,(pairCheck pair.1 pair.2).mp (by
      simpa only [Prod.eta,equal,id] using found)⟩
  · rintro ⟨s,t,found⟩
    exact ⟨(equiv (s,t)).val, (equiv (s,t)).isLt, (pairCheck s t).mpr found⟩

theorem check_refines {n : ℕ} (A : Adjacency n) (w q : Weights n) (limit : ℕ) :
    (check A w q limit).1 = RationalPositiveSupportSearch.check A w q limit := by
  let needed (edge : Fin n × Fin n) :=
    max w[edge.1.val][edge.2.val].num.length w[edge.1.val][edge.2.val].den.length
  let width := max n.size ((Finset.univ : Finset (Fin n × Fin n)).sup needed)
  have bounded (s t : Fin n) : StoredBounded w[s.val][t.val] width := by
    have fits : needed (s,t) ≤ width :=
      (Finset.le_sup (f := needed) (Finset.mem_univ (s,t))).trans (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans fits,(le_max_right _ _).trans fits⟩
  exact Bool.eq_iff_iff.mpr ((check_iff A w q limit (le_max_left _ _) bounded).trans
    (RationalPositiveSupportSearch.check_iff A w q limit).symm)


private theorem distance_stored {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (bounded : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) (s t : Fin n)
    {d : Fraction} (found : ((StoredDistanceTable.binaryTable A w).1.get t).get s = some d) :
    StoredBounded d (n*(width+2)+1) := by
  have widened (s t : Fin n) : StoredBounded w[s.val][t.val] (max n.size width) :=
    BinaryFractionalWalkBounds.stored_mono (bounded s t) (le_max_right _ _)
  rw [(StoredDistanceTable.binaryTable_refines A w (le_max_left _ _) widened).1] at found
  simp only [CachedDistanceTable.binaryTable,Vector.get_map,Vector.get_ofFn] at found
  exact CachedDistanceTable.binaryColumn_stored A w s t bounded found

private theorem limit_bounded (limit : ℕ) :
    (RawNonnegativeRational.Code.ofNat limit).Bounded limit.size := by
  constructor
  · exact Nat.le_of_lt (Nat.size_le.mp (Nat.le_refl limit.size))
  · exact Nat.one_le_pow _ _ (by decide)

private def comparisonBudget (width : ℕ) : ℕ := 2048*(width+1)^2+2

private theorem demand_paid {width : ℕ} (entry : Option Fraction)
    (enough : 1 ≤ width) (bounded : ∀ d, entry = some d → StoredBounded d width) :
    (isDemand entry).2 ≤ comparisonBudget width := by
  cases entry with
  | none => simp [isDemand,comparisonBudget]
  | some d =>
    have unit : StoredBounded BinaryRational.one 1 := by simp [StoredBounded,BinaryRational.one]
    have paid := BinaryRational.le_charge
      (BinaryFractionalWalkBounds.stored_mono unit enough) (bounded d rfl)
    exact Nat.add_le_add_right paid 2

private theorem short_paid {width : ℕ} (entry : Option Fraction) (limit : Fraction)
    (limitFit : StoredBounded limit width) (bounded : ∀ d, entry = some d → StoredBounded d width) :
    (isShort limit entry).2 ≤ comparisonBudget width := by
  cases entry with
  | none => simp [isShort,comparisonBudget]
  | some d =>
    exact Nat.add_le_add_right (BinaryRational.le_charge (bounded d rfl) limitFit) 2

private def comparisonWidth (n width limit : ℕ) : ℕ :=
  max (n*(width+2)+1) (max (n*3+1) (limit.size+1))

private def testsBudget (n width limit : ℕ) : ℕ :=
  n*n*(31 + 2*comparisonBudget (comparisonWidth n width limit)) +
    EncodedRoundingInput.arrayBound (n*n)

def budget (n width limit : ℕ) : ℕ :=
  AddressedPositiveSupportWeights.budget n width + StoredDistanceTable.tableBudget n width +
    StoredDistanceTable.tableBudget n (n+1) + 40*(limit.size+2)^2 +
    testsBudget n width limit + 10*(n*n) + 5


theorem check_paid {n width : ℕ} (A : Adjacency n) (w q : Weights n) (limit : ℕ)
    (dimension : n.size ≤ width) (originalBounds : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (numeratorBounds : ∀ s t : Fin n, q[s.val][t.val].num.length ≤ width) :
    (check A w q limit).2 ≤ budget n width limit := by
  let prepared := AddressedPositiveSupportWeights.prepare q
  let original := StoredDistanceTable.binaryTable A w
  let support := StoredDistanceTable.binaryTable A prepared.1
  let bound := supportLimit limit
  let B := comparisonWidth n width limit
  have originalWidth : n*(width+2)+1 ≤ B := le_max_left _ _
  have supportWidth : n*3+1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have boundWidth : limit.size+1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have oneFits : 1 ≤ B := (by omega : 1 ≤ n*3+1).trans supportWidth
  have boundFits : StoredBounded bound.1 B :=
    BinaryFractionalWalkBounds.stored_mono (BinaryRawRational.encode_width (limit_bounded limit)) boundWidth
  have tested : (tests original.1 support.1 bound.1).2 ≤ testsBudget n width limit := by
    unfold tests testsBudget
    apply EncodedRoundingInput.tabulate_bound
    intro i
    let e := (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n)).symm i
    let old := (original.1.get e.2).get e.1
    let fresh := (support.1.get e.2).get e.1
    have left := demand_paid old oneFits fun d found =>
      BinaryFractionalWalkBounds.stored_mono (distance_stored A w originalBounds e.1 e.2 found) originalWidth
    have right := short_paid fresh bound.1 boundFits fun d found =>
      BinaryFractionalWalkBounds.stored_mono
        (distance_stored A prepared.1 (AddressedPositiveSupportWeights.preparedWeight_stored q) e.1 e.2 found) supportWidth
    change 7+7+7+7 + (isDemand old).2 + (isShort bound.1 fresh).2 + 3 ≤
      31 + 2*comparisonBudget B
    omega
  have preparePaid := AddressedPositiveSupportWeights.prepare_paid q numeratorBounds
  have originalPaid := StoredDistanceTable.binaryTable_paid A w dimension originalBounds
  have supportPaid := StoredDistanceTable.binaryTable_paid A prepared.1
    (nat_size_le_succ n) (prepared_width q)
  have limitPaid := BinaryRawRational.encode_paid (limit_bounded limit)
  change prepared.2 + original.2 + support.2 + bound.2 +
    (tests original.1 support.1 bound.1).2 + 10*(n*n) + 5 ≤ budget n width limit
  unfold budget
  change prepared.2 ≤ _ at preparePaid
  change original.2 ≤ _ at originalPaid
  change support.2 ≤ _ at supportPaid
  change bound.2 ≤ _ at limitPaid
  omega

end DirectedFlowCutGap.AddressedPositiveSupportCheck
