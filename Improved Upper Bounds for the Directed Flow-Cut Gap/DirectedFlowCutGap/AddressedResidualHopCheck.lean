import DirectedFlowCutGap.CertifiedResidualHopGuard
import DirectedFlowCutGap.StoredDistanceTable

/-! Compare the unit-length residual distances produced by the addressed
node-pair table with the proved short-path predicate. -/
namespace DirectedFlowCutGap.AddressedResidualHopCheck

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open BinaryRational (Fraction StoredBounded)

private def unitWeights (n : ℕ) : Weights n :=
  Vector.replicate n (Vector.replicate n BinaryRational.one)

private theorem unit_stored {n : ℕ} (s t : Fin n) :
    StoredBounded ((unitWeights n).get s |>.get t) 1 := by
  simp [unitWeights, StoredBounded, BinaryRational.one]

private theorem unit_value (n : ℕ) : weights (unitWeights n) = fun _ => 1 := by
  funext e
  rcases e with ⟨s,t⟩
  simp [weights, RationalEdgeThresholds.cost, BinaryFractionalWalkOracle.decodeCost, unitWeights]

private def cutoff (limit : ℕ) : Fraction × ℕ :=
  BinaryRawRational.encode (RawNonnegativeRational.Code.ofNat limit)

private def compare (limit : Fraction) : Option Fraction → Bool × ℕ
  | none => (true, 1)
  | some d => let tested := BinaryRational.le d limit; (tested.1, tested.2 + 2)

private def comparisons {n : ℕ} (table : Vector (Vector (Option Fraction) n) n) (limit : Fraction) :
    Vector Bool (n*n) × ℕ :=
  EncodedRoundingInput.tabulate fun i =>
    let pair := (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n)).symm i
    let column := EncodedArrayStorage.readCallback table pair.2
    let cell := EncodedArrayStorage.readCallback column.1 pair.1
    let tested := compare limit cell.1
    (tested.1, column.2 + cell.2 + tested.2)

/-- Materialize one addressed unit-distance table, then check every stored pair. -/
def check {n : ℕ} (A : Adjacency n) (limit : ℕ) : Bool × ℕ :=
  let distances := StoredDistanceTable.binaryTable A (unitWeights n)
  let bound := cutoff limit
  let tested := comparisons distances.1 bound.1
  (decide (∀ i : Fin (n*n), tested.1[i.val] = true),
    distances.2 + bound.2 + tested.2 + 3*(n*n) + 5)

private theorem pair_exact {n : ℕ} (A : Adjacency n) (s t : Fin n) :
    let distances := (StoredDistanceTable.binaryTable A (unitWeights n)).1
    RationalSparsestEdgeDistances.observe
        (((distances.get t).get s).map (fun d => (BinaryRational.decode d).value)) =
      edgeDistance (graph A) (fun _ => 1) s t := by
  have vertices : n.size ≤ n+1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
  have inputs (s t : Fin n) : StoredBounded (unitWeights n)[s.val][t.val] (n+1) :=
    BinaryFractionalWalkBounds.stored_mono (unit_stored s t) (by omega)
  have refined := (StoredDistanceTable.binaryTable_refines A (unitWeights n) vertices inputs).1
  dsimp only
  rw [refined, CachedDistanceTable.binaryTable_value, RationalSparsestEdgeDistances.distance_exact, unit_value]

private theorem weight_one {n : ℕ} {G : Digraph (Fin n)} {s t : Fin n} (path : SimplePath G s t) :
    path.edgeWeight (fun _ => 1) = path.edges.card := by
  simp [SimplePath.edgeWeight]

private theorem comparison_iff {n : ℕ} (A : Adjacency n) (limit : ℕ) (s t : Fin n) :
    let table := (StoredDistanceTable.binaryTable A (unitWeights n)).1
    (compare (cutoff limit).1 ((table.get t).get s)).1 = true ↔
      Nonempty (SimplePath (graph A) s t) → ∃ path : SimplePath (graph A) s t, path.edges.card ≤ limit := by
  intro table
  have exactDistance := pair_exact A s t
  change RationalSparsestEdgeDistances.observe
    (((table.get t).get s).map (fun d => (BinaryRational.decode d).value)) = _ at exactDistance
  cases got : (table.get t).get s with
  | none =>
    simp only [compare, Option.map_none, RationalSparsestEdgeDistances.observe, got] at exactDistance ⊢
    have absent := (edgeDistance_eq_top_iff (graph A) (fun _ => 1) s t).mp exactDistance.symm
    exact ⟨fun _ reached => False.elim (absent reached), fun _ => trivial⟩
  | some d =>
    simp only [got, compare, BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
      cutoff, BinaryRawRational.encode_value, RawNonnegativeRational.Code.value_ofNat] at exactDistance ⊢
    change (((BinaryRational.decode d).value : ℝ≥0) : ℝ≥0∞) = _ at exactDistance
    constructor
    · intro bound reached
      obtain ⟨path, exactPath⟩ := edgeDistance_attained (fun _ => 1) reached
      have same := ENNReal.coe_injective (exactDistance.trans exactPath)
      rw [weight_one] at same
      have realBound : ((BinaryRational.decode d).value : ℝ≥0) ≤ (limit : ℝ≥0) := by exact_mod_cast bound
      rw [same] at realBound
      exact ⟨path, by exact_mod_cast realBound⟩
    · intro bound
      have reachable : Nonempty (SimplePath (graph A) s t) := by
        by_contra absent
        rw [(edgeDistance_eq_top_iff (graph A) (fun _ => 1) s t).mpr absent] at exactDistance
        exact ENNReal.coe_ne_top exactDistance
      obtain ⟨path, short⟩ := bound reachable
      have shorter := edgeDistance_le_weight (fun _ => 1) path
      rw [← exactDistance, weight_one] at shorter
      have grew := (ENNReal.coe_le_coe.mp shorter).trans (by exact_mod_cast short : (path.edges.card : ℝ≥0) ≤ limit)
      exact_mod_cast grew

theorem check_iff {n : ℕ} (A : Adjacency n) (limit : ℕ) :
    (check A limit).1 = true ↔ ∀ s t, Nonempty (SimplePath (graph A) s t) →
      ∃ path : SimplePath (graph A) s t, path.edges.card ≤ limit := by
  let equiv := (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n))
  let table := (StoredDistanceTable.binaryTable A (unitWeights n)).1
  have read (s t : Fin n) : (comparisons table (cutoff limit).1).1[(equiv (s,t)).val] =
      (compare (cutoff limit).1 ((table.get t).get s)).1 := by
    unfold comparisons
    rw [EncodedRoundingInput.tabulate_get]
    have pair : (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n)).symm (equiv (s,t)) = (s,t) :=
      Equiv.symm_apply_apply equiv (s,t)
    simp only [pair, EncodedArrayStorage.readCallback]
    rfl
  simp only [check, decide_eq_true_eq]
  change (∀ i : Fin (n*n), (comparisons table (cutoff limit).1).1[i.val] = true) ↔ _
  constructor
  · intro all s t
    exact (comparison_iff A limit s t).mp ((read s t).symm.trans (all (equiv (s,t))))
  · intro short i
    let p := equiv.symm i
    have ok := (comparison_iff A limit p.1 p.2).mpr (short p.1 p.2)
    have found := (read p.1 p.2).trans ok
    change (comparisons table (cutoff limit).1).1[(equiv (equiv.symm i)).val] = true at found
    simpa only [Equiv.apply_symm_apply] using found

theorem check_refines {n : ℕ} (A : Adjacency n) (limit : ℕ) :
    (check A limit).1 = CertifiedResidualHopGuard.check (EncodedIntegerShortestPaths.graph A) limit :=
  Bool.eq_iff_iff.mpr ((check_iff A limit).trans (CertifiedResidualHopGuard.check_iff _ _).symm)

private theorem cutoff_bounded (limit : ℕ) : (RawNonnegativeRational.Code.ofNat limit).Bounded limit.size := by
  constructor
  · exact Nat.le_of_lt (Nat.size_le.mp (Nat.le_refl limit.size))
  · exact Nat.one_le_pow _ _ (by decide)

private def pairBudget (n limit : ℕ) : ℕ := 2048*(max (3*n+1) (limit.size+1)+1)^2+2

private theorem compare_paid {n : ℕ} (A : Adjacency n) (limit : ℕ) (s t : Fin n) :
    let table := (StoredDistanceTable.binaryTable A (unitWeights n)).1
    (compare (cutoff limit).1 ((table.get t).get s)).2 ≤ pairBudget n limit := by
  intro table
  cases found : (table.get t).get s with
  | none => simp [compare, pairBudget]
  | some d =>
    have vertices : n.size ≤ n+1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
    have inputs (s t : Fin n) : StoredBounded (unitWeights n)[s.val][t.val] (n+1) :=
      BinaryFractionalWalkBounds.stored_mono (unit_stored s t) (by omega)
    have refined := (StoredDistanceTable.binaryTable_refines A (unitWeights n) vertices inputs).1
    change (((StoredDistanceTable.binaryTable A (unitWeights n)).1.get t).get s) = some d at found
    rw [refined] at found
    simp only [CachedDistanceTable.binaryTable, Vector.get_map, Vector.get_ofFn] at found
    have distance : StoredBounded d (3*n+1) := by
      have bounded := CachedDistanceTable.binaryColumn_stored A (unitWeights n) s t unit_stored found
      simpa only [Nat.reduceAdd, Nat.mul_comm n 3] using bounded
    have limitWidth := BinaryRawRational.encode_width (cutoff_bounded limit)
    have charge := BinaryRational.le_charge
      (BinaryFractionalWalkBounds.stored_mono distance (le_max_left _ (limit.size+1)))
      (BinaryFractionalWalkBounds.stored_mono limitWidth (le_max_right (3*n+1) _))
    change (compare (cutoff limit).1 (some d)).2 ≤ _
    exact Nat.add_le_add_right charge 2

def budget (n limit : ℕ) : ℕ :=
  StoredDistanceTable.tableBudget n (n+1) + 40*(limit.size+2)^2 +
    (n*n*(14+pairBudget n limit)+EncodedRoundingInput.arrayBound (n*n)) + 3*(n*n) + 5

theorem check_paid {n : ℕ} (A : Adjacency n) (limit : ℕ) : (check A limit).2 ≤ budget n limit := by
  have vertices : n.size ≤ n+1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
  have inputs (s t : Fin n) : StoredBounded (unitWeights n)[s.val][t.val] (n+1) :=
    BinaryFractionalWalkBounds.stored_mono (unit_stored s t) (by omega)
  have tablePaid := StoredDistanceTable.binaryTable_paid A (unitWeights n) vertices inputs
  have cutoffPaid := BinaryRawRational.encode_paid (cutoff_bounded limit)
  let table := (StoredDistanceTable.binaryTable A (unitWeights n)).1
  have tests : (comparisons table (cutoff limit).1).2 ≤
      n*n*(14+pairBudget n limit)+EncodedRoundingInput.arrayBound (n*n) := by
    unfold comparisons
    apply EncodedRoundingInput.tabulate_bound
    intro i
    let pair := (finProdFinEquiv : (Fin n × Fin n) ≃ Fin (n*n)).symm i
    change 14 + (compare (cutoff limit).1 ((table.get pair.2).get pair.1)).2 ≤ _
    exact Nat.add_le_add_left (compare_paid A limit pair.1 pair.2) 14
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add tablePaid cutoffPaid) tests) _) _

end DirectedFlowCutGap.AddressedResidualHopCheck
