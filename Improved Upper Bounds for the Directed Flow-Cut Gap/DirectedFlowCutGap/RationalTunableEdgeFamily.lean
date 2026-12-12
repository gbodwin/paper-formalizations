import DirectedFlowCutGap.RationalFactorSensitiveHorizon
import DirectedFlowCutGap.RationalExactEdgeOracle
import DirectedFlowCutGap.UniversalEdgeBudgetProfile

/-! Build the scaled rational edge family after a successful comparison
of the two exact budget factors. -/
namespace DirectedFlowCutGap.RationalTunableEdgeFamily

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph decodeCost)
open RationalEdgeThresholds (Weights weights cost demands_iff)
open RationalEdgeDecomposition (Good weightQ originalWeight originalWeight_eq originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalWeakFamily (History edgeRounds runEdge runEdge_length)
open ExactFlowCutGap (budgetScale budgetReweight efg)

def scale (k : Nat) : ℚ≥0 := ((k : ℚ≥0) + 1) / (k : ℚ≥0)

def cutoff (n k : Nat) : ℚ≥0 := ((n : ℚ≥0) * ((k : ℚ≥0) + 1))⁻¹

private theorem cast_scale (k : Nat) : (scale k : ℝ≥0) = budgetScale k := by
  simp only [scale, budgetScale, NNRat.cast_div, NNRat.cast_add, NNRat.cast_natCast, NNRat.cast_one]

private theorem scale_le_two {k : Nat} (positive : 0 < k) : scale k ≤ 2 := by
  have one : (1 : ℚ≥0) ≤ (k : ℚ≥0) := by exact_mod_cast positive
  rw [scale, div_le_iff₀ (by positivity : (0 : ℚ≥0) < (k : ℚ≥0)), two_mul]
  exact add_le_add_right one _

private theorem scale_mul_cutoff {n k : Nat} (vertices : 0 < n) (precision : 0 < k) :
    scale k * cutoff n k = ((n * k : Nat) : ℚ≥0)⁻¹ := by
  have n₀ : (n : ℚ≥0) ≠ 0 := by exact_mod_cast vertices.ne'
  have k₀ : (k : ℚ≥0) ≠ 0 := by exact_mod_cast precision.ne'
  rw [scale, cutoff, Nat.cast_mul]
  field_simp

def adjusted {n : Nat} (k : Nat) (q : ℚ≥0) : ℚ≥0 :=
  if q ≤ cutoff n k then 0 else scale k * q

def processed {n : Nat} (k : Nat) (w : Weights n) : Weights n :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (adjusted (n := n) k (weightQ w (u,v))))).1

theorem processed_value {n : Nat} (k : Nat) (w : Weights n) :
    weights (processed k w) = budgetReweight k (weights w) := by
  funext e
  rcases e with ⟨u, v⟩
  have decoded : weights (processed k w) (u, v) = (adjusted (n := n) k (weightQ w (u, v)) : ℝ≥0) := by
    simp [processed, weights, decodeCost, cost, BinaryRawRational.encode_eq]
  have guard : weightQ w (u, v) ≤ cutoff n k ↔ weights w (u, v) ≤
      ((n : ℝ≥0) * ((k : ℝ≥0) + 1))⁻¹ := by
    rw [← NNRat.cast_le (K := ℝ≥0)]
    simp only [cutoff, NNRat.cast_inv, NNRat.cast_mul, NNRat.cast_add, NNRat.cast_natCast, NNRat.cast_one]
    rfl
  rw [decoded, adjusted, budgetReweight]
  by_cases small : weightQ w (u, v) ≤ cutoff n k
  · rw [ite_eq_left small, ite_eq_left (guard.mp small), NNRat.cast_zero]
  · rw [ite_eq_right small, ite_eq_right (fun h => small (guard.mpr h)), NNRat.cast_mul, cast_scale]
    rfl

private theorem processed_originalWeight {n : Nat} (k : Nat) (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight A (processed k w) e = adjusted (n := n) k (originalWeight A w e) := by
  rcases e with ⟨u, v⟩
  by_cases arc : A[u.val][v.val] = true
  · simp [processed, originalWeight, arc, weightQ, decodeCost, cost, BinaryRawRational.encode_eq]
  · simp [originalWeight, adjusted, arc]

theorem good_original {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)} (valid : Good A (processed k w) X) :
    Good A w X := by
  refine ⟨valid.1, fun s t demand => valid.2 s t ((demands_iff A (processed k w) (s, t)).mpr ?_)⟩
  rw [processed_value]
  exact ExactFlowCutGap.budgetReweight_demands vertices precision (graph A) (weights w)
    ((demands_iff A w (s, t)).mp demand)

private theorem adjusted_le {n k : Nat} (precision : 0 < k) (q : ℚ≥0) :
    adjusted (n := n) k q ≤ 2 * q := by
  unfold adjusted
  split
  · exact zero_le
  · exact mul_le_mul_of_nonneg_right (scale_le_two precision) zero_le

private theorem adjusted_floor {n k : Nat} (vertices : 0 < n) (precision : 0 < k) (q : ℚ≥0)
    (positive : 0 < adjusted (n := n) k q) : ((n * k : Nat) : ℚ≥0)⁻¹ ≤ adjusted (n := n) k q := by
  by_cases small : q ≤ cutoff n k
  · simp [adjusted, small] at positive
  · rw [adjusted, ite_eq_right small, ← scale_mul_cutoff vertices precision]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge small) zero_le

theorem originalTotal_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (originalTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (weights w) := by
  rw [originalTotal, NNRat.cast_sum]
  simp only [originalWeight_eq]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum]
  exact WeakDecomposition.sum_actualEdgeWeight (graph A) (weights w)

def family {n : Nat} (k : Nat) (A : Adjacency n) (w : Weights n) (factor : Nat) : History (Edge n) :=
  if factor = 0 then ⟨fun _ => 1, [∅]⟩
  else runEdge (n * k) (originalTotal A w) (factor : ℚ≥0) (originalWeight A (processed k w))
    (RationalExactEdgeOracle.run A (processed k w))

theorem family_length {n : Nat} (k : Nat) (A : Adjacency n) (w : Weights n) (factor : Nat) :
    let cuts := (family k A w factor).cuts
    0 < cuts.length ∧ cuts.length ≤ edgeRounds (n * k) (originalTotal A w) := by
  unfold family
  split
  · exact ⟨Nat.one_pos, RationalWeakFamily.edgeRounds_pos ..⟩
  · simp only [runEdge_length, le_refl, and_true]
    exact RationalWeakFamily.edgeRounds_pos ..

private theorem preparedRationalOracle {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (A : Adjacency n) (w : Weights n) (factor : Nat)
    (cert : HasEdgeRoundingFactor (graph A) (weights (processed k w)) (factor : ℝ))
    (c : Edge n → ℚ≥0) :
    let X := RationalExactEdgeOracle.run A (processed k w) c
    Good A w X ∧ (∑ e ∈ X,c e) ≤ (factor : ℚ≥0)*∑ e,c e*originalWeight A (processed k w) e := by
  have typed : HasEdgeRoundingFactor (graph A) (weights (processed k w)) ((factor : ℚ≥0) : ℝ) := by
    simpa only [NNRat.cast_natCast] using cert
  have checked := RationalExactEdgeOracle.run_spec A (processed k w) c (factor : ℚ≥0) typed
  exact ⟨good_original vertices precision A w checked.1,checked.2⟩

private theorem preparedRealOracle {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (A : Adjacency n) (w : Weights n) (factor : Nat)
    (cert : HasEdgeRoundingFactor (graph A) (weights (processed k w)) (factor : ℝ))
    (c : Edge n → ℝ) (nonnegative : ∀ e, 0 ≤ c e) :
    ∃ X : Finset (Edge n), Good A w X ∧ (∑ e ∈ X,c e) ≤ (factor : ℝ) *
      mwPotential (fun e => (originalWeight A (processed k w) e : ℝ)) c := by
  obtain ⟨X,⟨arcs,cuts⟩,price⟩ := cert.real_cost_round c nonnegative
  refine ⟨X,good_original vertices precision A w ⟨arcs,fun s t demand => cuts s t
    ((demands_iff A (processed k w) (s,t)).mp demand)⟩,?_⟩
  have same (e : Edge n) : (originalWeight A (processed k w) e : ℝ) =
      (actualEdgeWeight (graph A) (weights (processed k w)) e : ℝ) :=
    congrArg (fun x : ℝ≥0 => (x : ℝ)) (originalWeight_eq A (processed k w) e)
  simpa only [same] using price

private theorem preparedWeights {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (A : Adjacency n) (w : Weights n) :
    let a := originalWeight A (processed k w)
    (∀ e, a e ≤ 2*originalWeight A w e) ∧
      (∑ e,a e) ≤ 2*originalTotal A w ∧ ∀ e, 0 < a e → ((n*k : Nat) : ℚ≥0)⁻¹ ≤ a e := by
  let a := originalWeight A (processed k w)
  have le (e : Edge n) : a e ≤ 2*originalWeight A w e := by
    dsimp only [a]
    rw [processed_originalWeight]
    exact adjusted_le (n := n) precision _
  refine ⟨le,?_,?_⟩
  · unfold originalTotal
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => le e
  · intro e positive
    rw [processed_originalWeight] at positive ⊢
    exact adjusted_floor vertices precision _ positive

private theorem edge_card_le_scaled {n k : Nat} (positive : 0 < k) :
    Fintype.card (Edge n) ≤ (n*k)*(n*k) := by
  have nle : n ≤ n*k := by
    calc
      n = n*1 := (Nat.mul_one n).symm
      _ ≤ n*k := Nat.mul_le_mul_left n positive
  simpa using Nat.mul_le_mul nle nle

theorem family_spec {n k : Nat} (vertices : 0 < n) (precision : 0 < k) (A : Adjacency n) (w : Weights n)
    (factor : Nat) (cert : HasEdgeRoundingFactor (graph A) (weights (processed k w)) (factor : ℝ)) :
    let cuts := (family k A w factor).cuts
    (∀ X ∈ cuts, Good A w X) ∧ ∀ e, (cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (cuts.length : ℝ) ≤
      8 * (originalWeight A w e : ℝ) * (factor : ℝ) := by
  let a := originalWeight A (processed k w)
  let oracle := RationalExactEdgeOracle.run A (processed k w)
  have hOracle := preparedRationalOracle vertices precision A w factor cert
  by_cases zero : factor = 0
  · obtain ⟨valid, price⟩ := hOracle (fun _ => 1)
    have count : ((oracle (fun _ => 1)).card : ℚ≥0) ≤ 0 := by simpa [zero, nsmul_eq_mul] using price
    have empty : oracle (fun _ => 1) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast count))
    change Good A w (oracle (fun _ => 1)) at valid
    rw [empty] at valid
    simp [family, zero, valid]
  · have one : (1 : ℚ≥0) ≤ (factor : ℚ≥0) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    have card := edge_card_le_scaled (n := n) precision
    obtain ⟨le,total,floor⟩ := preparedWeights vertices precision A w
    have realOracle (c : Edge n → ℝ) (nonnegative : ∀ e, 0 ≤ c e) : ∃ X : Finset (Edge n),
        Good A w X ∧ (∑ e ∈ X,c e) ≤ ((factor : ℚ≥0) : ℝ)*mwPotential (fun e => (a e : ℝ)) c := by
      simpa only [NNRat.cast_natCast] using preparedRealOracle vertices precision A w factor cert c nonnegative
    obtain ⟨valid, marginal⟩ := RationalWeakFamily.runEdge_of_card_le (Nat.mul_pos vertices precision)
      card (originalTotal A w) (factor : ℚ≥0) a (Good A w) oracle one total floor hOracle realOracle
    rw [family, ite_eq_right zero]
    refine ⟨fun X mem => (valid X mem).1, fun e => ?_⟩
    rw [runEdge_length]
    refine (marginal e).trans ?_
    have hle : (a e : ℝ) ≤ 2 * (originalWeight A w e : ℝ) := by exact_mod_cast le e
    rw [NNRat.cast_natCast]
    calc
      _ ≤ 4 * (2 * (originalWeight A w e : ℝ)) * (factor : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (Nat.cast_nonneg _)
      _ = _ := by ring

def guardedFamilyUsing {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (k : Nat) (A : Adjacency n) (w : Weights n) : Option (History (Edge n)) :=
  let W := originalTotal A w
  if 0 < k then
    if W < 1 then some (family k A w 0)
    else
      let profile := table ()
      let before := UniversalEdgeBudgetProfile.lookup profile W
      let after := UniversalEdgeBudgetProfile.lookup profile (scale k * W)
      if after ≤ 2 * before then some (family k A w after) else none
  else none

def guardedFamily {n : Nat} (table : Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (k : Nat) (A : Adjacency n) (w : Weights n) : Option (History (Edge n)) :=
  guardedFamilyUsing (fun _ => table) k A w

theorem guardedFamilyUsing_value {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (k : Nat) (A : Adjacency n) (w : Weights n) :
    guardedFamilyUsing table k A w = guardedFamily (table ()) k A w := rfl

private def guardedFamilyAtUsing {n : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n - 1))
    (reweighted : Unit → ℚ≥0) (k : Nat) (A : Adjacency n) (w : Weights n) : Option (History (Edge n)) :=
  let W := originalTotal A w
  if 0 < k then
    if W < 1 then some (family k A w 0)
    else
      let profile := table ()
      let before := UniversalEdgeBudgetProfile.lookup profile W
      let after := UniversalEdgeBudgetProfile.lookup profile (reweighted ())
      if after ≤ 2 * before then some (family k A w after) else none
  else none

private theorem guardedFamilyAt_spec {n k : Nat} (vertices : 0 < n) (A : Adjacency n) (w : Weights n)
    (V : ℚ≥0) (covers : totalEdgeWeight (graph A) (weights (processed k w)) ≤ (V : ℝ≥0)) :
    let W := totalEdgeWeight (graph A) (weights w)
    let result := guardedFamilyAtUsing (fun _ => UniversalEdgeBudgetProfile.build n) (fun _ => V) k A w
    (result.isSome = true ↔ 0 < k ∧ (W < 1 ∨ efg n (V : ℝ≥0) ≤ 2 * efg n W)) ∧
    ∀ H ∈ result, 0 < H.cuts.length ∧ H.cuts.length ≤ edgeRounds (n * k) (originalTotal A w) ∧
      (∀ X ∈ H.cuts, Good A w X) ∧ ∀ e,
        (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) ≤
          16 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by
  dsimp only [guardedFamilyAtUsing]
  simp only [UniversalEdgeBudgetProfile.lookup_build, originalTotal_value]
  set W := totalEdgeWeight (graph A) (weights w)
  set after := efg n (V : ℝ≥0)
  have small : originalTotal A w < 1 ↔ W < 1 := by
    have casted := (NNRat.cast_lt (K := ℝ≥0) (p := originalTotal A w) (q := 1)).symm
    simpa only [NNRat.cast_one, originalTotal_value] using casted
  by_cases precision : 0 < k
  · rw [ite_eq_left precision]
    by_cases below : originalTotal A w < 1
    · rw [ite_eq_left below]
      refine ⟨by simp [precision, small.mp below], ?_⟩
      intro H member
      have same : family k A w 0 = H := by simpa using member
      subst H
      have len := family_length k A w 0
      have good : Good A w ∅ := by
        refine ⟨Finset.empty_subset _, fun s t demand => ?_⟩
        exact TinyEdgePreprocessing.empty_cut_of_total_lt_one (graph A) (weights w) (small.mp below)
          s t ((demands_iff A w (s, t)).mp demand)
      refine ⟨len.1, len.2, by simp [family, good], fun e => ?_⟩
      simp [family]
      positivity
    · rw [ite_eq_right below]
      have enough : ¬ W < 1 := fun h => below (small.mpr h)
      by_cases passes : after ≤ 2 * efg n W
      · rw [ite_eq_left passes]
        refine ⟨by simp [precision, passes], ?_⟩
        intro H member
        have same : family k A w after = H := by simpa using member
        subst H
        have cert : HasEdgeRoundingFactor (graph A) (weights (processed k w)) (after : ℝ) := by
          exact ExactFlowCutGap.efg_round_atMost vertices (graph A) (weights (processed k w)) covers
        obtain ⟨valid, marginal⟩ := family_spec vertices precision A w after cert
        have len := family_length k A w after
        refine ⟨len.1, len.2, valid, fun e => (marginal e).trans ?_⟩
        have bound : (after : ℝ) ≤ 2 * (efg n W : ℝ) := by exact_mod_cast passes
        calc
          _ ≤ (8 * (originalWeight A w e : ℝ)) * (2 * (efg n W : ℝ)) :=
            mul_le_mul_of_nonneg_left bound (by positivity)
          _ = _ := by ring
      · simp [passes, precision, enough]
  · simp [precision]


theorem guardedFamily_spec {n k : Nat} (vertices : 0 < n) (A : Adjacency n) (w : Weights n) :
    let W := totalEdgeWeight (graph A) (weights w)
    let result := guardedFamily (UniversalEdgeBudgetProfile.build n) k A w
    (result.isSome = true ↔ 0 < k ∧ (W < 1 ∨ efg n (budgetScale k * W) ≤ 2 * efg n W)) ∧
    ∀ H ∈ result, 0 < H.cuts.length ∧ H.cuts.length ≤ edgeRounds (n * k) (originalTotal A w) ∧
      (∀ X ∈ H.cuts, Good A w X) ∧ ∀ e,
        (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) ≤
          16 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by
  let V := scale k * originalTotal A w
  have covers : totalEdgeWeight (graph A) (weights (processed k w)) ≤ (V : ℝ≥0) := by
    rw [processed_value]
    simpa only [V,NNRat.cast_mul,cast_scale,originalTotal_value] using
      ExactFlowCutGap.budgetReweight_total k (graph A) (weights w)
  have same : guardedFamilyAtUsing (fun _ => UniversalEdgeBudgetProfile.build n) (fun _ => V) k A w =
      guardedFamily (UniversalEdgeBudgetProfile.build n) k A w := rfl
  simpa only [same,V,NNRat.cast_mul,cast_scale,originalTotal_value] using guardedFamilyAt_spec vertices A w V covers

/-- Compute the actual scaled total without repacking the processed graph. -/
def adjustedTotal {n : Nat} (k : Nat) (A : Adjacency n) (w : Weights n) : ℚ≥0 :=
  scale k * ∑ e, if originalWeight A w e ≤ cutoff n k then 0 else originalWeight A w e

theorem adjustedTotal_value {n : Nat} (k : Nat) (A : Adjacency n) (w : Weights n) :
    (adjustedTotal k A w : ℝ≥0) = totalEdgeWeight (graph A) (weights (processed k w)) := by
  rw [← originalTotal_value]
  congr 1
  unfold adjustedTotal originalTotal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [processed_originalWeight]
  unfold adjusted
  split <;> simp

def guardedActualUsing {n : Nat} (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (k : Nat) (A : Adjacency n) (w : Weights n) : Option (History (Edge n)) :=
  if 0 < k then
    if originalTotal A w < 1 then some (family k A w 0)
    else
      let V := adjustedTotal k A w
      if V < 1 then some (family k A w 0)
      else guardedFamilyAtUsing table (fun _ => V) k A w
  else none

def guardedActual {n : Nat} (table : Vector (Option RationalStrictBudget.Threshold) (n-1))
    (k : Nat) (A : Adjacency n) (w : Weights n) : Option (History (Edge n)) :=
  guardedActualUsing (fun _ => table) k A w

theorem guardedActualUsing_value {n : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1)) (k : Nat) (A : Adjacency n) (w : Weights n) :
    guardedActualUsing table k A w = guardedActual (table ()) k A w := rfl

/-- When the processed total is already below one, the actual guard returns
an empty cut directly and does not need a budget profile. -/
theorem guardedActual_below_processed {n k : Nat}
    (table : Unit → Vector (Option RationalStrictBudget.Threshold) (n-1))
    (A : Adjacency n) (w : Weights n) (positive : 0 < k) (below : adjustedTotal k A w < 1) :
    guardedActualUsing table k A w = some (family k A w 0) := by
  by_cases original : originalTotal A w < 1 <;> simp [guardedActualUsing,positive,original,below]

/-- The deterministic cut is valid independently of any supplied profile. -/
theorem good_empty_of_actual_total {n k : Nat} (vertices : 0 < n) (precision : 0 < k)
    (A : Adjacency n) (w : Weights n) (below : adjustedTotal k A w < 1) : Good A w ∅ := by
  have total : totalEdgeWeight (graph A) (weights (processed k w)) < 1 := by
    rw [← adjustedTotal_value]
    exact_mod_cast below
  have good : Good A (processed k w) ∅ := by
    refine ⟨Finset.empty_subset _, fun s t demand => ?_⟩
    exact TinyEdgePreprocessing.empty_cut_of_total_lt_one (graph A) (weights (processed k w)) total
      s t ((demands_iff A (processed k w) (s,t)).mp demand)
  exact good_original vertices precision A w good

private theorem guardedActual_exact_profile {n k : Nat} (A : Adjacency n) (w : Weights n) :
    guardedActual (UniversalEdgeBudgetProfile.build n) k A w =
      guardedFamilyAtUsing (fun _ => UniversalEdgeBudgetProfile.build n) (fun _ => adjustedTotal k A w) k A w := by
  unfold guardedActual guardedActualUsing
  by_cases positive : 0 < k
  · rw [ite_eq_left positive]
    by_cases small : originalTotal A w < 1
    · simp [guardedFamilyAtUsing,positive,small]
    · rw [ite_eq_right small]
      by_cases below : adjustedTotal k A w < 1
      · have bound : (adjustedTotal k A w : ℝ≥0) < 1 := by exact_mod_cast below
        have zero := ExactFlowCutGap.efg_zero_of_small_budget (n := n) bound
        simp [positive,small,below,guardedFamilyAtUsing,UniversalEdgeBudgetProfile.lookup_build,zero]
      · simp only [ite_eq_right below]
  · simp [guardedFamilyAtUsing,positive]

theorem guardedActual_spec {n k : Nat} (vertices : 0 < n) (A : Adjacency n) (w : Weights n) :
    let W := totalEdgeWeight (graph A) (weights w)
    let V := totalEdgeWeight (graph A) (weights (processed k w))
    let result := guardedActual (UniversalEdgeBudgetProfile.build n) k A w
    (result.isSome = true ↔ 0 < k ∧ (W < 1 ∨ efg n V ≤ 2 * efg n W)) ∧
    ∀ H ∈ result, 0 < H.cuts.length ∧ H.cuts.length ≤ edgeRounds (n*k) (originalTotal A w) ∧
      (∀ X ∈ H.cuts, Good A w X) ∧ ∀ e,
        (H.cuts.countP (fun X => decide (e ∈ X)) : ℝ) / (H.cuts.length : ℝ) ≤
          16 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by
  have bound : totalEdgeWeight (graph A) (weights (processed k w)) ≤ (adjustedTotal k A w : ℝ≥0) :=
    (adjustedTotal_value k A w).ge
  simpa only [← guardedActual_exact_profile,adjustedTotal_value] using
    guardedFamilyAt_spec vertices A w (adjustedTotal k A w) bound

/-- The actual-budget guard admits every input whose previous comparison
used the worst-case increased total, while certifying the same bound. -/
theorem guardedActual_covers_stable {n k : Nat} (vertices : 0 < n) (A : Adjacency n) (w : Weights n)
    (accepted : (guardedFamily (UniversalEdgeBudgetProfile.build n) k A w).isSome = true) :
    (guardedActual (UniversalEdgeBudgetProfile.build n) k A w).isSome = true := by
  obtain ⟨positive,small | bound⟩ := (guardedFamily_spec vertices A w).1.mp accepted
  · exact (guardedActual_spec vertices A w).1.mpr ⟨positive,Or.inl small⟩
  · have actual : totalEdgeWeight (graph A) (weights (processed k w)) ≤
        budgetScale k * totalEdgeWeight (graph A) (weights w) := by
      rw [processed_value]
      exact ExactFlowCutGap.budgetReweight_total k (graph A) (weights w)
    exact (guardedActual_spec vertices A w).1.mpr
      ⟨positive,Or.inr ((ExactFlowCutGap.efg_mono_weight vertices actual).trans bound)⟩

/-- Keep the original processed graph and cost oracle and take fewer
rounds with the integer rounding factor in the learning rate. -/
def factorTunedFamilyUsing {n : Nat} (k : Nat) (A : Adjacency n) (w : Weights n) (factor : Nat)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n)) : History (Edge n) :=
  RationalWeakFamily.runEdgeWithFactor (n*k) (originalTotal A w) factor (originalWeight A (processed k w)) oracle

def factorTunedFamily {n : Nat} (k : Nat) (A : Adjacency n) (w : Weights n) (factor : Nat) : History (Edge n) :=
  factorTunedFamilyUsing k A w factor (RationalExactEdgeOracle.run A (processed k w))

/-- A price bound alone controls occurrence counts. The empty cut supplies the
real comparison for this count-only statement. Demand validity is separate. -/
theorem factorTunedFamilyUsing_marginal {n k factor : Nat} (vertices : 0 < n) (precision : 0 < k) (positive : 0 < factor)
    (A : Adjacency n) (w : Weights n)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n))
    (correct : ∀ c : Edge n → ℚ≥0,
      (∑ e ∈ oracle c,c e) ≤ (factor : ℚ≥0)*∑ e,c e*originalWeight A (processed k w) e) :
    let cuts := (factorTunedFamilyUsing k A w factor oracle).cuts
    cuts.length = RationalWeakFamily.factorRounds (n*k) (originalTotal A w) factor ∧
      ∀ e,
        (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/(cuts.length : ℝ) ≤
          8*(originalWeight A w e : ℝ)*factor := by
  let a := originalWeight A (processed k w)
  obtain ⟨le,total,floor⟩ := preparedWeights vertices precision A w
  have length := RationalWeakFamily.runEdgeWithFactor_length (n*k) (originalTotal A w) factor a oracle
  obtain ⟨_,marginal⟩ := RationalWeakFamily.runEdgeWithFactor_spec
    (Nat.mul_pos vertices precision) positive (edge_card_le_scaled (n := n) precision) (originalTotal A w) a
    (fun _ => True) oracle total floor (fun c => ⟨trivial,correct c⟩)
    (fun c hc => by
      refine ⟨∅,trivial,?_⟩
      rw [Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun e _ =>
        mul_nonneg (hc e) (NNRat.cast_nonneg _)))
  refine ⟨length,fun e => ?_⟩
  change _ / ((RationalWeakFamily.runEdgeWithFactor (n*k) (originalTotal A w) factor a oracle).cuts.length : ℝ) ≤ _
  rw [length]
  refine (marginal e).trans ?_
  have bound : (a e : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by exact_mod_cast le e
  calc
    _ ≤ 4*(2*(originalWeight A w e : ℝ))*factor := by gcongr
    _ = _ := by ring

theorem factorTunedFamilyUsing_spec {n k factor : Nat} (vertices : 0 < n) (precision : 0 < k) (positive : 0 < factor)
    (A : Adjacency n) (w : Weights n)
    (cert : HasEdgeRoundingFactor (graph A) (weights (processed k w)) (factor : ℝ))
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n))
    (correct : ∀ c, Good A (processed k w) (oracle c) ∧
      (∑ e ∈ oracle c,c e) ≤ (factor : ℚ≥0)*∑ e,c e*originalWeight A (processed k w) e) :
    let cuts := (factorTunedFamilyUsing k A w factor oracle).cuts
    cuts.length = RationalWeakFamily.factorRounds (n*k) (originalTotal A w) factor ∧
      (∀ X ∈ cuts, Good A w X) ∧ ∀ e,
        (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/(cuts.length : ℝ) ≤
          8*(originalWeight A w e : ℝ)*factor := by
  let a := originalWeight A (processed k w)
  obtain ⟨le,total,floor⟩ := preparedWeights vertices precision A w
  have length := RationalWeakFamily.runEdgeWithFactor_length (n*k) (originalTotal A w) factor a oracle
  obtain ⟨valid,marginal⟩ := RationalWeakFamily.runEdgeWithFactor_spec
    (Nat.mul_pos vertices precision) positive (edge_card_le_scaled (n := n) precision) (originalTotal A w) a
    (Good A w) oracle total floor (fun c =>
      ⟨good_original vertices precision A w (correct c).1,(correct c).2⟩)
    (preparedRealOracle vertices precision A w factor cert)
  refine ⟨length,fun X selected => (valid X selected).1,fun e => ?_⟩
  change _ / ((RationalWeakFamily.runEdgeWithFactor (n*k) (originalTotal A w) factor a oracle).cuts.length : ℝ) ≤ _
  rw [length]
  refine (marginal e).trans ?_
  have bound : (a e : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by exact_mod_cast le e
  calc
    _ ≤ 4*(2*(originalWeight A w e : ℝ))*factor := by gcongr
    _ = _ := by ring

theorem factorTunedFamily_spec {n k factor : Nat} (vertices : 0 < n) (precision : 0 < k) (positive : 0 < factor)
    (A : Adjacency n) (w : Weights n)
    (cert : HasEdgeRoundingFactor (graph A) (weights (processed k w)) (factor : ℝ)) :
    let cuts := (factorTunedFamily k A w factor).cuts
    cuts.length = RationalWeakFamily.factorRounds (n*k) (originalTotal A w) factor ∧
      (∀ X ∈ cuts, Good A w X) ∧ ∀ e,
        (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/(cuts.length : ℝ) ≤
          8*(originalWeight A w e : ℝ)*factor := by
  have typed : HasEdgeRoundingFactor (graph A) (weights (processed k w)) ((factor : ℚ≥0) : ℝ) := by
    simpa only [NNRat.cast_natCast] using cert
  exact factorTunedFamilyUsing_spec vertices precision positive A w cert _
    (fun c => RationalExactEdgeOracle.run_spec A (processed k w) c (factor : ℚ≥0) typed)

/-- Precision can grow in proportion to the original factor. If the
actual scaled budget passes the factor comparison, the factor cancels in
the number of rounds and remains only in the ceiling's logarithmic term. -/
theorem factorTunedFamily_original {n multiplier : Nat} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ totalEdgeWeight (graph A) (weights w))
    (stable : let W := totalEdgeWeight (graph A) (weights w)
      let k := efg n W * multiplier
      efg n (totalEdgeWeight (graph A) (weights (processed k w))) ≤ 2*efg n W) :
    let W := totalEdgeWeight (graph A) (weights w)
    let original := efg n W
    let k := original * multiplier
    let after := efg n (totalEdgeWeight (graph A) (weights (processed k w)))
    let cuts := (factorTunedFamily k A w (max original after)).cuts
    0 < cuts.length ∧
      cuts.length ≤ 2*(n*multiplier)*(⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ cuts, Good A w X) ∧ ∀ e,
        (cuts.countP (fun X => decide (e ∈ X)) : ℝ)/(cuts.length : ℝ) ≤
          16*(originalWeight A w e : ℝ)*(efg n W : ℝ) := by
  let W := totalEdgeWeight (graph A) (weights w)
  let original := efg n W
  let k := original*multiplier
  let V := totalEdgeWeight (graph A) (weights (processed k w))
  let after := efg n V
  let factor := max original after
  have active : 0 < original := ExactFlowCutGap.efg_pos_of_big_budget vertices unit
  have chosen : 0 < factor := active.trans_le (le_max_left _ _)
  have precision : 0 < k := Nat.mul_pos active positive
  have cert : HasEdgeRoundingFactor (graph A) (weights (processed k w)) (factor : ℝ) := by
    apply WeakDecomposition.edge_factor_mono (ExactFlowCutGap.efg_bound n V (graph A) (weights (processed k w)) rfl)
    exact_mod_cast (le_max_right original after)
  obtain ⟨length,valid,marginal⟩ := factorTunedFamily_spec (by omega) precision chosen A w cert
  have factorBound : factor ≤ 2*original := max_le (by omega) stable
  have fits : n*k ≤ (n*multiplier)*factor := by
    dsimp only [k]
    rw [mul_comm original multiplier,Nat.mul_assoc]
    gcongr
    exact le_max_left _ _
  have cap : n*k ≤ n*(n*multiplier) := by
    have small : original ≤ n := (ExactFlowCutGap.efg_le_path_length n W).trans (Nat.sub_le _ _)
    exact Nat.mul_le_mul_left n (Nat.mul_le_mul_right multiplier small)
  have logs : (⌈RationalWeakFamily.edgeMagnitude (n*k) (originalTotal A w)⌉₊).size ≤
      (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size := by
    apply Nat.size_le_size
    apply Nat.ceil_le_ceil
    unfold RationalWeakFamily.edgeMagnitude
    gcongr
  dsimp only
  refine ⟨?_,?_,valid,fun e => (marginal e).trans ?_⟩
  · rw [length]
    unfold RationalWeakFamily.factorRounds
    omega
  · rw [length]
    exact (RationalWeakFamily.factorRounds_le_of_floorScale chosen fits _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ logs) 1)
  · have paid : (factor : ℝ) ≤ 2*(original : ℝ) := by exact_mod_cast factorBound
    calc
      _ ≤ 8*(originalWeight A w e : ℝ)*(2*(original : ℝ)) := mul_le_mul_of_nonneg_left paid (by positivity)
      _ = _ := by ring

end DirectedFlowCutGap.RationalTunableEdgeFamily
