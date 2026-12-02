import DirectedFlowCutGap.ChargedThresholdPreservation
import DirectedFlowCutGap.RationalUnitBudgetEdgeFamily

/-! Normalize a supported share of the original edge lengths to weight one.
A certified common set of edges gives a short family from the unit-budget
quota construction, even when the original total weight is far above one. -/
namespace DirectedFlowCutGap.RationalMandatoryQuotaFamily

open scoped BigOperators NNRat NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands demands_iff)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq originalTotal)

def mass {n : ℕ} (A : Adjacency n) (w : Weights n) (support : Finset (Edge n)) : ℚ≥0 :=
  ∑ e ∈ support, originalWeight A w e

def normalize {n : ℕ} (A : Adjacency n) (w : Weights n) (support : Finset (Edge n)) : Weights n :=
  let total := mass A w support
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if (s,t) ∈ support then
      (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (originalWeight A w (s,t) / total))).1
    else BinaryRational.zero

theorem normalize_weight {n : ℕ} (A : Adjacency n) (w : Weights n) (support : Finset (Edge n))
    (e : Edge n) : originalWeight A (normalize A w support) e =
      if e ∈ support then originalWeight A w e / mass A w support else 0 := by
  obtain ⟨s,t⟩ := e
  by_cases arc : A[s.val][t.val] = true
  · by_cases inside : (s,t) ∈ support
    · simp [normalize,originalWeight,RationalEdgeDecomposition.weightQ,RationalEdgeThresholds.cost,
        BinaryFractionalWalkOracle.decodeCost,BinaryRawRational.encode_eq,arc,inside]
    · simp [normalize,originalWeight,RationalEdgeDecomposition.weightQ,RationalEdgeThresholds.cost,
        BinaryFractionalWalkOracle.decodeCost,arc,inside]
  · by_cases inside : (s,t) ∈ support <;> simp [originalWeight,arc,inside]

private theorem supported_weight_one {n : ℕ} (A : Adjacency n) (w : Weights n)
    (support : Finset (Edge n)) (positive : 0 < mass A w support) :
    ∑ e ∈ support, originalWeight A (normalize A w support) e = 1 := by
  calc
    _ = ∑ e ∈ support, originalWeight A w e / mass A w support := by
      exact Finset.sum_congr rfl fun e i => by rw [normalize_weight,ite_eq_left i]
    _ = 1 := by
      rw [← Finset.sum_div]
      exact div_self positive.ne'

theorem normalize_total {n : ℕ} (A : Adjacency n) (w : Weights n)
    (support : Finset (Edge n)) (positive : 0 < mass A w support) :
    originalTotal A (normalize A w support) = 1 := by
  unfold originalTotal
  rw [← Finset.sum_subset (Finset.subset_univ support) (f:=originalWeight A (normalize A w support))
    (fun e _ out => by rw [normalize_weight,ite_eq_right out])]
  exact supported_weight_one A w support positive

theorem normalize_cap_of {n : ℕ} (A : Adjacency n) (w : Weights n)
    (support : Finset (Edge n)) {factor : ℚ≥0}
    (positive : 0 < mass A w support) (fits : 1 ≤ factor * mass A w support) (e : Edge n) :
    originalWeight A (normalize A w support) e ≤ factor * originalWeight A w e := by
  rw [normalize_weight]
  split
  · apply (div_le_iff₀ positive).mpr
    calc
      _ = 1 * originalWeight A w e := (one_mul _).symm
      _ ≤ (factor * mass A w support) * originalWeight A w e :=
        mul_le_mul_of_nonneg_right fits zero_le
      _ = _ := by ring
  · positivity

theorem normalize_cap {n : ℕ} (A : Adjacency n) (w : Weights n) (support : Finset (Edge n))
    (half : (1/2 : ℚ≥0) ≤ mass A w support) (e : Edge n) :
    originalWeight A (normalize A w support) e ≤ 2 * originalWeight A w e := by
  apply normalize_cap_of A w support ((by norm_num : (0 : ℚ≥0) < 1/2).trans_le half) _ e
  calc
    _ = 2 * (1/2 : ℚ≥0) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left half zero_le

def eligible {n : ℕ} (A : Adjacency n) (w : Weights n) (support : Finset (Edge n)) : Bool :=
  decide ((1/2 : ℚ≥0) ≤ mass A w support) && (ChargedThresholdPreservation.check A w (normalize A w support)).1

theorem eligible_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (support : Finset (Edge n)) :
    eligible A w support = true ↔ (1/2 : ℚ≥0) ≤ mass A w support ∧ demands A w ⊆ demands A (normalize A w support) := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,ChargedThresholdPreservation.check_value,
    RationalPrunedEdgeFamily.preserves]

theorem eligible_of_common_paths {n : ℕ} (A : Adjacency n) (w : Weights n) (support : Finset (Edge n))
    (half : (1/2 : ℚ≥0) ≤ mass A w support)
    (common : ∀ {s t : Fin n}, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      ∀ path : SimplePath (graph A) s t, support ⊆ path.edges) : eligible A w support = true := by
  apply (eligible_iff A w support).mpr ⟨half,?_⟩
  let q := normalize A w support
  have positive : 0 < mass A w support := (by norm_num : (0 : ℚ≥0) < 1/2).trans_le half
  rintro ⟨s,t⟩ demand
  have original := (demands_iff A w (s,t)).mp demand
  apply (demands_iff A q (s,t)).mpr
  apply (coe_le_edgeDistance_iff (graph A) (weights q) s t 1).mpr
  intro path
  calc
    (1 : ℝ≥0) = ∑ e ∈ support, (originalWeight A q e : ℝ≥0) := by
      rw [← NNRat.cast_sum,supported_weight_one A w support positive,NNRat.cast_one]
    _ ≤ ∑ e ∈ path.edges, (originalWeight A q e : ℝ≥0) := Finset.sum_le_sum_of_subset (common original path)
    _ = path.edgeWeight (weights q) := by
      unfold SimplePath.edgeWeight
      exact Finset.sum_congr rfl fun e found => (originalWeight_eq A q e).trans
        (actualEdgeWeight_of_adj _ _ (path.edge_adj found))

private def indicator {n : ℕ} (e : Edge n) : Weights n :=
  Vector.ofFn fun u => Vector.ofFn fun v => if (u,v) = e then BinaryRational.one else BinaryRational.zero

private theorem indicator_weight {n : ℕ} (e f : Edge n) : weights (indicator e) f = if f=e then 1 else 0 := by
  obtain ⟨u,v⟩ := f
  by_cases same : (u,v) = e <;> simp [indicator,weights,RationalEdgeThresholds.cost,
    BinaryFractionalWalkOracle.decodeCost,same]

/-- Check each positive arc as a singleton cut for the original demands. -/
def common {n : ℕ} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  Finset.univ.filter fun e => 0 < originalWeight A w e ∧ (ChargedThresholdPreservation.check A w (indicator e)).1 = true

theorem common_on_path {n : ℕ} (A : Adjacency n) (w : Weights n) {s t : Fin n}
    (demand : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) (path : SimplePath (graph A) s t) :
    common A w ⊆ path.edges := by
  intro e listed
  have checked := (Finset.mem_filter.mp listed).2.2
  have kept : demands A w ⊆ demands A (indicator e) := by
    simpa only [ChargedThresholdPreservation.check_value,RationalPrunedEdgeFamily.preserves,decide_eq_true_eq] using checked
  have far := (demands_iff A (indicator e) (s,t)).mp (kept ((demands_iff A w (s,t)).mpr demand))
  have long := (coe_le_edgeDistance_iff (graph A) (weights (indicator e)) s t 1).mp far path
  by_contra absent
  have zero : path.edgeWeight (weights (indicator e)) = 0 := by
    apply Finset.sum_eq_zero
    intro f found
    have different : f ≠ e := by
      intro equal
      subst f
      exact absent found
    rw [indicator_weight,ite_eq_right different]
  rw [zero] at long
  exact (by norm_num : ¬ (1 : ℝ≥0) ≤ 0) long

theorem common_eligible {n : ℕ} (A : Adjacency n) (w : Weights n)
    (enough : (1/2 : ℚ≥0) ≤ mass A w (common A w)) : eligible A w (common A w) = true :=
  eligible_of_common_paths A w (common A w) enough (common_on_path A w)

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) (support : Finset (Edge n)) : List (Finset (Edge n)) :=
  RationalUnitBudgetEdgeFamily.cuts A (normalize A w support)

theorem cuts_spec {n : ℕ} (hn : 0 < n) (A : Adjacency n) (w : Weights n) (support : Finset (Edge n))
    (accepted : eligible A w support = true) :
    let L := cuts A w support
    0 < L.length ∧ L.length ≤ 2*n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 4*(originalWeight A w e : ℝ) := by
  obtain ⟨half,kept⟩ := (eligible_iff A w support).mp accepted
  have positive : 0 < mass A w support := (by norm_num : (0 : ℚ≥0) < 1/2).trans_le half
  obtain ⟨nonempty,horizon,valid,loss⟩ := RationalUnitBudgetEdgeFamily.cuts_spec hn A (normalize A w support)
    (normalize_total A w support positive)
  refine ⟨nonempty,horizon,?_,fun e => (loss e).trans ?_⟩
  · intro X listed
    obtain ⟨arcs,cut⟩ := valid X listed
    exact ⟨arcs,fun s t required => cut s t (kept required)⟩
  · have cap : (originalWeight A (normalize A w support) e : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by
      exact_mod_cast normalize_cap A w support half e
    calc
      _ ≤ 2*(2*(originalWeight A w e : ℝ)) := mul_le_mul_of_nonneg_left cap (by norm_num)
      _ = _ := by ring

theorem cuts_original_factor {n : ℕ} (hn : 2 ≤ n) (A : Adjacency n) (w : Weights n)
    (support : Finset (Edge n)) (accepted : eligible A w support = true) (unit : 1 ≤ originalTotal A w) :
    let L := cuts A w support
    0 < L.length ∧ L.length ≤ 2*n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        4*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have large : 1 ≤ totalEdgeWeight (graph A) (weights w) := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast A w]
    exact_mod_cast unit
  have factor := ExactFlowCutGap.efg_pos_of_big_budget hn large
  obtain ⟨present,horizon,valid,loss⟩ := cuts_spec (by omega) A w support accepted
  exact ⟨present,horizon,valid,fun e => (loss e).trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast factor))⟩

/-- Use checked common arcs at positive original factor. -/
def select {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  if 2 ≤ n ∧ 1 ≤ originalTotal A w then
    let support := common A w
    if (1/2 : ℚ≥0) ≤ mass A w support then some (cuts A w support) else none
  else none

theorem select_spec {n : ℕ} (A : Adjacency n) (w : Weights n)
    {L : List (Finset (Edge n))} (found : select A w = some L) :
    0 < L.length ∧ L.length ≤ 2*n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        4*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  by_cases admissible : 2 ≤ n ∧ 1 ≤ originalTotal A w
  · simp only [select,ite_eq_left admissible] at found
    split at found
    · rename_i enough
      cases found
      exact cuts_original_factor admissible.1 A w (common A w) (common_eligible A w enough) admissible.2
    · cases found
  · simp [select,admissible] at found

end DirectedFlowCutGap.RationalMandatoryQuotaFamily
