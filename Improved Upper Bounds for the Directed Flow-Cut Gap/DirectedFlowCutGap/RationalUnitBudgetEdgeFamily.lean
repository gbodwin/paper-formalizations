import DirectedFlowCutGap.RationalPositiveArcEdgeFamily
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeFamily

/-! At original total weight one, all positive arcs lie on every reachable
threshold path. Integer quotas give a short uniform family without
searching for a priced cut. -/
namespace DirectedFlowCutGap.RationalUnitBudgetEdgeFamily

open scoped BigOperators NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open RationalPositiveArcEdgeFamily (positiveArcs positiveArcs_mem)
open RationalInstanceEdgeFactor (emptyCutAccepted emptyCutAccepted_iff)

private theorem positive_on_path {n : ℕ} (A : Adjacency n) (w : Weights n)
    (unit : originalTotal A w = 1) {s t : Fin n} (path : SimplePath (graph A) s t)
    (far : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) :
    positiveArcs A w ⊆ path.edges := by
  have total : totalEdgeWeight (graph A) (weights w) = 1 := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast A w,unit,NNRat.cast_one]
  have distance := (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp far path
  intro e present
  obtain ⟨arc,positive⟩ := (positiveArcs_mem A w e).mp present
  by_contra absent
  have all : insert e path.edges ⊆ graphEdges (graph A) :=
    Finset.insert_subset_iff.mpr ⟨arc,path.edges_subset_graphEdges⟩
  have weight : weights w e+path.edgeWeight (weights w) ≤ totalEdgeWeight (graph A) (weights w) := by
    simpa only [SimplePath.edgeWeight,totalEdgeWeight,Finset.sum_insert absent] using
      Finset.sum_le_sum_of_subset (f:=weights w) all
  rw [total] at weight
  exact (not_lt_of_ge weight) (distance.trans_lt (lt_add_of_pos_left _ positive))

private theorem effective_demand {n : ℕ} (A : Adjacency n) (w : Weights n)
    (needed : emptyCutAccepted A w = false) :
    ∃ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) ∧ Nonempty (SimplePath (graph A) s t) := by
  by_contra missing
  have cut : IsIntegralEdgeCut (graph A) ∅ (edgeThresholdDemands (graph A) (weights w)) := by
    intro s t far path
    exact (missing ⟨s,t,far,⟨path⟩⟩).elim
  have yes := (emptyCutAccepted_iff A w).mpr cut
  rw [needed] at yes
  cases yes

def quota {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) : ℕ :=
  ⌊(2*(n : ℚ≥0))*originalWeight A w e⌋₊

def quotaCuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  (RetainedTapeInput.allPairs n).flatMap fun e => List.replicate (quota A w e) {e}

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  if emptyCutAccepted A w then [∅] else quotaCuts A w

private theorem pairs_toFinset (n : ℕ) :
    (RetainedTapeInput.allPairs n).toFinset = (Finset.univ : Finset (Edge n)) := by
  ext e
  simp

theorem quotaCuts_length {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (quotaCuts A w).length = ∑ e, quota A w e := by
  rw [quotaCuts,List.length_flatMap]
  simp only [List.length_replicate]
  rw [← List.sum_toFinset _ (RetainedTapeInput.allPairs_nodup n),pairs_toFinset]

theorem quotaCuts_count {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (quotaCuts A w).countP (fun X => decide (e ∈ X)) = quota A w e := by
  rw [quotaCuts,List.countP_flatMap]
  simp only [Function.comp_def,List.countP_replicate,Finset.mem_singleton,decide_eq_true_eq]
  rw [← List.sum_toFinset _ (RetainedTapeInput.allPairs_nodup n),pairs_toFinset]
  simp

private theorem quotaCost {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (quota A w e : ℚ≥0) ≤ (2*(n : ℚ≥0))*originalWeight A w e :=
  Nat.floor_le zero_le

private theorem scaled_mass {n : ℕ} (A : Adjacency n) (w : Weights n) (unit : originalTotal A w = 1) :
    (∑ e, (2*(n : ℚ≥0))*originalWeight A w e) = 2*(n : ℚ≥0) := by
  rw [← Finset.mul_sum]
  change (2*(n : ℚ≥0))*originalTotal A w = _
  rw [unit,mul_one]

private theorem quota_length_bounds {n : ℕ} (A : Adjacency n) (w : Weights n)
    (unit : originalTotal A w = 1) (few : (positiveArcs A w).card ≤ n) :
    n ≤ (quotaCuts A w).length ∧ (quotaCuts A w).length ≤ 2*n := by
  let P := positiveArcs A w
  let Q := ∑ e, quota A w e
  change P.card ≤ n at few
  rw [quotaCuts_length]
  change n ≤ Q ∧ Q ≤ 2*n
  have upper : (Q : ℚ≥0) ≤ 2*(n : ℚ≥0) := by
    rw [← scaled_mass A w unit]
    simp only [Q,Nat.cast_sum]
    exact Finset.sum_le_sum fun e _ => quotaCost A w e
  have nilOrOne (e : Edge n) :
      (2*(n : ℚ≥0))*originalWeight A w e ≤ (quota A w e : ℚ≥0)+(if e ∈ P then 1 else 0) := by
    by_cases present : e ∈ P
    · simpa only [ite_eq_left present,quota] using
        le_of_lt (Nat.lt_floor_add_one ((2*(n : ℚ≥0))*originalWeight A w e))
    · have zero : originalWeight A w e = 0 := by
        apply le_antisymm _ zero_le
        exact le_of_not_gt fun positive => present (Finset.mem_filter.mpr ⟨Finset.mem_univ _,positive⟩)
      simp [zero]
  have count : (∑ e, if e ∈ P then (1 : ℚ≥0) else 0) = (P.card : ℚ≥0) := by
    rw [← Finset.sum_filter]
    have exact : (Finset.univ.filter fun e => e ∈ P) = P := by ext e; simp
    rw [exact]
    simp
  have lower : (2*(n : ℚ≥0)) ≤ (Q : ℚ≥0)+(P.card : ℚ≥0) := by
    calc
      _ = (∑ e, (2*(n : ℚ≥0))*originalWeight A w e) := (scaled_mass A w unit).symm
      _ ≤ ∑ e, ((quota A w e : ℚ≥0)+(if e ∈ P then 1 else 0)) :=
        Finset.sum_le_sum fun e _ => nilOrOne e
      _ = _ := by simp only [Finset.sum_add_distrib,count,Q,Nat.cast_sum]
  have upperNat : Q ≤ 2*n := by exact_mod_cast upper
  have lowerNat : 2*n ≤ Q+P.card := by exact_mod_cast lower
  exact ⟨by omega,upperNat⟩

/-- The ordered quotas use only positively weighted singleton arcs.
The length and marginal bounds depend on total weight and support size. -/
theorem quotaCuts_spec {n : ℕ} (hn : 0 < n) (A : Adjacency n) (w : Weights n)
    (unit : originalTotal A w = 1) (few : (positiveArcs A w).card ≤ n) :
    let L := quotaCuts A w
    0 < L.length ∧ L.length ≤ 2 * n ∧
      (∀ X ∈ L, ∃ e ∈ positiveArcs A w, X = {e}) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        2 * (originalWeight A w e : ℝ) := by
  have length := quota_length_bounds A w unit few
  refine ⟨hn.trans_le length.1, length.2, ?_, ?_⟩
  · intro X mem
    obtain ⟨e, _, seen⟩ := List.mem_flatMap.mp mem
    obtain ⟨copies, rfl⟩ := List.mem_replicate.mp seen
    have positive : 0 < originalWeight A w e := by
      by_contra! zero
      have none : originalWeight A w e = 0 := le_antisymm zero zero_le
      simp [quota, none] at copies
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, positive⟩, rfl⟩
  · intro e
    rw [quotaCuts_count]
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hn.trans_le length.1))).2
    have paid : (quota A w e : ℝ) ≤ 2 * (n : ℝ) * (originalWeight A w e : ℝ) := by
      exact_mod_cast quotaCost A w e
    calc
      _ ≤ 2 * (n : ℝ) * (originalWeight A w e : ℝ) := paid
      _ = (2 * (originalWeight A w e : ℝ)) * (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr length.1) (by positivity)

theorem cuts_spec {n : ℕ} (hn : 0<n) (A : Adjacency n) (w : Weights n)
    (unit : originalTotal A w = 1) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 2*n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by
  dsimp only
  cases decision : emptyCutAccepted A w with
  | true =>
    have good := (emptyCutAccepted_iff A w).mp decision
    simp only [cuts,decision,ite_true,List.length_singleton,List.mem_singleton,Nat.zero_lt_one,true_and]
    refine ⟨by omega,fun X eq => ?_,fun e => ?_⟩
    · subst X
      exact ⟨Finset.empty_subset _,fun s t far => good s t ((demands_iff A w (s,t)).mp far)⟩
    · simp
      positivity
  | false =>
    obtain ⟨s,t,far,⟨witness⟩⟩ := effective_demand A w decision
    have count : (positiveArcs A w).card ≤ n := by
      have card := Finset.card_le_card (positive_on_path A w unit witness far)
      rw [SimplePath.card_edges] at card
      simpa only [Fintype.card_fin] using card.trans (Nat.le_of_lt witness.edgeLength_lt_card)
    obtain ⟨present, horizon, single, paid⟩ := quotaCuts_spec hn A w unit count
    simp only [cuts, decision, Bool.false_eq_true, ite_false]
    refine ⟨present, horizon, ?_, paid⟩
    intro X mem
    obtain ⟨e, hasWeight, rfl⟩ := single X mem
    have arc := ((positiveArcs_mem A w e).mp hasWeight).1
    refine ⟨Finset.singleton_subset_iff.mpr arc, fun u v demand path => ?_⟩
    exact ⟨e, positive_on_path A w unit path ((demands_iff A w (u,v)).mp demand) hasWeight,
      Finset.mem_singleton_self _⟩

theorem cuts_original_factor {n : ℕ} (hn : 2 ≤ n) (A : Adjacency n) (w : Weights n)
    (unit : originalTotal A w = 1) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 2*n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(originalWeight A w e : ℝ)*
          (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have total : totalEdgeWeight (graph A) (weights w) = 1 := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast A w,unit,NNRat.cast_one]
  rw [total,ExactFlowCutGap.efg_one_budget_eq_one hn]
  simpa only [Nat.cast_one,mul_one] using cuts_spec (by omega) A w unit

end DirectedFlowCutGap.RationalUnitBudgetEdgeFamily
