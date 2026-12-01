import DirectedFlowCutGap.ExactEdgeWeightPadding
import DirectedFlowCutGap.RationalUnitBudgetEdgeFamily

/-! A short uniform family just above total weight one. An arc whose weight
exceeds the total surplus belongs to every reachable threshold path. The
near-unit budget guarantees enough weight on these arcs for integer quotas. -/
namespace DirectedFlowCutGap.RationalNearUnitEdgeFamily

open scoped BigOperators NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open RationalPositiveArcEdgeFamily (positiveArcs positiveArcs_mem)
open RationalInstanceEdgeFactor (emptyCutAccepted emptyCutAccepted_iff)
open RationalUnitBudgetEdgeFamily (quota quotaCuts quotaCuts_length quotaCuts_count)

def NearBudget (n : ℕ) (W : ℚ≥0) : Prop := 1 ≤ W ∧ (n : ℚ≥0)*(W-1) ≤ 1/2

instance (n : ℕ) (W : ℚ≥0) : Decidable (NearBudget n W) := by
  unfold NearBudget
  infer_instance

def mandatory {n : ℕ} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  let total := originalTotal A w
  Finset.univ.filter fun e => total < 1+originalWeight A w e

private theorem mandatory_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    e ∈ mandatory A w ↔ originalTotal A w < 1+originalWeight A w e := by
  simp [mandatory]

private theorem mandatory_actual {n : ℕ} (A : Adjacency n) (w : Weights n)
    (lower : 1 ≤ originalTotal A w) {e : Edge n} (present : e ∈ mandatory A w) :
    e ∈ graphEdges (graph A) := by
  have less := (mandatory_iff A w e).mp present
  have positive : 0 < originalWeight A w e := by
    by_contra! zero
    have noWeight := le_antisymm zero zero_le
    rw [noWeight,add_zero] at less
    exact (not_lt_of_ge lower) less
  exact ((positiveArcs_mem A w e).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,positive⟩)).1

private theorem mandatory_on_path {n : ℕ} (A : Adjacency n) (w : Weights n)
    (lower : 1 ≤ originalTotal A w) {s t : Fin n} (path : SimplePath (graph A) s t)
    (far : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) : mandatory A w ⊆ path.edges := by
  have distance := (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp far path
  intro e present
  have arc := mandatory_actual A w lower present
  by_contra absent
  have support : insert e path.edges ⊆ graphEdges (graph A) :=
    Finset.insert_subset_iff.mpr ⟨arc,path.edges_subset_graphEdges⟩
  have mass : weights w e+path.edgeWeight (weights w) ≤ totalEdgeWeight (graph A) (weights w) := by
    simpa only [SimplePath.edgeWeight,totalEdgeWeight,Finset.sum_insert absent] using
      Finset.sum_le_sum_of_subset (f:=weights w) support
  have actual : actualEdgeWeight (graph A) (weights w) e=weights w e :=
    actualEdgeWeight_of_adj (graph A) (weights w) ((mem_graphEdges (graph A) e).mp arc)
  have spends : totalEdgeWeight (graph A) (weights w) < 1+weights w e := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast A w,← actual,← originalWeight_eq A w e]
    exact_mod_cast (mandatory_iff A w e).mp present
  rw [add_comm 1] at spends
  exact (not_lt_of_ge mass) (spends.trans_le (add_le_add le_rfl distance))

private theorem path_mass {n : ℕ} (A : Adjacency n) (w : Weights n) {s t : Fin n}
    (path : SimplePath (graph A) s t) (far : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) :
    1 ≤ ∑ e ∈ path.edges, originalWeight A w e := by
  have values : ((∑ e ∈ path.edges, originalWeight A w e : ℚ≥0) : ℝ≥0) = path.edgeWeight (weights w) := by
    rw [NNRat.cast_sum,SimplePath.edgeWeight]
    exact Finset.sum_congr rfl fun e seen => (originalWeight_eq A w e).trans
      (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp (path.edges_subset_graphEdges seen)))
  have bound := (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp far path
  rw [← values] at bound
  exact_mod_cast bound

private theorem mandatory_mass {n : ℕ} (A : Adjacency n) (w : Weights n)
    (near : NearBudget n (originalTotal A w)) {s t : Fin n} (path : SimplePath (graph A) s t)
    (far : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) :
    (mandatory A w).card ≤ n ∧ (1/2 : ℚ≥0) ≤ ∑ e ∈ mandatory A w, originalWeight A w e := by
  let M := mandatory A w
  let W := originalTotal A w
  have inside : M ⊆ path.edges := mandatory_on_path A w near.1 path far
  have count : path.edges.card ≤ n := by
    rw [SimplePath.card_edges]
    simpa only [Fintype.card_fin] using Nat.le_of_lt path.edgeLength_lt_card
  refine ⟨(Finset.card_le_card inside).trans count,?_⟩
  have small : (∑ e ∈ path.edges \ M, originalWeight A w e) ≤ 1/2 := by
    calc
      _ ≤ ∑ _ ∈ path.edges \ M, (W-1) := by
        apply Finset.sum_le_sum
        intro e member
        have omitted := (Finset.mem_sdiff.mp member).2
        have paid : 1+originalWeight A w e ≤ W :=
          le_of_not_gt fun bigger => omitted ((mandatory_iff A w e).mpr bigger)
        exact (le_tsub_iff_right near.1).mpr (by simpa only [add_comm] using paid)
      _ = ((path.edges \ M).card : ℚ≥0)*(W-1) := by simp
      _ ≤ (n : ℚ≥0)*(W-1) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans count)) zero_le
      _ ≤ 1/2 := near.2
  have total := path_mass A w path far
  rw [← Finset.sum_sdiff inside (f:=originalWeight A w)] at total
  have halves : (1/2 : ℚ≥0)+1/2=1 := by norm_num
  exact (add_le_add_iff_left (1/2 : ℚ≥0)).mp (halves.le.trans (total.trans (add_le_add small le_rfl)))

private def doubledFields {n : ℕ} (A : Adjacency n) (w : Weights n) : Weights n :=
  let total := originalTotal A w
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if total < 1+originalWeight A w (s,t) then
      (BinaryRational.add w[s.val][t.val] w[s.val][t.val]).1
    else BinaryRational.zero

private theorem doubled_weight {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight A (doubledFields A w) e =
      if e ∈ mandatory A w then 2*originalWeight A w e else 0 := by
  obtain ⟨s,t⟩ := e
  cases arc : A[s.val][t.val] with
  | false => simp [originalWeight,arc]
  | true =>
    simp only [mandatory_iff]
    by_cases picked : originalTotal A w < 1+originalWeight A w (s,t)
    · rw [ite_eq_left picked]
      have stored : (doubledFields A w)[s.val][t.val]=(BinaryRational.add w[s.val][t.val] w[s.val][t.val]).1 := by
        simp only [doubledFields,Vector.getElem_ofFn,Fin.eta,picked,ite_true]
      simp only [originalWeight,arc,ite_true,RationalEdgeDecomposition.weightQ,RationalEdgeThresholds.cost,
        BinaryFractionalWalkOracle.decodeCost,stored,BinaryRational.add_decode,RawNonnegativeRational.Code.value_add,two_mul]
    · rw [ite_eq_right picked]
      have stored : (doubledFields A w)[s.val][t.val]=BinaryRational.zero := by
        simp only [doubledFields,Vector.getElem_ofFn,Fin.eta,picked,ite_false]
      simp only [originalWeight,arc,ite_true,RationalEdgeDecomposition.weightQ,RationalEdgeThresholds.cost,
        BinaryFractionalWalkOracle.decodeCost,stored,BinaryRational.decode_zero,RawNonnegativeRational.Code.value_zero]

private theorem quota_value {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    quota A (doubledFields A w) e =
      if e ∈ mandatory A w then ⌊(4*(n : ℚ≥0))*originalWeight A w e⌋₊ else 0 := by
  unfold quota
  rw [doubled_weight]
  by_cases selected : e ∈ mandatory A w
  · simp only [selected,ite_true]
    congr 1
    ring
  · simp [selected]

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  if emptyCutAccepted A w then [∅] else quotaCuts A (doubledFields A w)

private theorem quota_bounds {n : ℕ} (A : Adjacency n) (w : Weights n)
    (near : NearBudget n (originalTotal A w)) (small : (mandatory A w).card ≤ n)
    (mass : (1/2 : ℚ≥0) ≤ ∑ e ∈ mandatory A w, originalWeight A w e) :
    n ≤ (quotaCuts A (doubledFields A w)).length ∧ (quotaCuts A (doubledFields A w)).length ≤ 4*n+2 := by
  let M := mandatory A w
  let q := quota A (doubledFields A w)
  let W := originalTotal A w
  change M.card ≤ n at small
  change (1/2 : ℚ≥0) ≤ ∑ e ∈ M, originalWeight A w e at mass
  have support : (quotaCuts A (doubledFields A w)).length = ∑ e ∈ M, q e := by
    rw [quotaCuts_length]
    exact (Finset.sum_subset (Finset.subset_univ M) (f:=q) (fun e _ absent => by
      simp [q,quota_value,show e ∉ mandatory A w from absent])).symm
  rw [support]
  have upper : ((∑ e ∈ M, q e) : ℚ≥0) ≤ 4*(n : ℚ≥0)+2 := by
    calc
      _ = ∑ e ∈ M, (q e : ℚ≥0) := rfl
      _ ≤ ∑ e ∈ M, (4*(n : ℚ≥0))*originalWeight A w e := Finset.sum_le_sum fun e h => by
        simp only [q,quota_value,ite_eq_left (show e ∈ mandatory A w from h)]
        exact Nat.floor_le zero_le
      _ = (4*(n : ℚ≥0))*(∑ e ∈ M, originalWeight A w e) := by rw [Finset.mul_sum]
      _ ≤ (4*(n : ℚ≥0))*W := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset (Finset.subset_univ M)) zero_le
      _ = (4*(n : ℚ≥0))*(W-1+1) := congrArg (fun w => (4*(n : ℚ≥0))*w) (tsub_add_cancel_of_le near.1).symm
      _ = 4*((n : ℚ≥0)*(W-1))+4*(n : ℚ≥0) := by ring
      _ ≤ _ := by
        have gap : (n : ℚ≥0)*(W-1) ≤ 1/2 := near.2
        have times := mul_le_mul_of_nonneg_left gap (show 0 ≤ (4 : ℚ≥0) from zero_le)
        have bound : (4 : ℚ≥0)*(1/2)=2 := by norm_num
        rw [bound] at times
        exact (add_le_add times (show 4*(n : ℚ≥0) ≤ 4*(n : ℚ≥0) from le_rfl)).trans_eq (add_comm _ _)
  have rounding : (∑ e ∈ M, (4*(n : ℚ≥0))*originalWeight A w e) ≤
      ((∑ e ∈ M, q e) : ℚ≥0)+(M.card : ℚ≥0) := by
    rw [show (M.card : ℚ≥0) = ∑ _ ∈ M, (1 : ℚ≥0) from by simp,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e seen
    simp only [q,quota_value,ite_eq_left (show e ∈ mandatory A w from seen)]
    exact (Nat.lt_floor_add_one _).le
  have major : (2*(n : ℚ≥0)) ≤ ((∑ e ∈ M, q e) : ℚ≥0)+(M.card : ℚ≥0) := by
    apply le_trans _ rounding
    rw [← Finset.mul_sum]
    calc
      _ = (4*(n : ℚ≥0))*(1/2 : ℚ≥0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mass zero_le
  have majorNat : 2*n ≤ (∑ e ∈ M, q e)+M.card := by exact_mod_cast major
  exact ⟨by omega,by exact_mod_cast upper⟩

private theorem reachable_demand {n : ℕ} (A : Adjacency n) (w : Weights n)
    (needed : emptyCutAccepted A w=false) :
    ∃ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) ∧ Nonempty (SimplePath (graph A) s t) := by
  by_contra missing
  have avoids : IsIntegralEdgeCut (graph A) ∅ (edgeThresholdDemands (graph A) (weights w)) :=
    fun s t far path => (missing ⟨s,t,far,⟨path⟩⟩).elim
  have paid := (emptyCutAccepted_iff A w).mpr avoids
  rw [needed] at paid
  cases paid

theorem cuts_spec {n : ℕ} (hn : 0<n) (A : Adjacency n) (w : Weights n)
    (near : NearBudget n (originalTotal A w)) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 4*n+2 ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 4*(originalWeight A w e : ℝ) := by
  dsimp only
  cases needed : emptyCutAccepted A w with
  | true =>
    have good := (emptyCutAccepted_iff A w).mp needed
    simp only [cuts,needed,ite_true,List.length_singleton,List.mem_singleton,Nat.zero_lt_one,true_and]
    refine ⟨by omega,fun X same => ?_,fun e => ?_⟩
    · subst X
      exact ⟨Finset.empty_subset _,fun s t far => good s t ((demands_iff A w (s,t)).mp far)⟩
    · simp
      positivity
  | false =>
    obtain ⟨s,t,far,⟨path⟩⟩ := reachable_demand A w needed
    obtain ⟨count,mass⟩ := mandatory_mass A w near path far
    obtain ⟨lower,upper⟩ := quota_bounds A w near count mass
    simp only [cuts,needed,Bool.false_eq_true,ite_false]
    refine ⟨hn.trans_le lower,upper,?_⟩
    constructor
    · intro X member
      obtain ⟨e,_,seen⟩ := List.mem_flatMap.mp member
      obtain ⟨copies,rfl⟩ := List.mem_replicate.mp seen
      have mandatoryEdge : e ∈ mandatory A w := by
        by_contra absent
        simp [quota_value,absent] at copies
      refine ⟨Finset.singleton_subset_iff.mpr (mandatory_actual A w near.1 mandatoryEdge),fun u v demand p => ?_⟩
      exact ⟨e,mandatory_on_path A w near.1 p ((demands_iff A w (u,v)).mp demand) mandatoryEdge,
        Finset.mem_singleton_self _⟩
    · intro e
      rw [quotaCuts_count]
      apply (div_le_iff₀ (Nat.cast_pos.mpr (hn.trans_le lower))).2
      have cap : (quota A (doubledFields A w) e : ℚ≥0) ≤ (4*(n : ℚ≥0))*originalWeight A w e := by
        rw [quota_value]
        split
        · exact Nat.floor_le zero_le
        · exact zero_le
      calc
        _ ≤ 4*(n : ℝ)*(originalWeight A w e : ℝ) := by exact_mod_cast cap
        _ = (4*(originalWeight A w e : ℝ))*(n : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lower) (by positivity)

theorem cuts_original_factor {n : ℕ} (hn : 2 ≤ n) (A : Adjacency n) (w : Weights n)
    (near : NearBudget n (originalTotal A w)) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 4*n+2 ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        4*(originalWeight A w e : ℝ)*
          (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have total : (1 : ℝ≥0) ≤ totalEdgeWeight (graph A) (weights w) := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast A w]
    exact_mod_cast near.1
  have factor : 1 ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) := by
    rw [← ExactFlowCutGap.efg_one_budget_eq_one hn]
    exact ExactFlowCutGap.efg_mono_weight (by omega) total
  obtain ⟨some,small,valid,paid⟩ := cuts_spec (by omega : 0<n) A w near
  exact ⟨some,small,valid,fun e => (paid e).trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast factor))⟩

end DirectedFlowCutGap.RationalNearUnitEdgeFamily
