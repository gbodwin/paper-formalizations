import DirectedFlowCutGap.ShortUniformConstrainedMarginal
import DirectedFlowCutGap.RationalShortUniformSearch
import DirectedFlowCutGap.RationalDirectInstanceFactor

/-! Search a short uniform family at twice the exact instance rounding factor. -/
namespace DirectedFlowCutGap.RationalInstanceConstrainedUniform

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge candidates mem_candidates)
open RationalShortUniformSearch (eligible eligible_value searchInventoryWithin searchInventoryWithin_of_witness)
open ShortUniformConstrainedMarginal (constrainedArcsAt edge_uniform_at_constrained_arc_count)

def constraints {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) : Finset (Edge n) :=
  (eligible A w).filter fun e => 2*(factor : ℚ≥0)*originalWeight A w e < 1

theorem constraints_eq {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    constraints A w factor = constrainedArcsAt (graph A) (weights w) (factor : ℝ) := by
  classical
  ext e
  rw [constraints,constrainedArcsAt]
  simp only [Finset.mem_filter,eligible_value]
  apply and_congr_right
  intro present
  have actual := (Finset.mem_filter.mp present).1
  have weight := (originalWeight_eq A w e).trans (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual))
  have quiet : (originalWeight A w e : ℝ) = (weights w e : ℝ) :=
    congrArg (fun x : ℝ≥0 => (x : ℝ)) weight
  have cast := (NNRat.cast_lt (K := ℝ) :
    ((2*(factor : ℚ≥0)*originalWeight A w e : ℚ≥0) : ℝ) < ((1 : ℚ≥0) : ℝ) ↔
      2*(factor : ℚ≥0)*originalWeight A w e < 1)
  simpa only [NNRat.cast_mul,NNRat.cast_natCast,NNRat.cast_ofNat,NNRat.cast_one,quiet] using cast.symm

private def inventory {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  candidates A (RationalEdgeThresholds.demands A w) (Finset.univ \ eligible A w)

private theorem inventory_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n)) :
    X ∈ inventory A w ↔ Good A w X ∧ X ⊆ eligible A w := by
  rw [inventory,mem_candidates,Good]
  simp only [and_assoc]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  rfl

/-- Restrict tuple enumeration to inclusion-minimal original-demand cuts on eligible arcs. -/
def minimalInventory {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  RationalInstanceEdgeFactor.minimalCuts (inventory A w)

def searchAt {n : Nat} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    Option (List (Finset (Edge n))) :=
  let pending := constraints A w factor
  if pending = ∅ then some [eligible A w] else searchInventoryWithin A w (minimalInventory A w) (pending.card+1)

def search {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  searchAt A w (RationalDirectInstanceFactor.evaluate A w)

theorem searchAt_spec {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℕ)
    (factor : HasEdgeRoundingFactor (graph A) (weights w) (α : ℝ)) :
    ∃ L, searchAt A w α = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w α).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨R,positive,short,valid,law⟩ := edge_uniform_at_constrained_arc_count (graph A) (weights w)
    (α : ℝ) factor
  have bound : R.length ≤ (constraints A w α).card+1 := by
    rwa [constraints_eq A w α]
  have good (X : Finset (Edge n)) (member : X ∈ R) : Good A w X ∧ X ⊆ eligible A w := by
    obtain ⟨canUse,meets⟩ := valid X member
    refine ⟨⟨canUse.trans (Finset.filter_subset _ _),?_⟩,(eligible_value A w).symm ▸ canUse⟩
    exact fun s t requested => meets s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp requested)
  by_cases allPaid : constraints A w α = ∅
  · have actual : eligible A w ⊆ graphEdges (graph A) := by
      rw [eligible_value]
      exact Finset.filter_subset _ _
    obtain ⟨X,member⟩ := List.length_pos_iff_exists_mem.mp positive
    obtain ⟨hits,subset⟩ := good X member
    have every : Good A w (eligible A w) := ⟨actual,fun s t demand => edgeCutsPair_mono subset (hits.2 s t demand)⟩
    refine ⟨[eligible A w],by simp [searchAt,allPaid],by simp,by simp [allPaid],?_,?_⟩
    · intro Y present
      rw [List.mem_singleton.mp present]
      exact ⟨every,Finset.Subset.refl _⟩
    · intro e
      by_cases picked : e ∈ eligible A w
      · have paid : 1 ≤ 2*(α : ℚ≥0)*originalWeight A w e := by
          apply le_of_not_gt
          intro against
          have impossible : e ∈ constraints A w α := Finset.mem_filter.mpr ⟨picked,against⟩
          rw [allPaid] at impossible
          exact Finset.notMem_empty _ impossible
        have paidReal := (NNRat.cast_le (K := ℝ)).mpr paid
        simp only [NNRat.cast_one,NNRat.cast_mul,NNRat.cast_ofNat,NNRat.cast_natCast] at paidReal
        simpa only [List.countP_singleton,decide_eq_true picked,ite_true,List.length_cons,List.length_nil,
          Nat.zero_add,Nat.cast_one,div_one] using paidReal
      · simp only [List.countP_singleton,decide_eq_false picked,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_div]
        positivity
  · classical
    have listed (X : Finset (Edge n)) (member : X ∈ R) : X ∈ inventory A w :=
      (inventory_iff A w X).mpr (good X member)
    let shrink (X : Finset (Edge n)) : Finset (Edge n) :=
      if h : X ∈ inventory A w then
        (RationalInstanceEdgeFactor.exists_minimal_subset (inventory A w) X h).choose
      else ∅
    have shrinkSpec (X : Finset (Edge n)) (member : X ∈ R) :
        shrink X ∈ minimalInventory A w ∧ shrink X ⊆ X := by
      simpa only [shrink,dite_eq_left (listed X member),minimalInventory] using
        (RationalInstanceEdgeFactor.exists_minimal_subset (inventory A w) X (listed X member)).choose_spec
    let minimized := R.map shrink
    have length : minimized.length = R.length := by simp [minimized]
    have usable (X : Finset (Edge n)) (present : X ∈ minimalInventory A w) :
        Good A w X ∧ X ⊆ eligible A w :=
      (inventory_iff A w X).mp (RationalInstanceEdgeFactor.minimalCuts_subset _ present)
    have belongs (X : Finset (Edge n)) (present : X ∈ minimized) : X ∈ minimalInventory A w := by
      obtain ⟨Y,member,rfl⟩ := List.mem_map.mp present
      exact (shrinkSpec Y member).1
    have margin (e : Edge n) : (minimized.countP (fun X => decide (e ∈ X)) : ℝ)/(minimized.length : ℝ) ≤
        2*(α : ℝ)*(weights w e : ℝ) := by
      have counts : minimized.countP (fun X => decide (e ∈ X)) ≤ R.countP (fun X => decide (e ∈ X)) := by
        change (R.map shrink).countP (fun X => decide (e ∈ X)) ≤ _
        rw [List.countP_map]
        apply List.countP_mono_left
        intro X member selected
        exact decide_eq_true ((shrinkSpec X member).2 (of_decide_eq_true selected))
      rw [length]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr counts) (by positivity)).trans (law e)
    obtain ⟨L,found,rest⟩ := searchInventoryWithin_of_witness (a := α) A w (minimalInventory A w)
      minimized (length.symm ▸ positive) (length.symm ▸ bound) usable belongs (fun e _ => margin e)
    exact ⟨L,by simpa [searchAt,allPaid] using found,rest⟩

theorem search_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := RationalInstanceEdgeFactor.least A w
    ∃ L, search A w = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w α).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  simpa only [search,RationalDirectInstanceFactor.evaluate_eq] using
    searchAt_spec A w (RationalInstanceEdgeFactor.least A w) (RationalInstanceEdgeFactor.least_valid A w)

/-- The original total-weight factor is a valid supplied factor for the same search. -/
theorem searchAt_original_factor_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    ∃ L, searchAt A w α = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w α).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) :=
  searchAt_spec A w _ (ExactFlowCutGap.efg_bound n _ (graph A) (weights w) rfl)

end DirectedFlowCutGap.RationalInstanceConstrainedUniform
