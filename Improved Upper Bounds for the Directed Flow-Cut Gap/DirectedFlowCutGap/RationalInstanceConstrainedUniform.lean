import DirectedFlowCutGap.ShortUniformConstrainedMarginal
import DirectedFlowCutGap.RationalShortUniformSearch
import DirectedFlowCutGap.RationalDirectInstanceFactor

/-! Search a short uniform family at twice the exact instance rounding factor. -/
namespace DirectedFlowCutGap.RationalInstanceConstrainedUniform

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open RationalShortUniformSearch (eligible eligible_value searchWithin searchWithin_of_witness)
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

def searchAt {n : Nat} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    Option (List (Finset (Edge n))) :=
  let pending := constraints A w factor
  if pending = ∅ then some [eligible A w] else searchWithin A w (pending.card+1)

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
  · obtain ⟨L,found,rest⟩ := searchWithin_of_witness (a := α) A w R positive bound good (fun e _ => law e)
    exact ⟨L,by simpa [searchAt,allPaid] using found,rest⟩

theorem search_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := RationalInstanceEdgeFactor.least A w
    ∃ L, search A w = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w α).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  simpa only [search,RationalDirectInstanceFactor.evaluate_eq] using
    searchAt_spec A w (RationalInstanceEdgeFactor.least A w) (RationalInstanceEdgeFactor.least_valid A w)

end DirectedFlowCutGap.RationalInstanceConstrainedUniform
