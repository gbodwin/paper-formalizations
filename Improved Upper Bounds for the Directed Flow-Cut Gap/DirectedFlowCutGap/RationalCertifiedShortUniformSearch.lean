import DirectedFlowCutGap.RationalShortUniformSearch
import DirectedFlowCutGap.ShortUniformConstrainedMarginal
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeFamily

/-! Use a certified lower bound to choose the smaller horizon. When all
eligible arcs are already paid, the whole eligible set is the sole cut. -/
namespace DirectedFlowCutGap.RationalCertifiedShortUniformSearch

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge arcSet_value)
open RationalShortUniformSearch (eligible eligible_value searchWithin searchWithin_of_witness)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le)
open ExactFlowCutGap (efg)
open ShortUniformConstrainedMarginal (constrainedArcs edge_uniform_at_original_constrained_arc_count)

def constraints {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  let certified := certifiedLower A w
  (eligible A w).filter fun e => 2*(certified : ℚ≥0)*originalWeight A w e < 1

theorem constraints_cover {n : Nat} (A : Adjacency n) (w : Weights n) :
    constrainedArcs (graph A) (weights w) ⊆ constraints A w := by
  intro e present
  obtain ⟨inSupport,needed⟩ := Finset.mem_filter.mp present
  have counted : e ∈ eligible A w := (eligible_value A w).symm ▸ inSupport
  have actual := (Finset.mem_filter.mp inSupport).1
  have weight := (originalWeight_eq A w e).trans (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual))
  have quiet : (originalWeight A w e : ℝ) = (weights w e : ℝ) := congrArg (fun x : ℝ≥0 => (x : ℝ)) weight
  refine Finset.mem_filter.mpr ⟨counted,?_⟩
  apply (NNRat.cast_lt (K := ℝ)).mp
  simp only [NNRat.cast_mul,NNRat.cast_natCast,NNRat.cast_ofNat,NNRat.cast_one,quiet]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (certifiedLower_le A w)) (by norm_num)) (by positivity)).trans_lt needed

def search {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  let pending := constraints A w
  if pending = ∅ then some [eligible A w] else searchWithin A w (pending.card+1)

theorem search_all_paid {n : Nat} (A : Adjacency n) (w : Weights n)
    (allPaid : constraints A w = ∅) : search A w = some [eligible A w] := by
  simp only [search,ite_eq_left allPaid]

theorem search_spec {n : Nat} (A : Adjacency n) (w : Weights n) :
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    ∃ L, search A w = some L ∧ 0 < L.length ∧ L.length ≤ (constraints A w).card+1 ∧
      (∀ X ∈ L, Good A w X ∧ X ⊆ eligible A w) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(α : ℝ)*(originalWeight A w e : ℝ) := by
  let α := efg n (totalEdgeWeight (graph A) (weights w))
  obtain ⟨R,positive,short,valid,law⟩ := edge_uniform_at_original_constrained_arc_count (graph A) (weights w)
  have bound : R.length ≤ (constraints A w).card+1 :=
    short.trans (Nat.add_le_add_right (Finset.card_le_card (constraints_cover A w)) _)
  have good (X : Finset (Edge n)) (member : X ∈ R) : Good A w X ∧ X ⊆ eligible A w := by
    obtain ⟨canUse,meets⟩ := valid X member
    refine ⟨⟨canUse.trans (Finset.filter_subset _ _),?_⟩,(eligible_value A w).symm ▸ canUse⟩
    exact fun s t requested => meets s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp requested)
  by_cases allPaid : constraints A w = ∅
  · have actual : eligible A w ⊆ graphEdges (graph A) := by
      rw [eligible_value]
      exact Finset.filter_subset _ _
    obtain ⟨X,member⟩ := List.length_pos_iff_exists_mem.mp positive
    obtain ⟨hits,subset⟩ := good X member
    have every : Good A w (eligible A w) := ⟨actual,fun s t demand => edgeCutsPair_mono subset (hits.2 s t demand)⟩
    refine ⟨[eligible A w],search_all_paid A w allPaid,by simp,by simp [allPaid],?_,?_⟩
    · intro Y present
      rw [List.mem_singleton.mp present]
      exact ⟨every,Finset.Subset.refl _⟩
    · intro e
      by_cases picked : e ∈ eligible A w
      · have paid : 1 ≤ 2*(certifiedLower A w : ℚ≥0)*originalWeight A w e := by
          apply le_of_not_gt
          intro against
          have impossible : e ∈ constraints A w := Finset.mem_filter.mpr ⟨picked,against⟩
          rw [allPaid] at impossible
          exact Finset.notMem_empty _ impossible
        have paidReal := (NNRat.cast_le (K := ℝ)).mpr paid
        simp only [NNRat.cast_one,NNRat.cast_mul,NNRat.cast_ofNat,NNRat.cast_natCast] at paidReal
        simp only [List.countP_singleton,decide_eq_true picked,ite_true,List.length_cons,List.length_nil,
          Nat.zero_add,Nat.cast_one,div_one]
        exact paidReal.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (certifiedLower_le A w)) (by norm_num)) (by positivity))
      · simp only [List.countP_singleton,decide_eq_false picked,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_div]
        positivity
  · obtain ⟨L,found,rest⟩ := searchWithin_of_witness (a := α) A w R positive bound good (fun e _ => law e)
    exact ⟨L,by simpa only [search,ite_eq_right allPaid] using found,rest⟩

end DirectedFlowCutGap.RationalCertifiedShortUniformSearch
