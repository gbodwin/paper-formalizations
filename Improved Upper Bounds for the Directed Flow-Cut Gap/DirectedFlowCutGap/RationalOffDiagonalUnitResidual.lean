import DirectedFlowCutGap.RationalLooplessCompactReduction
import DirectedFlowCutGap.RationalLooplessResidualSingleton
import DirectedFlowCutGap.RationalNearUnitEdgeFamily
import DirectedFlowCutGap.HeavyResidualSurplusQuota

/-! A unit off-diagonal residual can use unit quotas directly. The paid
arcs are attached to each cut without running the general factor search. -/
namespace DirectedFlowCutGap.RationalOffDiagonalUnitResidual

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight modifiedWeight)
open RationalExactEdgeOracle (Edge arcSet_value)
open MeasuredFallbackOffDiagonal (offDiagonal)
open RationalLooplessCompactReduction (graph_offDiagonal good_lift)
open RationalLooplessResidualBudget (residualTotal)
open RationalLooplessResidualSingleton (cut singleton_marginal)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le originalTotal_cast)
open RationalLargeBudgetEdgeFamily (processed processed_originalWeight processed_value)
open HeavyResidualSurplusQuota (remove)
open ExactFlowCutGap (efg)
open RationalNearUnitEdgeFamily (NearBudget)

private theorem graph_remove {n : Nat} (A : Adjacency n) (H : Finset (Edge n)) :
    graph (remove A H) = edgeDeletedGraph (graph A) H := by
  ext s t
  change (remove A H)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ (s,t) ∉ H
  simp [remove]

private theorem paid_subset {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    cut A w lower ⊆ graphEdges (graph (offDiagonal A)) := by
  rw [← arcSet_value]
  change (RationalResidualBudgetEdgeFamily.heavy A w lower).filter (fun e => e.1 ≠ e.2) ⊆ _
  rw [← MeasuredFallbackOffDiagonal.heavy_value]
  exact Finset.filter_subset _ _

private theorem paid_eq {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    cut A w lower =
      RationalResidualBudgetEdgeFamily.heavy A w lower ∩ graphEdges (graph (offDiagonal A)) := by
  ext e
  constructor
  · intro present
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp present).1,paid_subset A w lower present⟩
  · intro present
    have real := (Finset.mem_inter.mp present).2
    rw [mem_graphEdges] at real
    change (offDiagonal A)[e.1.val][e.2.val] = true at real
    have off : e.1 ≠ e.2 := by
      intro loop
      simp [offDiagonal,loop] at real
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp present).1,off⟩

def residual {n : Nat} (A : Adjacency n) (w : Weights n) : Adjacency n :=
  remove (offDiagonal A) (cut A w (certifiedLower A w))

theorem residual_mass {n : Nat} (A : Adjacency n) (w : Weights n) :
    originalTotal (residual A w) (processed w) = residualTotal A w (certifiedLower A w) := by
  apply (NNRat.cast_injective (α := ℝ≥0))
  rw [originalTotal_cast,residual,graph_remove,paid_eq,graph_offDiagonal,processed_value]
  exact (RationalLooplessResidualBudget.residualTotal_value A w (certifiedLower A w)).symm

private def attach {n : Nat} (A : Adjacency n) (w : Weights n) (family : List (Finset (Edge n))) :
    List (Finset (Edge n)) :=
  family.map fun X => cut A w (certifiedLower A w) ∪ X

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  attach A w (RationalUnitBudgetEdgeFamily.cuts (residual A w) (processed w))

def nearCuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  attach A w (RationalNearUnitEdgeFamily.cuts (residual A w) (processed w))

private theorem original_valid {n : Nat} (A : Adjacency n) (w : Weights n) {X : Finset (Edge n)}
    (good : Good (residual A w) (processed w) X) :
    Good A w (cut A w (certifiedLower A w) ∪ X) := by
  let G := graph (offDiagonal A)
  let H := cut A w (certifiedLower A w)
  let q := TinyEdgePreprocessing.weight (weights w)
  apply good_lift A w
  refine ⟨Finset.union_subset (paid_subset A w _) ?_,fun s t demand path => ?_⟩
  · intro e member
    have reached := good.1 member
    rw [residual,graph_remove,mem_graphEdges,edgeDeletedGraph] at reached
    exact (mem_graphEdges _ _).mpr reached.1
  · by_cases already : ∃ e ∈ path.edges, e ∈ H
    · obtain ⟨e,present,paid⟩ := already
      exact ⟨e,present,Finset.mem_union_left _ paid⟩
    · have avoids : path.EdgeAvoids H := fun e present paid => already ⟨e,present,paid⟩
      have target := TinyEdgePreprocessing.thresholdDemands_subset G (weights w)
        ((demands_iff (offDiagonal A) w (s,t)).mp demand)
      have retained : (s,t) ∈ edgeThresholdDemands (edgeDeletedGraph G H) q := by
        apply (coe_le_edgeDistance_iff _ _ s t 1).mpr
        intro p
        exact (coe_le_edgeDistance_iff _ _ s t 1).mp target p.forgetEdgeDeletion
      have thisDemand : (s,t) ∈ RationalEdgeThresholds.demands (residual A w) (processed w) := by
        apply (demands_iff _ _ _).mpr
        rw [residual,graph_remove,processed_value]
        exact retained
      have cutSpec := good.2 s t thisDemand
      rw [residual,graph_remove] at cutSpec
      obtain ⟨e,present,selected⟩ := cutSpec (path.liftEdgeAvoiding H avoids)
      exact ⟨e,present,Finset.mem_union_right _ selected⟩

private theorem modified_le {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    originalWeight (residual A w) (processed w) e ≤ 2*originalWeight A w e := by
  rw [processed_originalWeight]
  have nondecreasing : originalWeight (residual A w) w e ≤ originalWeight A w e := by
    by_cases present : A[e.1.val][e.2.val] = true
    · unfold originalWeight
      rw [ite_eq_left present]
      split
      · exact le_rfl
      · exact bot_le
    · have absent : A[e.1.val][e.2.val] = false := Bool.eq_false_iff.mpr present
      simp [originalWeight,residual,remove,offDiagonal,absent]
  have scale : modifiedWeight (residual A w) w e ≤ 2*originalWeight (residual A w) w e := by
    change (if originalWeight (residual A w) w e ≤ (2*(n : ℚ≥0))⁻¹ then 0
      else 2*originalWeight (residual A w) w e) ≤ _
    split
    · exact bot_le
    · exact le_rfl
  exact scale.trans (mul_le_mul_of_nonneg_left nondecreasing bot_le)

private theorem attach_spec {n : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 0 < certifiedLower A w) {scale : ℝ} (scaleOne : 1 ≤ scale)
    {L : List (Finset (Edge n))} {horizon : Nat}
    (spec : 0 < L.length ∧ L.length ≤ horizon ∧ (∀ X ∈ L, Good (residual A w) (processed w) X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        scale*(originalWeight (residual A w) (processed w) e : ℝ)) :
    let chosen := attach A w L
    0 < chosen.length ∧ chosen.length ≤ horizon ∧ (∀ X ∈ chosen, Good A w X) ∧
      ∀ e, (chosen.countP (fun X => decide (e ∈ X)) : ℝ)/(chosen.length : ℝ) ≤
        (2*scale)*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let H := cut A w (certifiedLower A w)
  obtain ⟨nonempty,length,valid,cap⟩ := spec
  simp only [attach,List.length_map]
  refine ⟨nonempty,length,?_,?_⟩
  · intro X occurred
    obtain ⟨Y,seen,rfl⟩ := List.mem_map.mp occurred
    exact original_valid A w (valid Y seen)
  · intro e
    let k := efg n (totalEdgeWeight (graph A) (weights w))
    have oneNat : 1 ≤ k := Nat.succ_le_of_lt (positive.trans_le (certifiedLower_le A w))
    have oneK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast oneNat
    change (((L.map (fun X => H ∪ X)).countP (fun X => decide (e ∈ X)) : ℕ) : ℝ)/(L.length : ℝ) ≤ _
    by_cases paid : e ∈ H
    · have allowance := singleton_marginal A w (certifiedLower_le A w) e
      have nonzero : (L.length : ℝ) ≠ 0 := by exact_mod_cast nonempty.ne'
      have frequency : ((L.map (fun X => H ∪ X)).countP (fun X => decide (e ∈ X)) : ℝ) /
          (L.length : ℝ) = 1 := by
        simp [List.countP_map,Function.comp_def,Finset.mem_union,paid,nonzero]
      rw [frequency]
      have covered : (1 : ℝ) ≤ 2*(originalWeight A w e : ℝ)*(k : ℝ) := by
        simpa only [show e ∈ cut A w (certifiedLower A w) from paid,ite_true,k] using allowance
      exact covered.trans (by gcongr; linarith)
    · simp only [List.countP_map,Function.comp_def,Finset.mem_union,paid,false_or]
      have scaled : (originalWeight (residual A w) (processed w) e : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by
        exact_mod_cast modified_le A w e
      calc
        _ ≤ scale*(originalWeight (residual A w) (processed w) e : ℝ) := cap e
        _ ≤ scale*(2*(originalWeight A w e : ℝ)) := mul_le_mul_of_nonneg_left scaled (by linarith)
        _ = (2*scale)*(originalWeight A w e : ℝ) := by ring
        _ ≤ _ := by
          have nonnegative : 0 ≤ (2*scale)*(originalWeight A w e : ℝ) := by positivity
          simpa only [mul_one,k] using mul_le_mul_of_nonneg_left oneK nonnegative

theorem cuts_spec {n : Nat} (hn : 0 < n) (A : Adjacency n) (w : Weights n)
    (positive : 0 < certifiedLower A w)
    (unit : residualTotal A w (certifiedLower A w) = 1) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 2*n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        4*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have one : originalTotal (residual A w) (processed w) = 1 := (residual_mass A w).trans unit
  have quota := RationalUnitBudgetEdgeFamily.cuts_spec hn (residual A w) (processed w) one
  simpa only [cuts,show (2:ℝ)*2 = 4 by norm_num] using attach_spec A w positive (scale := 2) (by norm_num) quota

theorem nearCuts_spec {n : Nat} (hn : 0 < n) (A : Adjacency n) (w : Weights n)
    (positive : 0 < certifiedLower A w)
    (near : NearBudget n (residualTotal A w (certifiedLower A w))) :
    let L := nearCuts A w
    0 < L.length ∧ L.length ≤ 4*n+2 ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have atUnit : NearBudget n (originalTotal (residual A w) (processed w)) :=
    (residual_mass A w).symm ▸ near
  have quota := RationalNearUnitEdgeFamily.cuts_spec hn (residual A w) (processed w) atUnit
  simpa only [nearCuts,show (2:ℝ)*4 = 8 by norm_num] using attach_spec A w positive (scale := 4) (by norm_num) quota

def choose {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  if 0 < n ∧ 0 < certifiedLower A w then
    let mass := residualTotal A w (certifiedLower A w)
    if mass = 1 then some (cuts A w)
    else if NearBudget n mass then some (nearCuts A w) else none
  else none

theorem choose_spec {n : Nat} (A : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (chosen : choose A w = some L) :
    0 < L.length ∧ L.length ≤ 4*n+2 ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  by_cases positive : 0 < n ∧ 0 < certifiedLower A w
  · by_cases unit : residualTotal A w (certifiedLower A w) = 1
    · have same : cuts A w = L := by
        simpa only [choose,ite_eq_left positive,ite_eq_left unit,Option.some.injEq] using chosen
      rw [← same]
      obtain ⟨nonempty,length,valid,cap⟩ := cuts_spec positive.1 A w positive.2 unit
      refine ⟨nonempty,length.trans (by omega),valid,fun e => (cap e).trans ?_⟩
      gcongr
      norm_num
    · by_cases near : NearBudget n (residualTotal A w (certifiedLower A w))
      · have same : nearCuts A w = L := by
          simpa only [choose,ite_eq_left positive,ite_eq_right unit,ite_eq_left near,Option.some.injEq] using chosen
        rw [← same]
        exact nearCuts_spec positive.1 A w positive.2 near
      · simp only [choose,ite_eq_left positive,ite_eq_right unit,ite_eq_right near,reduceCtorEq] at chosen
  · simp only [choose,ite_eq_right positive,reduceCtorEq] at chosen

end DirectedFlowCutGap.RationalOffDiagonalUnitResidual
