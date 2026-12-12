import DirectedFlowCutGap.RationalUpperFactorCertificate

/-! Compact the exact rational law in coordinates with nontrivial caps. -/
namespace DirectedFlowCutGap.ConstrainedRationalSupport

open scoped BigOperators NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalExactEdgeOracle (arcSet arcSet_value)
open CompactExactCutLaw (Edge rationalWeight rationalWeight_eq)

def positiveArcs {n : ℕ} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  (arcSet A).filter fun e => 0 < rationalWeight w e

def constrainingArcs {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) : Finset (Edge n) :=
  (positiveArcs A w).filter fun e => (factor : ℚ)*rationalWeight w e < 1

theorem exists_constrained_certificate {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (valid : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    ∃ s ≤ (constrainingArcs A w factor).card+1, ∃ (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ),
      (∀ i, cut i ⊆ positiveArcs A w) ∧ RationalUpperFactorCertificate.check A w factor cut mass = true := by
  classical
  let S := positiveArcs A w
  let C := constrainingArcs A w factor
  let project (cut : Finset (Edge n)) : Finset C := Finset.univ.filter fun e => e.val ∈ cut
  let demanded := edgeThresholdDemands (graph A) (weights w)
  let good (X : Finset C) :=
    ∃ cut : Finset (Edge n), cut ⊆ S ∧ IsIntegralEdgeCut (graph A) cut demanded ∧ project cut = X
  obtain ⟨law,support,edgeCap⟩ := WeakDecomposition.edge_law_of_exact_factor (graph A) (weights w) _ valid
  have lawInside (X : Finset (Edge n)) (member : X ∈ law.support) : X ⊆ S := by
    intro e picked
    have point : 0 < (law X).toReal :=
      ENNReal.toReal_pos ((law.mem_support_iff X).mp member) (law.apply_ne_top X)
    have mu : law.toOuterMeasure {X} ≤ law.toOuterMeasure {Y | e ∈ Y} :=
      law.toOuterMeasure.mono (by simpa using picked)
    rw [law.toOuterMeasure_apply_singleton X] at mu
    have finite : law.toOuterMeasure {Y | e ∈ Y} ≠ ∞ := by
      rw [law.toOuterMeasure_apply]
      exact law.tsum_coe_indicator_ne_top _
    have capPositive := point.trans_le ((ENNReal.toReal_mono finite mu).trans (edgeCap e))
    rw [← rationalWeight_eq w e] at capPositive
    have paid : (0 : ℝ) < (rationalWeight w e : ℝ) := pos_of_mul_pos_right capPositive (Nat.cast_nonneg _)
    exact Finset.mem_filter.mpr
      ⟨by rw [arcSet_value]; exact (support X member).1 picked,by exact_mod_cast paid⟩
  have projected (X : Finset (Edge n)) (member : X ∈ law.support) : good (project X) :=
    ⟨X,lawInside X member,(support X member).2,rfl⟩
  have projectedCap (e : C) :
      (law.toOuterMeasure {X | e ∈ project X}).toReal ≤ (((factor : ℚ)*rationalWeight w e.val : ℚ) : ℝ) := by
    have same : {X | e ∈ project X} = {X | e.val ∈ X} := by ext X; simp [project]
    rw [same]
    simpa only [Rat.cast_mul,Rat.cast_natCast,rationalWeight_eq] using edgeCap e.val
  obtain ⟨s,_,size,compressed,mass,admissible,nonnegative,normalized,caps⟩ :=
    CompactExactCutLaw.rational_compact law project good projected
      (fun e => (factor : ℚ)*rationalWeight w e.val) projectedCap
  let lift (i : Fin s) := (admissible i).choose
  have liftSpec (i : Fin s) := (admissible i).choose_spec
  have count : s ≤ (constrainingArcs A w factor).card+1 := by simpa [C] using size
  refine ⟨s,count,lift,mass,fun i => (liftSpec i).1,decide_eq_true ⟨?_,?_,nonnegative,normalized,?_⟩⟩
  · exact count.trans (Nat.add_le_add_right ((Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod])) 1)
  · intro i
    apply (RationalExactEdgeOracle.checkDemandCut_original_iff A w _).mpr
    refine ⟨?_,?_⟩
    · intro e picked
      rw [← arcSet_value A]
      exact (Finset.mem_filter.mp ((liftSpec i).1 picked)).1
    · intro a b wanted
      exact (liftSpec i).2.1 a b ((RationalEdgeThresholds.demands_iff A w (a,b)).mp wanted)
  · intro e
    by_cases small : e ∈ C
    · let key : C := ⟨e,small⟩
      have same (i : Fin s) : key ∈ compressed i ↔ e ∈ lift i := by
        rw [← (liftSpec i).2.2]
        simp [project,key,lift]
      simpa only [same] using caps key
    · by_cases actual : e ∈ S
      · have capAuto : 1 ≤ (factor : ℚ)*rationalWeight w e :=
          le_of_not_gt (fun h => small (Finset.mem_filter.mpr ⟨actual,h⟩))
        have sub : (∑ i, if e ∈ lift i then mass i else 0) ≤ ∑ i, mass i :=
          Finset.sum_le_sum fun i _ => by split <;> simp [nonnegative i]
        exact sub.trans (normalized.symm ▸ capAuto)
      · have missing (i : Fin s) : e ∉ lift i := fun h => actual ((liftSpec i).1 h)
        simp only [missing,ite_false,Finset.sum_const_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (NNRat.coe_nonneg _)

end DirectedFlowCutGap.ConstrainedRationalSupport
