import DirectedFlowCutGap.ShortUniformMarginal
import DirectedFlowCutGap.RationalFourierMotzkin
import DirectedFlowCutGap.RationalEdgeThresholds

/-! Compress cut marginals without rounding probability masses. -/
namespace DirectedFlowCutGap.CompactExactCutLaw

open scoped BigOperators NNReal ENNReal

def indicator {K E : Type*} [Zero K] [One K] [DecidableEq E] (X : Finset E) (e : E) : K :=
  if e ∈ X then 1 else 0

theorem compact {A E : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (p : PMF A) (outcome : A → Finset E) (good : Finset E → Prop)
    (valid : ∀ a ∈ p.support, good (outcome a)) :
    ∃ s, 0 < s ∧ s ≤ Fintype.card E+1 ∧
      ∃ (cut : Fin s → Finset E) (mass : Fin s → ℝ),
        (∀ i, good (cut i)) ∧ (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧
        ∀ e, (∑ i, mass i * indicator (cut i) e) =
          (p.toOuterMeasure {a | e ∈ outcome a}).toReal := by
  classical
  let S := Finset.univ.filter (· ∈ p.support)
  let prob (a : A) := (p a).toReal
  let z (a : A) : E → ℝ := indicator (outcome a)
  have zero (a : A) (absent : a ∉ S) : prob a = 0 := by
    have missing : a ∉ p.support := fun found => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ a,found⟩)
    rw [show prob a = (p a).toReal from rfl,(p.apply_eq_zero_iff _).mpr missing,ENNReal.toReal_zero]
  have normal : ∑ a ∈ S, prob a = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun a _ => zero a)]
    have total : ∑ a, p a = 1 := (tsum_fintype (f := p)).symm.trans p.tsum_coe
    simp only [prob,← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),total,ENNReal.toReal_one]
  let mean : E → ℝ := ∑ a ∈ S, prob a • z a
  have mixed : mean ∈ convexHull ℝ (indicator '' {X | good X}) :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ => ENNReal.toReal_nonneg) normal
      (fun a member => subset_convexHull ℝ _ ⟨outcome a,valid a (Finset.mem_filter.mp member).2,rfl⟩)
  obtain ⟨I,finite,vector,mixMass,hits,indep,positive,normalized,meanEq⟩ :=
    eq_pos_convex_span_of_mem_convexHull mixed
  choose cut admissible maps using (fun i => hits (Set.mem_range_self i))
  let s := Fintype.card I
  let idx := (Fintype.equivFin I).symm
  have dimension : s ≤ Fintype.card E+1 := by
    have subspace := Submodule.finrank_le (vectorSpan ℝ (Set.range vector))
    rw [Module.finrank_fintype_fun_eq_card] at subspace
    exact indep.card_le_finrank_succ.trans (Nat.add_le_add_right subspace 1)
  have nonempty : 0 < s := by
    by_contra! absent
    have empty : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero absent)
    simp at normalized
  refine ⟨s,nonempty,dimension,fun i => cut (idx i),fun i => mixMass (idx i),
    fun i => admissible (idx i),fun i => (positive _).le,(Equiv.sum_comp idx mixMass).trans normalized,?_⟩
  intro e
  have localMean : (∑ i : Fin s, mixMass (idx i)*indicator (cut (idx i)) e) = mean e := by
    rw [Equiv.sum_comp idx (fun i => mixMass i*indicator (cut i) e)]
    have laws (i : I) : indicator (cut i) e = vector i e := congrFun (maps i) e
    simpa only [laws,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun meanEq e
  rw [localMean]
  simp only [mean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_subset (Finset.subset_univ _) (fun a _ absent => by rw [zero a absent,zero_mul]),
    PMF.toOuterMeasure_apply_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases picked : e ∈ outcome a <;> simp [prob,z,indicator,Set.indicator,picked]
  · intro a _
    by_cases picked : e ∈ outcome a <;> simp [Set.indicator,picked,p.apply_ne_top]

open RationalFourierMotzkin (Row Satisfies solve)

private def nonnegativeRow {s : ℕ} (i : Fin s) : Row s :=
  ⟨fun j => if j = i then 1 else 0,0⟩

private def normalRow (s : ℕ) (sign : ℚ) : Row s :=
  ⟨fun _ => sign,-sign⟩

private def capRow {s : ℕ} {E : Type} [DecidableEq E] (cut : Fin s → Finset E) (cap : E → ℚ) (e : E) :
    Row s :=
  ⟨fun i => -(indicator (cut i) e : ℚ),cap e⟩

private def rowsOn {s : ℕ} {E : Type} [DecidableEq E]
    (keys : List E) (cut : Fin s → Finset E) (cap : E → ℚ) : List (Row s) :=
  (List.finRange s).map nonnegativeRow ++ [normalRow s 1,normalRow s (-1)] ++
    keys.map (capRow cut cap)

private noncomputable def rows {s : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (cut : Fin s → Finset E) (cap : E → ℚ) : List (Row s) :=
  rowsOn Finset.univ.toList cut cap

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {s : ℕ}
variable {E : Type} [DecidableEq E]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem nonnegative_value (mass : Fin s → K) (i : Fin s) :
    (nonnegativeRow i).eval mass = mass i := by
  simp [Row.eval,nonnegativeRow,apply_ite,ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem normal_value (mass : Fin s → K) (sign : ℚ) :
    (normalRow s sign).eval mass = (sign : K)*((∑ i, mass i)-1) := by
  simp only [Row.eval,normalRow,Rat.cast_neg,← Finset.mul_sum]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem cap_value (cut : Fin s → Finset E) (cap : E → ℚ) (mass : Fin s → K) (e : E) :
    (capRow cut cap e).eval mass = (cap e : K) - ∑ i, mass i * indicator (cut i) e := by
  have terms (i : Fin s) : ((-(indicator (cut i) e : ℚ)) : K)*mass i =
      -(mass i*indicator (cut i) e) := by
    unfold indicator
    split <;> simp
  simp only [Row.eval,capRow,Rat.cast_neg,terms,Finset.sum_neg_distrib,sub_eq_add_neg]

private theorem rowsOn_iff (keys : List E) (covers : ∀ e, e ∈ keys)
    (cut : Fin s → Finset E) (cap : E → ℚ) (mass : Fin s → K) :
    Satisfies (rowsOn keys cut cap) mass ↔
      (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧ (∀ e, (∑ i, mass i*indicator (cut i) e) ≤ (cap e : K)) := by
  constructor
  · intro feasible
    refine ⟨fun i => ?_,?_,fun e => ?_⟩
    · have h := feasible (nonnegativeRow i) (by simp [rowsOn])
      simpa only [nonnegative_value] using h
    · have lower := feasible (normalRow s 1) (by simp [rowsOn])
      have upper := feasible (normalRow s (-1)) (by simp [rowsOn])
      simp [normal_value] at lower upper
      exact le_antisymm (by linarith only [upper]) lower
    · have member : capRow cut cap e ∈ rowsOn keys cut cap :=
        List.mem_append_right _ (List.mem_map.mpr ⟨e,covers e,rfl⟩)
      have h := feasible (capRow cut cap e) member
      simpa only [cap_value,sub_nonneg] using h
  · rintro ⟨positive,normalized,caps⟩ row inside
    simp only [rowsOn,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with (⟨i,_,rfl⟩ | (rfl | rfl)) | ⟨e,_,rfl⟩
    · simpa only [nonnegative_value] using positive i
    · simp [normal_value,normalized]
    · simp [normal_value,normalized]
    · simpa only [cap_value,sub_nonneg] using caps e

private theorem rows_iff [Fintype E] (cut : Fin s → Finset E) (cap : E → ℚ) (mass : Fin s → K) :
    Satisfies (rows cut cap) mass ↔
      (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧ (∀ e, (∑ i, mass i*indicator (cut i) e) ≤ (cap e : K)) :=
  rowsOn_iff _ (by simp) cut cap mass
end

/-- Solve the same marginal constraints using an explicit executable coordinate list. -/
def solveMasses {s : ℕ} {E : Type} [DecidableEq E] (keys : List E)
    (cut : Fin s → Finset E) (cap : E → ℚ) : Option (Fin s → ℚ) :=
  solve s (rowsOn keys cut cap)

theorem solveMasses_sound {s : ℕ} {E : Type} [DecidableEq E] (keys : List E) (covers : ∀ e, e ∈ keys)
    (cut : Fin s → Finset E) (cap : E → ℚ) (mass : Fin s → ℚ)
    (found : solveMasses keys cut cap = some mass) :
    (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧ (∀ e, (∑ i, if e ∈ cut i then mass i else 0) ≤ cap e) := by
  obtain ⟨positive,normalized,within⟩ := (rowsOn_iff keys covers cut cap mass).mp
    (RationalFourierMotzkin.solve_sound _ mass found)
  exact ⟨positive,normalized,fun e => by simpa [indicator,mul_ite] using within e⟩

theorem solveMasses_complete {s : ℕ} {E : Type} [DecidableEq E] (keys : List E) (covers : ∀ e, e ∈ keys)
    (cut : Fin s → Finset E) (cap : E → ℚ) (mass : Fin s → ℚ)
    (positive : ∀ i, 0 ≤ mass i) (normalized : (∑ i, mass i) = 1)
    (within : ∀ e, (∑ i, if e ∈ cut i then mass i else 0) ≤ cap e) :
    (solveMasses keys cut cap).isSome = true := by
  have rational : Satisfies (rowsOn keys cut cap) mass :=
    (rowsOn_iff keys covers cut cap mass).mpr
      ⟨positive,normalized,fun e => by simpa [indicator,mul_ite] using within e⟩
  exact RationalFourierMotzkin.solve_complete _ (fun i => (mass i : ℝ))
    (RationalFourierMotzkin.rational_to_real _ mass rational)

theorem rational_compact {A E : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (p : PMF A) (outcome : A → Finset E) (good : Finset E → Prop)
    (valid : ∀ a ∈ p.support, good (outcome a)) (cap : E → ℚ)
    (within : ∀ e, (p.toOuterMeasure {a | e ∈ outcome a}).toReal ≤ (cap e : ℝ)) :
    ∃ s, 0 < s ∧ s ≤ Fintype.card E+1 ∧
      ∃ (cut : Fin s → Finset E) (mass : Fin s → ℚ),
        (∀ i, good (cut i)) ∧ (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧
        ∀ e, (∑ i, (if e ∈ cut i then mass i else 0)) ≤ cap e := by
  obtain ⟨s,pos,size,cut,mass,goodCut,nonnegative,normalized,marginal⟩ := compact p outcome good valid
  have realFeasible : Satisfies (rows cut cap) mass :=
    (rows_iff cut cap mass).mpr ⟨nonnegative,normalized,fun e => (marginal e).trans_le (within e)⟩
  have ready := RationalFourierMotzkin.solve_complete _ _ realFeasible
  obtain ⟨solution,found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨nonnegativeQ,normalizedQ,caps⟩ :=
    (rows_iff cut cap solution).mp (RationalFourierMotzkin.solve_sound _ _ found)
  refine ⟨s,pos,size,cut,solution,goodCut,nonnegativeQ,normalizedQ,?_⟩
  intro e
  simpa [indicator,mul_ite] using caps e

open BinaryFractionalWalkOracle (Adjacency graph decodeCost)
open RationalEdgeThresholds (Weights weights cost)

abbrev Edge (n : ℕ) := Fin n × Fin n

def rationalWeight {n : ℕ} (w : Weights n) (e : Edge n) : ℚ :=
  ((decodeCost (cost w) e).value : ℚ)

theorem rationalWeight_eq {n : ℕ} (w : Weights n) (e : Edge n) :
    (rationalWeight w e : ℝ) = (weights w e : ℝ) := rfl

private def restrict {E : Type*} [DecidableEq E] (S X : Finset E) : Finset S :=
  Finset.univ.filter fun e => e.val ∈ X

private def lift {E : Type*} (S : Finset E) (X : Finset S) : Finset E :=
  X.map ⟨Subtype.val,Subtype.val_injective⟩

private theorem lift_subset {E : Type*} (S : Finset E) (X : Finset S) : lift S X ⊆ S := by
  intro e member
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp member
  exact x.property

private theorem lift_mem {E : Type*} (S : Finset E) (X : Finset S) (e : S) :
    e.val ∈ lift S X ↔ e ∈ X := by
  exact Finset.mem_map' ⟨Subtype.val,Subtype.val_injective⟩

private theorem lift_restrict {E : Type*} [DecidableEq E] {S X : Finset E} (inside : X ⊆ S) :
    lift S (restrict S X) = X := by
  ext e
  by_cases actual : e ∈ S
  · let a : S := ⟨e,actual⟩
    change a.val ∈ lift S (restrict S X) ↔ a.val ∈ X
    rw [lift_mem]
    simp [restrict]
  · exact ⟨fun h => (actual (lift_subset S _ h)).elim,fun h => (actual (inside h)).elim⟩

theorem edge_sparse_upper_witness {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (rounded : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    ∃ s, 0 < s ∧ s ≤ (graphEdges (graph A)).card+1 ∧
      ∃ (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ),
      (∀ i, cut i ⊆ graphEdges (graph A) ∧
        IsIntegralEdgeCut (graph A) (cut i) (edgeThresholdDemands (graph A) (weights w))) ∧
      (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧
      ∀ e, (∑ i, if e ∈ cut i then mass i else 0) ≤ (factor : ℚ)*rationalWeight w e := by
  classical
  let S := graphEdges (graph A)
  let demand := edgeThresholdDemands (graph A) (weights w)
  obtain ⟨law,valid,caps⟩ := WeakDecomposition.edge_law_of_exact_factor (graph A) (weights w) _ rounded
  let good (C : Finset S) := IsIntegralEdgeCut (graph A) (lift S C) demand
  have admissible (X : Finset (Edge n)) (member : X ∈ law.support) : good (restrict S X) := by
    unfold good
    rw [lift_restrict (valid X member).1]
    exact (valid X member).2
  have bounds (e : S) :
      (law.toOuterMeasure {X | e ∈ restrict S X}).toReal ≤ (((factor : ℚ)*rationalWeight w e.val : ℚ) : ℝ) := by
    have same : {X | e ∈ restrict S X} = {X | e.val ∈ X} := by ext X; simp [restrict]
    rw [same]
    simpa only [Rat.cast_mul,Rat.cast_natCast,rationalWeight_eq] using caps e.val
  obtain ⟨s,pos,size,cut,mass,goodCut,nonnegative,normalized,margin⟩ :=
    rational_compact law (restrict S) good admissible (fun e => (factor : ℚ)*rationalWeight w e.val) bounds
  refine ⟨s,pos,by simpa using size,fun i => lift S (cut i),mass,
    fun i => ⟨lift_subset S _,goodCut i⟩,nonnegative,normalized,?_⟩
  intro e
  by_cases actual : e ∈ S
  · let a : S := ⟨e,actual⟩
    change (∑ i, if a.val ∈ lift S (cut i) then mass i else 0) ≤ (factor : ℚ)*rationalWeight w a.val
    simpa only [lift_mem] using margin a
  · have absent (i : Fin s) : e ∉ lift S (cut i) := fun h => actual (lift_subset S _ h)
    simp only [absent,ite_false,Finset.sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (NNRat.coe_nonneg _)

theorem edge_upper_witness {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (rounded : HasEdgeRoundingFactor (graph A) (weights w) (factor : ℝ)) :
    ∃ s, 0 < s ∧ s ≤ n*n+1 ∧ ∃ (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ),
      (∀ i, cut i ⊆ graphEdges (graph A) ∧
        IsIntegralEdgeCut (graph A) (cut i) (edgeThresholdDemands (graph A) (weights w))) ∧
      (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧
      ∀ e, (∑ i, if e ∈ cut i then mass i else 0) ≤ (factor : ℚ)*rationalWeight w e := by
  obtain ⟨s,pos,size,cut,mass,available⟩ := edge_sparse_upper_witness A w factor rounded
  have bound : (graphEdges (graph A)).card ≤ n*n :=
    (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod])
  exact ⟨s,pos,size.trans (Nat.add_le_add_right bound 1),cut,mass,available⟩

end DirectedFlowCutGap.CompactExactCutLaw
