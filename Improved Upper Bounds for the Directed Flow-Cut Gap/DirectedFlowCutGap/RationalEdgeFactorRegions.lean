import DirectedFlowCutGap.NormalizedEdgeLP
import DirectedFlowCutGap.RationalTightSystemWidths
import DirectedFlowCutGap.ExactEdgeWeightPadding
import DirectedFlowCutGap.BinaryRawRational
import DirectedFlowCutGap.RationalCoordinateProjection

/-! A bounded rational system for the weights and distance potentials of a
fixed graph and demand list. It keeps each requested threshold at one. -/
namespace DirectedFlowCutGap.RationalEdgeFactorRegions

open RationalFourierMotzkin
open BinaryFractionalWalkOracle (Adjacency graph)
open scoped BigOperators NNReal NNRat ENNReal

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Space (n : ℕ) := NormalizedEdgeLP.dimension n (n*n)
abbrev Values (n : ℕ) (K : Type*) := Fin (Space n) → K

private def indices (n : ℕ) : (Edge n ⊕ (Edge n × Fin n)) ≃ Fin (Space n) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))).trans
    (NormalizedEdgeLP.coordinates n (n*n))

private def lengthIndex {n : ℕ} (e : Edge n) : Fin (Space n) := indices n (.inl e)
private def potentialIndex {n : ℕ} (p : Edge n) (v : Fin n) : Fin (Space n) := indices n (.inr (p,v))

def length {n : ℕ} {K : Type*} (x : Values n K) (e : Edge n) : K := x (lengthIndex e)
def potential {n : ℕ} {K : Type*} (x : Values n K) (p : Edge n) (v : Fin n) : K :=
  x (potentialIndex p v)

def pairs (n : ℕ) : List (Edge n) := (List.finRange n ×ˢ List.finRange n)

theorem mem_pairs {n : ℕ} (e : Edge n) : e ∈ pairs n :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

private def flag {n : ℕ} (A : Adjacency n) (e : Edge n) : Bool := A[e.1.val][e.2.val]

private theorem flag_iff {n : ℕ} (A : Adjacency n) (e : Edge n) :
    flag A e=true ↔ (graph A).Adj e.1 e.2 := Iff.rfl

private def arcs {n : ℕ} (A : Adjacency n) : List (Edge n) := (pairs n).filter (flag A)

private theorem mem_arcs {n : ℕ} (A : Adjacency n) (e : Edge n) :
    e ∈ arcs A ↔ (graph A).Adj e.1 e.2 := by
  rw [arcs,List.mem_filter,flag_iff]
  exact and_iff_right (mem_pairs _)

def objective {n : ℕ} {K : Type*} [Zero K] (A : Adjacency n) (c : Edge n → K)
    (i : Fin (Space n)) : K :=
  match (indices n).symm i with
  | .inl e => if flag A e then c e else 0
  | .inr _ => 0

private theorem sum_objective {n : ℕ} (A : Adjacency n) (c : Edge n → ℝ) (x : Values n ℝ) :
    ∑ i, objective A c i * x i = ∑ e, if flag A e then c e*length x e else 0 := by
  rw [← Equiv.sum_comp (indices n) (fun i => objective A c i * x i)]
  rw [Fintype.sum_sum_type]
  simp only [objective, Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro e _
  by_cases adj : flag A e = true <;> simp [adj,length,lengthIndex]

private def upper (W : ℚ≥0) : ℚ := max 1 (W : ℚ)

private def row {m : ℕ} (b : ℚ) (terms : List (Fin m × ℚ)) : Row m :=
  ⟨fun i => (terms.map fun term => if i=term.1 then term.2 else 0).sum,b⟩

private theorem row_eval {m : ℕ} (b : ℚ) (terms : List (Fin m × ℚ)) (x : Fin m → ℝ) :
    (row b terms).eval x=(b : ℝ)+(terms.map fun term => (term.2 : ℝ)*x term.1).sum := by
  unfold row Row.eval
  congr 1
  induction terms with
  | nil => simp
  | cons first later ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,add_mul,Finset.sum_add_distrib,ih]
    congr 1
    simp only [apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Impose rational lower and upper bounds on one edge coordinate. -/
def lengthBounds {n : ℕ} (e : Edge n) (lo hi : ℚ) : List (Row (Space n)) :=
  [row (-lo) [(lengthIndex e,1)],row hi [(lengthIndex e,-1)]]

theorem lengthBounds_iff {n : ℕ} (x : Values n ℝ) (e : Edge n) (lo hi : ℚ) :
    Satisfies (lengthBounds e lo hi) x ↔ (lo : ℝ) ≤ length x e ∧ length x e ≤ (hi : ℝ) := by
  simp only [Satisfies,lengthBounds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,row_eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Rat.cast_one,Rat.cast_neg,one_mul,neg_mul,add_zero,length]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by linarith,by linarith⟩

private def budgetRow {n : ℕ} (A : Adjacency n) (W : ℚ≥0) : Row (Space n) :=
  ⟨objective A (fun _ => -1),W⟩

private theorem budget_eval {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (x : Values n ℝ) :
    (budgetRow A W).eval x = ((W : ℚ) : ℝ) - ∑ e, if flag A e then length x e else 0 := by
  have cast (i : Fin (Space n)) : ((objective A (fun _ => (-1 : ℚ)) i : ℚ) : ℝ) =
      objective A (fun _ => (-1 : ℝ)) i := by
    unfold objective
    split
    · rename_i e _
      by_cases h : flag A e = true <;> simp [h]
    · exact Rat.cast_zero
  simp only [budgetRow, Row.eval, cast, sum_objective, neg_mul, one_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : flag A e = true <;> simp [h]

private def boxRows {n : ℕ} (W : ℚ≥0) (i : Fin (Space n)) : List (Row (Space n)) :=
  [row 0 [(i,1)], row (upper W) [(i,-1)]]

private def demandRows {n : ℕ} (A : Adjacency n) (p : Edge n) : List (Row (Space n)) :=
  row 0 [(potentialIndex p p.1,-1)] ::
  row (-1) [(potentialIndex p p.2,1)] ::
  (arcs A).map fun e => row 0 [(lengthIndex e,1),(potentialIndex p e.1,1),(potentialIndex p e.2,-1)]

def rows {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (P : List (Edge n)) : List (Row (Space n)) :=
  budgetRow A W :: (List.finRange (Space n)).flatMap (boxRows W) ++ P.flatMap (demandRows A)

structure Valid {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (P : List (Edge n)) (x : Values n ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  bounded : ∀ i, x i ≤ max 1 ((W : ℚ) : ℝ)
  mass : (∑ e, if flag A e then length x e else 0) ≤ ((W : ℚ) : ℝ)
  start : ∀ p ∈ P, potential x p p.1 ≤ 0
  finish : ∀ p ∈ P, 1 ≤ potential x p p.2
  step : ∀ p ∈ P, ∀ e, (graph A).Adj e.1 e.2 →
    potential x p e.2 ≤ potential x p e.1+length x e

private theorem box_evaluation {n : ℕ} (W : ℚ≥0) (x : Values n ℝ) (i : Fin (Space n)) :
    (∀ r ∈ boxRows W i, 0 ≤ r.eval x) ↔ 0 ≤ x i ∧ x i ≤ max 1 ((W : ℚ) : ℝ) := by
  simp only [boxRows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,row_eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.cast_zero,
    Rat.cast_one,Rat.cast_neg,one_mul,neg_mul,zero_add,add_zero,upper,Rat.cast_max]
  constructor <;> rintro ⟨nonneg,bound⟩ <;> exact ⟨nonneg,by linarith⟩

private theorem demand_evaluation {n : ℕ} (A : Adjacency n) (x : Values n ℝ) (p : Edge n) :
    (∀ r ∈ demandRows A p, 0 ≤ r.eval x) ↔
      potential x p p.1 ≤ 0 ∧ 1 ≤ potential x p p.2 ∧
      ∀ e, (graph A).Adj e.1 e.2 → potential x p e.2 ≤ potential x p e.1+length x e := by
  simp only [demandRows,List.forall_mem_cons,List.forall_mem_map,mem_arcs,row_eval,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.cast_zero,Rat.cast_one,
    Rat.cast_neg,one_mul,neg_mul,zero_add,add_zero, potential,length]
  constructor
  · rintro ⟨hstart,hfinish,hstep⟩
    exact ⟨by linarith,by linarith,fun e arc => by have bound := hstep e arc; linarith⟩
  · rintro ⟨hstart,hfinish,hstep⟩
    exact ⟨by linarith,by linarith,fun e arc => by have bound := hstep e arc; linarith⟩

theorem rows_iff {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (P : List (Edge n)) (x : Values n ℝ) :
    Satisfies (rows A W P) x ↔ Valid A W P x := by
  simp only [Satisfies,rows,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_flatMap,
    box_evaluation,demand_evaluation,budget_eval,sub_nonneg,List.mem_finRange,forall_true_left]
  constructor
  · rintro ⟨⟨mass,boxes⟩,demands⟩
    exact ⟨fun i => (boxes i).1,fun i => (boxes i).2,mass,fun p mem => (demands p mem).1,
      fun p mem => (demands p mem).2.1,fun p mem => (demands p mem).2.2⟩
  · intro good
    exact ⟨⟨good.mass,fun i => ⟨good.nonneg i,good.bounded i⟩⟩,
      fun p mem => ⟨good.start p mem,good.finish p mem,good.step p mem⟩⟩

noncomputable def weight {n : ℕ} (x : Values n ℝ) (e : Edge n) : ℝ≥0 :=
  (length x e).toNNReal

private theorem weight_value {n : ℕ} (x : Values n ℝ) (nonneg : ∀ i, 0 ≤ x i) (e : Edge n) :
    (weight x e : ℝ)=length x e :=
  Real.coe_toNNReal _ (nonneg _)

private noncomputable def distancePotential {n : ℕ} (x : Values n ℝ) (p : Edge n) (v : Fin n) : ℝ≥0 :=
  (potential x p v).toNNReal

private theorem potential_value {n : ℕ} (x : Values n ℝ) (nonneg : ∀ i, 0 ≤ x i) (p : Edge n) (v : Fin n) :
    (distancePotential x p v : ℝ)=potential x p v :=
  Real.coe_toNNReal _ (nonneg _)

theorem weight_budget {n : ℕ} {A : Adjacency n} {W : ℚ≥0} {P : List (Edge n)} {x : Values n ℝ}
    (valid : Valid A W P x) : totalEdgeWeight (graph A) (weight x) ≤ (W : ℝ≥0) := by
  apply NNReal.coe_le_coe.mp
  rw [← WeakDecomposition.sum_actualEdgeWeight]
  convert valid.mass using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : flag A e = true
  · rw [ite_eq_left h,actualEdgeWeight_of_adj _ _ ((flag_iff A e).mp h),weight_value _ valid.nonneg]
  · rw [ite_eq_right h,actualEdgeWeight_of_not_adj _ _ (fun edge => h ((flag_iff A e).mpr edge)),NNReal.coe_zero]

theorem weight_threshold {n : ℕ} {A : Adjacency n} {W : ℚ≥0} {P : List (Edge n)} {x : Values n ℝ}
    (valid : Valid A W P x) {p : Edge n} (member : p ∈ P) :
    p ∈ edgeThresholdDemands (graph A) (weight x) := by
  have start : distancePotential x p p.1=0 := by
    apply NNReal.coe_injective
    rw [potential_value _ valid.nonneg,NNReal.coe_zero]
    exact le_antisymm (valid.start p member) (valid.nonneg _)
  have steps (u v : Fin n) (adj : (graph A).Adj u v) :
      distancePotential x p v ≤ distancePotential x p u+weight x (u,v) := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_add,potential_value _ valid.nonneg,potential_value _ valid.nonneg,
      weight_value _ valid.nonneg]
    exact valid.step p member (u,v) adj
  have target : 1 ≤ distancePotential x p p.2 := by
    apply NNReal.coe_le_coe.mp
    rw [potential_value _ valid.nonneg,NNReal.coe_one]
    exact valid.finish p member
  change 1 ≤ edgeDistance (graph A) (weight x) p.1 p.2
  exact (ENNReal.coe_le_coe.mpr target).trans
    (SparsestNormalizedPotentials.potential_le_distance (graph A) (weight x) (distancePotential x p) p.1 p.2 start steps)

theorem objective_weight {n : ℕ} (A : Adjacency n) (c : Edge n → ℝ≥0) (x : Values n ℝ)
    (nonneg : ∀ i, 0 ≤ x i) :
    (∑ i, objective A (fun e => (c e : ℝ)) i * x i) =
      (weightedEdgeCost (graph A) c (weight x) : ℝ) := by
  rw [sum_objective,coe_weightedEdgeCost_eq_mwPotential,mwPotential]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : flag A e = true
  · rw [ite_eq_left h,actualEdgeWeight_of_adj _ _ ((flag_iff A e).mp h),weight_value _ nonneg]
  · rw [ite_eq_right h,actualEdgeWeight_of_not_adj _ _ (fun edge => h ((flag_iff A e).mpr edge)),NNReal.coe_zero,mul_zero]

private noncomputable def witness {n : ℕ} (A : Adjacency n) (w : Edge n → ℝ≥0) : Values n ℝ :=
  fun i => match (indices n).symm i with
    | .inl e => actualEdgeWeight (graph A) w e
    | .inr (p,v) => SparsestNormalizedPotentials.capped (graph A) w 1 p.1 v

private theorem witness_length {n : ℕ} (A : Adjacency n) (w : Edge n → ℝ≥0) (e : Edge n) :
    length (witness A w) e=(actualEdgeWeight (graph A) w e : ℝ) := by
  simp only [length,witness,lengthIndex,Equiv.symm_apply_apply]

private theorem witness_potential {n : ℕ} (A : Adjacency n) (w : Edge n → ℝ≥0)
    (p : Edge n) (v : Fin n) :
    potential (witness A w) p v=(SparsestNormalizedPotentials.capped (graph A) w 1 p.1 v : ℝ) := by
  simp only [potential,witness,potentialIndex,Equiv.symm_apply_apply]

private theorem witness_nonneg {n : ℕ} (A : Adjacency n) (w : Edge n → ℝ≥0) (i : Fin (Space n)) :
    0 ≤ witness A w i := by
  unfold witness
  split
  · exact NNReal.coe_nonneg _
  · exact NNReal.coe_nonneg _

private theorem capped_le_one {n : ℕ} (A : Adjacency n) (w : Edge n → ℝ≥0) (s v : Fin n) :
    SparsestNormalizedPotentials.capped (graph A) w 1 s v ≤ 1 := by
  apply ENNReal.coe_le_coe.mp
  rw [SparsestNormalizedPotentials.capped_value]
  exact min_le_right _ _

private theorem witness_valid {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (w : Edge n → ℝ≥0) (P : List (Edge n))
    (budget : totalEdgeWeight (graph A) w ≤ (W : ℝ≥0))
    (far : ∀ p ∈ P, p ∈ edgeThresholdDemands (graph A) w) : Valid A W P (witness A w) := by
  refine ⟨witness_nonneg A w,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨slot,rfl⟩ := (indices n).surjective i
    cases slot with
    | inl e =>
      change length (witness A w) e ≤ _
      rw [witness_length]
      apply le_max_of_le_right
      calc
        _ ≤ ∑ f, (actualEdgeWeight (graph A) w f : ℝ) :=
          Finset.single_le_sum (fun f _ => NNReal.coe_nonneg _) (Finset.mem_univ e)
        _ = (totalEdgeWeight (graph A) w : ℝ) := WeakDecomposition.sum_actualEdgeWeight _ _
        _ ≤ _ := NNReal.coe_le_coe.mpr budget
    | inr pair =>
      change potential (witness A w) pair.1 pair.2 ≤ _
      rw [witness_potential]
      exact le_max_of_le_left (NNReal.coe_le_coe.mpr (capped_le_one A w pair.1.1 pair.2))
  · calc
      _ = ∑ e, (actualEdgeWeight (graph A) w e : ℝ) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : flag A e = true
        · simp only [h,ite_true,witness_length]
        · rw [ite_eq_right h,actualEdgeWeight_of_not_adj _ _ (fun edge => h ((flag_iff A e).mpr edge)),NNReal.coe_zero]
      _ = (totalEdgeWeight (graph A) w : ℝ) := WeakDecomposition.sum_actualEdgeWeight _ _
      _ ≤ _ := NNReal.coe_le_coe.mpr budget
  · intro p _
    rw [witness_potential]
    simp [SparsestNormalizedPotentials.capped]
  · intro p mem
    rw [witness_potential]
    have hit : 1 ≤ edgeDistance (graph A) w p.1 p.2 := far p mem
    have eq : SparsestNormalizedPotentials.capped (graph A) w 1 p.1 p.2=1 := by
      apply ENNReal.coe_injective
      rw [SparsestNormalizedPotentials.capped_value,ENNReal.coe_one,min_eq_right hit]
    simp [eq]
  · intro p _ e adj
    rw [witness_potential,witness_potential,witness_length,actualEdgeWeight_of_adj _ _ adj]
    exact NNReal.coe_le_coe.mpr (SparsestNormalizedPotentials.capped_arc (graph A) w 1 p.1 e.1 e.2 adj)

private theorem witness_cost {n : ℕ} (A : Adjacency n) (w c : Edge n → ℝ≥0) :
    (∑ i, objective A (fun e => (c e : ℝ)) i * witness A w i) =
      (weightedEdgeCost (graph A) c w : ℝ) := by
  rw [sum_objective,coe_weightedEdgeCost_eq_mwPotential,mwPotential]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : flag A e = true
  · rw [ite_eq_left h,witness_length]
  · rw [ite_eq_right h,actualEdgeWeight_of_not_adj _ _ (fun edge => h ((flag_iff A e).mpr edge)),NNReal.coe_zero,mul_zero]

theorem region_minimize {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (w c : Edge n → ℝ≥0) (P : List (Edge n))
    (budget : totalEdgeWeight (graph A) w ≤ (W : ℝ≥0))
    (far : ∀ p ∈ P, p ∈ edgeThresholdDemands (graph A) w) :
    ∃ q ∈ RationalFacetCandidates.candidates (rows A W P),
      let x : Values n ℝ := fun i => q i
      Valid A W P x ∧ weightedEdgeCost (graph A) c (weight x) ≤ weightedEdgeCost (graph A) c w := by
  let U : ℝ := max 1 ((W : ℚ) : ℝ)
  have boxed (x : Values n ℝ) (h : Satisfies (rows A W P) x) (i : Fin (Space n)) :
      -U ≤ x i ∧ x i ≤ U := by
    have ok := (rows_iff A W P x).mp h
    have pos : 0≤U := zero_le_one.trans (le_max_left _ _)
    exact ⟨(neg_nonpos.mpr pos).trans (ok.nonneg i),ok.bounded i⟩
  have valid := (rows_iff A W P (witness A w)).mpr (witness_valid A W w P budget far)
  obtain ⟨q,hq,minimum⟩ := RationalFacetCandidates.candidates_minimize
    (rows A W P) (objective A fun e => (c e : ℝ)) (witness A w) U boxed valid
  have good := (rows_iff A W P (fun i => q i)).mp
    (rational_to_real _ q (RationalFacetCandidates.candidates_sound (rows A W P) q hq))
  refine ⟨q,hq,good,NNReal.coe_le_coe.mp ?_⟩
  rw [← objective_weight _ _ _ good.nonneg,← witness_cost]
  exact minimum

open RationalCoordinateProjection (Coordinates expand restrict project expand_restrict expand_zero
  expand_at_index project_satisfies sum_expand)

/-- Lengths matter only on the actual arcs. Potentials matter only for the
chosen demands. The coordinate order is fixed before enumeration. -/
def activeCoordinates {n : ℕ} (A : Adjacency n) (P : List (Edge n)) : Coordinates (Space n) :=
  let keys := (arcs A).map lengthIndex ++ P.flatMap fun p => (List.finRange n).map (potentialIndex p)
  ⟨keys.dedup, List.nodup_dedup keys⟩

private theorem active_length {n : ℕ} (A : Adjacency n) (P : List (Edge n)) (x : Values n ℝ)
    (e : Edge n) (enabled : flag A e = true) :
    let C := activeCoordinates A P
    length (expand C (restrict C x)) e = length x e := by
  apply expand_restrict
  simp only [activeCoordinates, List.mem_dedup, List.mem_append]
  exact Or.inl (List.mem_map_of_mem ((mem_arcs A e).mpr ((flag_iff A e).mp enabled)))

private theorem active_potential {n : ℕ} (A : Adjacency n) (P : List (Edge n)) (x : Values n ℝ)
    (p : Edge n) (member : p ∈ P) (v : Fin n) :
    let C := activeCoordinates A P
    potential (expand C (restrict C x)) p v = potential x p v := by
  apply expand_restrict
  simp only [activeCoordinates, List.mem_dedup, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨p,member,List.mem_map_of_mem (List.mem_finRange v)⟩)

private theorem active_witness {n : ℕ} {A : Adjacency n} {W : ℚ≥0} {P : List (Edge n)}
    {x : Values n ℝ} (valid : Valid A W P x) :
    let C := activeCoordinates A P
    Valid A W P (expand C (restrict C x)) := by
  let C := activeCoordinates A P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases kept : i ∈ C.keys
    · rw [expand_restrict C x i kept]
      exact valid.nonneg i
    · rw [expand_zero _ _ _ kept]
  · intro i
    by_cases kept : i ∈ C.keys
    · rw [expand_restrict C x i kept]
      exact valid.bounded i
    · rw [expand_zero _ _ _ kept]
      positivity
  · have eq : (∑ e, if flag A e then length (expand C (restrict C x)) e else 0) =
        ∑ e, if flag A e then length x e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases enabled : flag A e = true
      · simpa only [ite_eq_left enabled] using active_length A P x e enabled
      · simp only [ite_eq_right enabled]
    rw [eq]
    exact valid.mass
  · intro p member
    rw [active_potential A P x p member]
    exact valid.start p member
  · intro p member
    rw [active_potential A P x p member]
    exact valid.finish p member
  · intro p member e enabled
    simp only [active_potential A P x p member, active_length A P x e ((flag_iff A e).mpr enabled)]
    exact valid.step p member e enabled

/-- A feasible real weighting has an active-coordinate witness with its
actual arc lengths and zero length away from the graph. -/
theorem exists_active_weight_witness {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (w : Edge n → ℝ≥0)
    (P : List (Edge n)) (budget : totalEdgeWeight (graph A) w ≤ (W : ℝ≥0))
    (far : ∀ p ∈ P, p ∈ edgeThresholdDemands (graph A) w) :
    let C := activeCoordinates A P
    ∃ z : Fin C.size → ℝ, Valid A W P (expand C z) ∧
      ∀ e, length (expand C z) e = (actualEdgeWeight (graph A) w e : ℝ) := by
  let C := activeCoordinates A P
  let x := witness A w
  refine ⟨restrict C x,active_witness (witness_valid A W w P budget far),?_⟩
  intro e
  by_cases original : (graph A).Adj e.1 e.2
  · exact (active_length A P x e ((flag_iff A e).mpr original)).trans (witness_length A w e)
  · have absent : lengthIndex e ∉ C.keys := by
      intro included
      simp only [C,activeCoordinates,List.mem_dedup,List.mem_append] at included
      rcases included with direct | potential
      · obtain ⟨a,edge,same⟩ := List.mem_map.mp direct
        have equal := Sum.inl.inj ((indices n).injective same)
        subst a
        exact original ((mem_arcs A e).mp edge)
      · obtain ⟨p,_,inBlock⟩ := List.mem_flatMap.mp potential
        obtain ⟨v,_,same⟩ := List.mem_map.mp inBlock
        have opposite : Sum.inr (p,v) = Sum.inl e := (indices n).injective same
        cases opposite
    change expand C (restrict C x) (lengthIndex e) = _
    rw [expand_zero _ _ _ absent,actualEdgeWeight_of_not_adj _ _ original,NNReal.coe_zero]

def activeCandidates {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (P : List (Edge n)) : List (Values n ℚ) :=
  let C := activeCoordinates A P
  (RationalFacetCandidates.candidates (project C (rows A W P))).map (expand C)

theorem activeCandidates_sound {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (P : List (Edge n))
    {x : Values n ℚ} (member : x ∈ activeCandidates A W P) : Satisfies (rows A W P) x := by
  obtain ⟨q, found, rfl⟩ := List.mem_map.mp member
  exact (project_satisfies _ _ _).mp (RationalFacetCandidates.candidates_sound _ _ found)

def boundedActiveCandidates {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (P : List (Edge n)) :
    List (Values n ℚ) :=
  let C := activeCoordinates A P
  (RationalFacetCandidates.boundedCandidates (project C (rows A W P))).map (expand C)

private theorem boundedActiveCandidates_subset {n : ℕ} (A : Adjacency n) (W : ℚ≥0)
    (P : List (Edge n)) : boundedActiveCandidates A W P ⊆ activeCandidates A W P := by
  intro x member
  obtain ⟨q,found,rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨q,RationalFacetCandidates.boundedCandidates_subset _ found,rfl⟩

theorem boundedActiveCandidates_sound {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (P : List (Edge n))
    {x : Values n ℚ} (member : x ∈ boundedActiveCandidates A W P) : Satisfies (rows A W P) x :=
  activeCandidates_sound A W P (boundedActiveCandidates_subset A W P member)

private theorem expanded_cast {n : ℕ} (C : Coordinates n) (x : Fin C.size → ℚ) :
    (fun i => ((expand C x i : ℚ) : ℝ)) = expand C (fun i => (x i : ℝ)) := by
  funext i
  by_cases present : i ∈ C.keys <;> simp only [expand, present, dite_true, dite_false, Rat.cast_zero]

set_option maxHeartbeats 950000 in
/-- Minimizing on the active coordinates still returns a valid witness for
every real weight and price query in the original region. -/
theorem bounded_active_region_minimize {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (w c : Edge n → ℝ≥0)
    (P : List (Edge n)) (budget : totalEdgeWeight (graph A) w ≤ (W : ℝ≥0))
    (far : ∀ p ∈ P, p ∈ edgeThresholdDemands (graph A) w) :
    ∃ q ∈ boundedActiveCandidates A W P,
      let x : Values n ℝ := fun i => q i
      Valid A W P x ∧ weightedEdgeCost (graph A) c (weight x) ≤ weightedEdgeCost (graph A) c w := by
  let C := activeCoordinates A P
  let reduced := project C (rows A W P)
  let price := objective A (fun e => (c e : ℝ))
  let before := witness A w
  let U : ℝ := max 1 ((W : ℚ) : ℝ)
  have boxed (x : Fin C.size → ℝ) (valid : Satisfies reduced x) (i : Fin C.size) : -U ≤ x i ∧ x i ≤ U := by
    have good := (rows_iff A W P (expand C x)).mp ((project_satisfies _ _ _).mp valid)
    have nonneg := good.nonneg (C.index i)
    have bound := good.bounded (C.index i)
    rw [expand_at_index] at nonneg bound
    have positive : 0 ≤ U := zero_le_one.trans (le_max_left _ _)
    exact ⟨(neg_nonpos.mpr positive).trans nonneg, bound⟩
  have initial : Satisfies reduced (restrict C before) :=
    (project_satisfies _ _ _).mpr ((rows_iff A W P _).mpr
      (active_witness (witness_valid A W w P budget far)))
  obtain ⟨q, found, best⟩ := RationalFacetCandidates.boundedCandidates_minimize reduced
    (restrict C price) (restrict C before) U boxed initial
  let full := expand C q
  have member : full ∈ boundedActiveCandidates A W P := List.mem_map.mpr ⟨q,found,rfl⟩
  have good := (rows_iff A W P (fun i => (full i : ℝ))).mp
    (rational_to_real _ _ (boundedActiveCandidates_sound A W P member))
  refine ⟨full,member,good,NNReal.coe_le_coe.mp ?_⟩
  rw [← objective_weight _ _ _ good.nonneg, ← witness_cost]
  have reducedBefore : (∑ i, price i*expand C (restrict C before) i) = ∑ i, price i*before i := by
    simp only [price, sum_objective]
    apply Finset.sum_congr rfl
    intro e _
    by_cases enabled : flag A e = true
    · simp only [ite_eq_left enabled]
      exact congrArg ((c e : ℝ)* ·) (active_length A P before e enabled)
    · simp only [ite_eq_right enabled]
  change (∑ i, price i*(full i : ℝ)) ≤ ∑ i, price i*before i
  have castAt (i : Fin (Space n)) : (full i : ℝ) = expand C (fun j => (q j : ℝ)) i :=
    congrFun (expanded_cast C q) i
  simp only [castAt, sum_expand]
  exact best.trans ((sum_expand C price (restrict C before)).symm.trans reducedBefore).le

theorem active_region_minimize {n : ℕ} (A : Adjacency n) (W : ℚ≥0) (w c : Edge n → ℝ≥0)
    (P : List (Edge n)) (budget : totalEdgeWeight (graph A) w ≤ (W : ℝ≥0))
    (far : ∀ p ∈ P, p ∈ edgeThresholdDemands (graph A) w) :
    ∃ q ∈ activeCandidates A W P,
      let x : Values n ℝ := fun i => q i
      Valid A W P x ∧ weightedEdgeCost (graph A) c (weight x) ≤ weightedEdgeCost (graph A) c w := by
  obtain ⟨q,member,best⟩ := bounded_active_region_minimize A W w c P budget far
  exact ⟨q,boundedActiveCandidates_subset A W P member,best⟩

def encode {n : ℕ} (x : Values n ℚ) : RationalEdgeThresholds.Weights n :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (length x (u,v)).toNNRat)).1

theorem encode_value {n : ℕ} (x : Values n ℚ) (nonneg : ∀ i, 0 ≤ (x i : ℝ)) :
    RationalEdgeThresholds.weights (encode x) = weight (fun i => (x i : ℝ)) := by
  funext e
  rcases e with ⟨u,v⟩
  apply NNReal.coe_injective
  rw [weight_value _ nonneg]
  unfold RationalEdgeThresholds.weights BinaryFractionalWalkOracle.decodeCost RationalEdgeThresholds.cost encode
  simp only [Vector.getElem_ofFn,BinaryRawRational.encode_value,RawNonnegativeRational.Code.value_ofNNRat]
  change (((length x (u,v)).toNNRat : ℚ) : ℝ) = ((length x (u,v) : ℚ) : ℝ)
  have nonnegEntry : 0 ≤ length x (u,v) :=
    Rat.cast_nonneg.mp (nonneg (lengthIndex (u,v)))
  exact congrArg (fun q : ℚ => (q : ℝ)) (Rat.coe_toNNRat (length x (u,v)) nonnegEntry)

open RationalTightSystemWidths (RowBound)

theorem objective_intCast {n : Nat} (A : Adjacency n) (c : Edge n → ℤ) (i : Fin (Space n)) :
    (objective (K := ℤ) A c i : ℚ) = objective A (fun e => (c e : ℚ)) i := by
  unfold objective
  split
  · split <;> simp
  · simp

private theorem integer_row {m B : Nat} (coeff : Fin m → ℤ) (b : ℤ)
    (small : ∀ i, (coeff i).natAbs ≤ B) (value : b.natAbs ≤ B) :
    RowBound B ⟨fun i => (coeff i : ℚ), (b : ℚ)⟩ :=
  ⟨1, coeff, -b, by norm_num, by simp, by simp, small, by simpa only [Int.natAbs_neg] using value⟩

private theorem unit_sum (items : List ℤ) (unit : ∀ i ∈ items, i.natAbs ≤ 1) : items.sum.natAbs ≤ items.length := by
  induction items with
  | nil => simp
  | cons value tail ih =>
    rw [List.sum_cons, List.length_cons]
    have head := unit value (List.mem_cons_self ..)
    have rest := ih (fun i member => unit i (List.mem_cons_of_mem _ member))
    exact (Int.natAbs_add_le _ _).trans (by omega)

private theorem integral_terms {m B : Nat} (b : ℤ) (terms : List (Fin m × ℤ))
    (rhs : b.natAbs ≤ B) (size : terms.length ≤ B) (unit : ∀ t ∈ terms, t.2.natAbs ≤ 1) :
    RowBound B (row (b : ℚ) (terms.map fun t => (t.1, (t.2 : ℚ)))) := by
  let term (i : Fin m) (t : Fin m × ℤ) : ℤ := if i = t.1 then t.2 else 0
  let coeff (i : Fin m) := (terms.map (term i)).sum
  have casted (i : Fin m) : (coeff i : ℚ) = (row (b : ℚ)
      (terms.map fun t => (t.1, (t.2 : ℚ)))).coeff i := by
    simp only [coeff, row, Int.cast_list_sum, List.map_map, Function.comp_def, term, apply_ite, Int.cast_zero]
  have fits (i : Fin m) : (coeff i).natAbs ≤ B := by
    have all (v : ℤ) (present : v ∈ terms.map (term i)) : v.natAbs ≤ 1 := by
      obtain ⟨t, inTerms, equal⟩ := List.mem_map.mp present
      rw [← equal]
      unfold term
      split
      · exact unit t inTerms
      · simp
    exact (unit_sum _ all).trans (by simpa only [List.length_map] using size)
  have shape : row (b : ℚ) (terms.map fun t => (t.1, (t.2 : ℚ))) =
      ⟨fun i => (coeff i : ℚ), (b : ℚ)⟩ := by
    unfold row
    congr 1
    funext i
    exact (casted i).symm
  rw [shape]
  exact integer_row coeff b fits rhs

theorem rows_integral {n : Nat} (A : Adjacency n) (budget : Nat) (P : List (Edge n)) :
    ∀ r ∈ rows A (budget : ℚ≥0) P, RowBound (max 3 budget) r := by
  intro r member
  have margin : 3 ≤ max 3 budget := le_max_left ..
  have budgetFits : budget ≤ max 3 budget := le_max_right ..
  have oneFits : 1 ≤ max 3 budget := by omega
  rw [rows, List.mem_append, List.mem_cons] at member
  rcases member with (rfl | boxMember) | demandMember
  · let coeff := objective A (fun _ => (-1 : ℤ))
    have fit (i : Fin (Space n)) : (coeff i).natAbs ≤ max 3 budget := by
      unfold coeff objective
      split
      · split <;> simp [oneFits]
      · simp
    have same : budgetRow A (budget : ℚ≥0) = ⟨fun i => (coeff i : ℚ), (budget : ℚ)⟩ := by
      unfold budgetRow
      congr 1
      funext i
      exact (by simpa [coeff] using (objective_intCast A (fun _ => (-1 : ℤ)) i).symm)
    rw [same]
    exact integer_row coeff budget fit (by simpa only [Int.natAbs_natCast] using budgetFits)
  · obtain ⟨i, _, atBox⟩ := List.mem_flatMap.mp boxMember
    rcases List.mem_cons.mp atBox with rfl | hi
    · exact integral_terms 0 [(i, 1)] (by simp) oneFits (by simp)
    · have same : r = row (upper (budget : ℚ≥0)) [(i,-1)] := List.mem_singleton.mp hi
      rw [same, show upper (budget : ℚ≥0) = ((max 1 budget : Nat) : ℚ) by simp [upper, Nat.cast_max]]
      exact integral_terms (max 1 budget : Nat) [(i, -1)]
        (by simpa only [Int.natAbs_natCast] using (max_le oneFits budgetFits)) oneFits (by simp)
  · obtain ⟨p, _, atDemand⟩ := List.mem_flatMap.mp demandMember
    rcases List.mem_cons.mp atDemand with rfl | remaining
    · exact integral_terms 0 [(potentialIndex p p.1, -1)] (by simp) oneFits (by simp)
    · rcases List.mem_cons.mp remaining with rfl | atArc
      · exact integral_terms (-1) [(potentialIndex p p.2, 1)] oneFits oneFits (by simp)
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp atArc
        exact integral_terms 0 [(lengthIndex e, 1), (potentialIndex p e.1, 1), (potentialIndex p e.2, -1)]
          (by simp) margin (by simp)

end DirectedFlowCutGap.RationalEdgeFactorRegions
