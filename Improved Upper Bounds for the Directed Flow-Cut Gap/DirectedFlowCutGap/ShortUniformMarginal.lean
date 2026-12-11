import DirectedFlowCutGap.WeakCutExactMarginal
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Turning a real cut law into a uniform list with linear size in the
number of constrained coordinates and at most twice the marginals. -/
namespace DirectedFlowCutGap.ShortUniformMarginal

open scoped BigOperators NNReal ENNReal
open Set

noncomputable section

private def allocated {A : Type*} {s : Nat} (T : Nat) (outcome : Fin s → A)
    (mass : Fin s → ℝ) : List A :=
  (List.finRange s).flatMap fun i => List.replicate (⌊2*(T : ℝ)*mass i⌋₊) (outcome i)

private theorem allocated_length {A : Type*} {s T : Nat} (fits : s ≤ T) (outcome : Fin s → A)
    (mass : Fin s → ℝ) (normal : ∑ i, mass i = 1) :
    T ≤ (allocated T outcome mass).length := by
  let quota i := ⌊2*(T : ℝ)*mass i⌋₊
  have length : (allocated T outcome mass).length = ∑ i, quota i := by
    simp only [allocated,List.length_flatMap,List.length_replicate,List.finRange,List.map_ofFn,
      List.sum_ofFn,quota,Function.comp_def]
  have rooms : (∑ i : Fin s, 2*(T : ℝ)*mass i) ≤ ∑ i, ((quota i : ℝ)+1) :=
    Finset.sum_le_sum (fun i _ => (Nat.lt_floor_add_one (2*(T : ℝ)*mass i)).le)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,normal,mul_one] at rooms
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at rooms
  rw [length]
  have fitsReal : (s : ℝ) ≤ T := Nat.cast_le.mpr fits
  have cast : (T : ℝ) ≤ (∑ i : Fin s, quota i : Nat) := by
    push_cast
    linarith
  exact_mod_cast cast

private theorem allocated_event {A : Type*} {s T : Nat} (outcome : Fin s → A)
    (mass : Fin s → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (event : A → Bool) :
    ((allocated T outcome mass).countP event : ℝ) ≤
      2*(T : ℝ)*∑ i, mass i * (if event (outcome i) then 1 else 0) := by
  have count : (allocated T outcome mass).countP event =
      ∑ i : Fin s, if event (outcome i) then ⌊2*(T : ℝ)*mass i⌋₊ else 0 := by
    simp only [allocated,List.countP_flatMap,List.countP_replicate,Function.comp_def,List.finRange,
      List.map_ofFn,List.sum_ofFn]
  rw [count,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split
  · rw [mul_one]
    exact Nat.floor_le (mul_nonneg (by positivity) (nonneg i))
  · simp

private def indicator {E : Type*} [DecidableEq E] (X : Finset E) (e : E) : ℝ :=
  if e ∈ X then 1 else 0

private theorem compact_convex_with {E : Type} [Fintype E] [DecidableEq E] (P : Finset E → Prop)
    (horizon : Nat → Nat) (fits : ∀ s ≤ Fintype.card E+1, s ≤ horizon s)
    {x : E → ℝ} (mixed : x ∈ convexHull ℝ (indicator '' {X | P X})) :
    ∃ s, 0 < s ∧ s ≤ Fintype.card E+1 ∧ ∃ L : List (Finset E), L.length = horizon s ∧
      (∀ X ∈ L, P X) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 2*x e := by
  classical
  obtain ⟨I,finite,z,mass,hits,indep,positive,normal,mean⟩ :=
    eq_pos_convex_span_of_mem_convexHull mixed
  choose cut admissible maps using (fun i => hits (Set.mem_range_self i))
  let s := Fintype.card I
  have dimension : s ≤ Fintype.card E+1 := by
    have subspace := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_fintype_fun_eq_card] at subspace
    exact indep.card_le_finrank_succ.trans (Nat.add_le_add_right subspace 1)
  have nonempty : 0 < s := by
    by_contra! absent
    have empty : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero absent)
    simp at normal
  let index := (Fintype.equivFin I).symm
  let cuts (i : Fin s) := cut (index i)
  let weight (i : Fin s) := mass (index i)
  have massOne : ∑ i, weight i = 1 := (Equiv.sum_comp index mass).trans normal
  have nonnegative (i : Fin s) : 0 ≤ weight i := (positive (index i)).le
  let T := horizon s
  have enough : s ≤ T := fits s dimension
  have positiveT := nonempty.trans_le enough
  let expanded := allocated T cuts weight
  let L := expanded.take T
  have len : L.length = T := by
    rw [List.length_take,Nat.min_eq_left]
    exact allocated_length enough cuts weight massOne
  refine ⟨s,nonempty,dimension,L,len,?_,?_⟩
  · intro X hx
    obtain ⟨i,_,picked⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hx : X ∈ expanded)
    rw [(List.mem_replicate.mp picked).2]
    exact admissible (index i)
  · intro e
    let event (X : Finset E) := decide (e ∈ X)
    have meanAt : (∑ i : Fin s, weight i * (if event (cuts i) then 1 else 0)) = x e := by
      have same (i : Fin s) : weight i * (if event (cuts i) then 1 else 0) =
          mass (index i) * z (index i) e := by
        rw [← maps (index i)]
        simp [weight,event,cuts,indicator]
      simp only [same]
      rw [show (∑ i : Fin s, mass (index i) * z (index i) e) = ∑ i, mass i * z i e from
        Equiv.sum_comp index (fun i => mass i * z i e)]
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun mean e
    have fewer : L.countP event ≤ expanded.countP event := (List.take_prefix T expanded).countP_le
    have bounded := allocated_event (T := T) cuts weight nonnegative event
    change (L.countP event : ℝ)/(L.length : ℝ) ≤ _
    rw [len,div_le_iff₀ (Nat.cast_pos.mpr positiveT)]
    rw [meanAt] at bounded
    exact (Nat.cast_le.mpr fewer).trans (bounded.trans_eq (by ring))

theorem compact_convex {E : Type} [Fintype E] [DecidableEq E] (P : Finset E → Prop)
    {x : E → ℝ} (mixed : x ∈ convexHull ℝ (indicator '' {X | P X})) :
    ∃ L : List (Finset E), 0 < L.length ∧ L.length ≤ Fintype.card E+1 ∧
      (∀ X ∈ L, P X) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ 2*x e := by
  obtain ⟨s,positive,bounded,L,length,valid,law⟩ := compact_convex_with P id (fun _ _ => le_rfl) mixed
  exact ⟨L,length.symm ▸ positive,length.symm ▸ bounded,valid,law⟩

private theorem compact_law_with {A E : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (p : PMF A) (outcome : A → Finset E) (P : Finset E → Prop)
    (valid : ∀ a ∈ p.support, P (outcome a))
    (horizon : Nat → Nat) (fits : ∀ s ≤ Fintype.card E+1, s ≤ horizon s) :
    ∃ s, 0 < s ∧ s ≤ Fintype.card E+1 ∧ ∃ L : List (Finset E), L.length = horizon s ∧
      (∀ X ∈ L, P X) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(p.toOuterMeasure {a | e ∈ outcome a}).toReal := by
  classical
  let support := Finset.univ.filter (· ∈ p.support)
  let mass (a : A) := (p a).toReal
  let z (a : A) := indicator (outcome a)
  have zero (a : A) (absent : a ∉ support) : mass a = 0 := by
    have notSupported : a ∉ p.support := fun found => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ a,found⟩)
    change (p a).toReal = 0
    rw [(p.apply_eq_zero_iff _).mpr notSupported,ENNReal.toReal_zero]
  have normal : ∑ a ∈ support, mass a = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun a _ => zero a)]
    have total : ∑ a, p a = 1 := (tsum_fintype (f := p)).symm.trans p.tsum_coe
    simp only [mass,← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),total,ENNReal.toReal_one]
  let x : E → ℝ := ∑ a ∈ support, mass a • z a
  have mixed : x ∈ convexHull ℝ (indicator '' {X | P X}) :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ => ENNReal.toReal_nonneg) normal
      (fun a member => subset_convexHull ℝ _ ⟨outcome a,valid a (Finset.mem_filter.mp member).2,rfl⟩)
  obtain ⟨s,positive,bound,L,length,good,marginal⟩ := compact_convex_with P horizon fits mixed
  refine ⟨s,positive,bound,L,length,good,fun e => (marginal e).trans_eq ?_⟩
  congr 1
  simp only [x,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_subset (Finset.subset_univ _) (fun a _ absent => by rw [zero a absent,zero_mul]),
    PMF.toOuterMeasure_apply_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases picked : e ∈ outcome a <;> simp [mass,z,indicator,Set.indicator,picked]
  · intro a _
    by_cases picked : e ∈ outcome a <;> simp [Set.indicator,picked,p.apply_ne_top]

theorem compact_law {A E : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (p : PMF A) (outcome : A → Finset E) (P : Finset E → Prop)
    (valid : ∀ a ∈ p.support, P (outcome a)) :
    ∃ L : List (Finset E), 0 < L.length ∧ L.length ≤ Fintype.card E+1 ∧
      (∀ X ∈ L, P X) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(p.toOuterMeasure {a | e ∈ outcome a}).toReal := by
  obtain ⟨s,positive,bounded,L,length,good,law⟩ := compact_law_with p outcome P valid id (fun _ _ => le_rfl)
  exact ⟨L,length.symm ▸ positive,length.symm ▸ bounded,good,law⟩

/-- The same factor-two bound holds at any prescribed length at least one
more than the number of coordinates. -/
theorem compact_law_exact_length {A E : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (p : PMF A) (outcome : A → Finset E) (P : Finset E → Prop)
    (valid : ∀ a ∈ p.support, P (outcome a)) {T : Nat} (room : Fintype.card E+1 ≤ T) :
    ∃ L : List (Finset E), L.length = T ∧ (∀ X ∈ L, P X) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ)/(T : ℝ) ≤
        2*(p.toOuterMeasure {a | e ∈ outcome a}).toReal := by
  obtain ⟨_,_,_,L,length,good,law⟩ := compact_law_with p outcome P valid (fun _ => T)
    (fun _ bounded => bounded.trans room)
  exact ⟨L,length,good,fun e => by simpa only [length] using law e⟩

def positiveNonloopArcs {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    Finset (Fin n × Fin n) := by
  classical
  exact (graphEdges G).filter fun e => e.1 ≠ e.2 ∧ 0 < w e

private def restrictCut {E : Type} [DecidableEq E] (S X : Finset E) : Finset S :=
  Finset.univ.filter fun e : S => e.val ∈ X

private def liftCut {E : Type} (S : Finset E) (X : Finset S) : Finset E :=
  X.map ⟨Subtype.val,Subtype.val_injective⟩

private theorem mem_liftCut {E : Type} (S : Finset E) (X : Finset S) (e : S) :
    e.val ∈ liftCut S X ↔ e ∈ X :=
  Finset.mem_map' ⟨Subtype.val,Subtype.val_injective⟩

private theorem liftCut_subset {E : Type} (S : Finset E) (X : Finset S) : liftCut S X ⊆ S := by
  intro e found
  obtain ⟨picked,_,rfl⟩ := Finset.mem_map.mp found
  exact picked.property

/-- At the original weight budget, the exact marginal law has a uniform
counterpart with at most one more slot than positive nonloop arcs. -/
theorem edge_uniform_at_original_positive_nonloop_count {n : Nat}
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) :
    let W := totalEdgeWeight G w
    ∃ L : List (Finset (Fin n × Fin n)), 0 < L.length ∧
      L.length ≤ (positiveNonloopArcs G w).card+1 ∧
      (∀ X ∈ L, X ⊆ graphEdges G ∧ IsIntegralEdgeCut G X (edgeThresholdDemands G w)) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        2*(ExactFlowCutGap.efg n W : ℝ)*(w e : ℝ) := by
  classical
  let S := positiveNonloopArcs G w
  let lowered (X : Finset (Fin n × Fin n)) := restrictCut S X
  let P (X : Finset S) := liftCut S X ⊆ graphEdges G ∧
    IsIntegralEdgeCut G (liftCut S X) (edgeThresholdDemands G w)
  obtain ⟨p,supported,marginal⟩ := ExactFlowCutGap.edge_law G w
  have paid (X : Finset (Fin n × Fin n)) (inSupport : X ∈ p.support) (e : Fin n × Fin n)
      (inCut : e ∈ X) : 0 < w e := by
    have point : 0 < (p X).toReal := ENNReal.toReal_pos ((p.mem_support_iff X).mp inSupport) (p.apply_ne_top X)
    have mono : p.toOuterMeasure {X} ≤ p.toOuterMeasure {Y | e ∈ Y} :=
      p.toOuterMeasure.mono (by simpa using inCut)
    rw [p.toOuterMeasure_apply_singleton X] at mono
    have finite : p.toOuterMeasure {Y | e ∈ Y} ≠ ∞ := by
      rw [p.toOuterMeasure_apply]
      exact p.tsum_coe_indicator_ne_top _
    have necessary := point.trans_le ((ENNReal.toReal_mono finite mono).trans (marginal e))
    by_contra! missing
    rw [le_antisymm missing bot_le] at necessary
    simp at necessary
  have valid (X : Finset (Fin n × Fin n)) (inSupport : X ∈ p.support) : P (lowered X) := by
    obtain ⟨actual,cut⟩ := supported X inSupport
    refine ⟨(liftCut_subset S _).trans (Finset.filter_subset _ _),?_⟩
    intro s t needed path
    obtain ⟨e,onPath,inCut⟩ := cut s t needed path
    have inS : e ∈ S := Finset.mem_filter.mpr ⟨actual inCut,path.edge_ne onPath,paid X inSupport e inCut⟩
    refine ⟨e,onPath,(mem_liftCut S (lowered X) ⟨e,inS⟩).mpr ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inCut⟩
  obtain ⟨L,positive,short,good,law⟩ := compact_law p lowered P valid
  refine ⟨L.map (liftCut S),by simpa using positive,?_,?_,?_⟩
  · simpa only [List.length_map,Fintype.card_coe] using short
  · intro X occurs
    obtain ⟨Y,original,rfl⟩ := List.mem_map.mp occurs
    exact good Y original
  · intro e
    rw [List.length_map]
    by_cases inS : e ∈ S
    · let i : S := ⟨e,inS⟩
      have eventEq : {a | i ∈ lowered a} = {a | e ∈ a} := by
        ext X
        simp [lowered,restrictCut,i]
      have countEq : (L.map (liftCut S)).countP (fun X => decide (e ∈ X)) =
          L.countP (fun X => decide (i ∈ X)) := by
        rw [List.countP_map]
        congr 1
        funext X
        change decide (e ∈ liftCut S X) = decide (i ∈ X)
        have same : e ∈ liftCut S X ↔ i ∈ X := mem_liftCut S X i
        by_cases picked : i ∈ X
        · exact (decide_eq_true (same.mpr picked)).trans (decide_eq_true picked).symm
        · exact (decide_eq_false (picked ∘ same.mp)).trans (decide_eq_false picked).symm
      rw [countEq]
      have empirical := law i
      rw [eventEq] at empirical
      exact empirical.trans ((mul_le_mul_of_nonneg_left (marginal e) (by norm_num)).trans_eq (by ring))
    · have never (X : Finset S) : e ∉ liftCut S X := fun hit => inS (liftCut_subset S X hit)
      simp only [List.countP_map,Function.comp_def,never,decide_false,List.countP_false,
        Function.const_apply,Nat.cast_zero,zero_div]
      positivity

end
end DirectedFlowCutGap.ShortUniformMarginal
