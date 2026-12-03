import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.MeasuredDirectDemandClosure
import DirectedFlowCutGap.TwoSidedGroupedDistanceCover

/-! A nonnegative integer price certificate can rule out factor one by
checking only a free cut and one extension for each unit-price edge. -/
namespace DirectedFlowCutGap.FactorTwoPriceCertificate

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open DirectDemandWire (mask)

abbrev Edge (n : Nat) := Fin n × Fin n

private def free {n : Nat} (price : Edge n → Nat) : Finset (Edge n) :=
  Finset.univ.filter fun e => price e = 0

private def acceptedCut {n : Nat} (A : Adjacency n) (w : Weights n) (cut : Finset (Edge n)) : Bool :=
  (MeasuredDirectDemandClosure.packedChecks A (RationalEdgeThresholds.demands A w) (mask cut)).1

private theorem acceptedCut_spec {n : Nat} (A : Adjacency n) (w : Weights n) (cut : Finset (Edge n)) :
    acceptedCut A w cut = true ↔ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  rw [acceptedCut,MeasuredDirectDemandClosure.packedChecks_value,MeasuredDirectDemandClosure.checks_value]
  have same : {e | e ∈ RationalEdgeThresholds.demands A w} = edgeThresholdDemands (graph A) (weights w) := by
    ext e
    exact RationalEdgeThresholds.demands_iff A w e
  rw [same]

/-- If cutting all zero-price edges is insufficient, also rule out each
possible sole unit-price edge without enumerating larger cuts. -/
def twoCuts {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat) : Bool :=
  let base := free price
  !acceptedCut A w base &&
    (List.finRange n).all (fun u => (List.finRange n).all fun v =>
      !(price (u,v) == 1) || !acceptedCut A w (insert (u,v) base))

private theorem extend {n : Nat} {A : Adjacency n} {w : Weights n} {X Y : Finset (Edge n)}
    (cut : IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)))
    (inside : X ⊆ Y) : IsIntegralEdgeCut (graph A) Y (edgeThresholdDemands (graph A) (weights w)) := by
  intro s t d path
  obtain ⟨e,listed,chosen⟩ := cut s t d path
  exact ⟨e,listed,inside chosen⟩

theorem cut_price_two {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    (certified : twoCuts A w price = true) {X : Finset (Edge n)}
    (actual : X ⊆ graphEdges (graph A))
    (cut : IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) :
    2 ≤ edgeCutCost (graph A) (fun e => (price e : ℝ≥0)) X := by
  have outline :
      acceptedCut A w (free price) = false ∧
      ∀ u v : Fin n, price (u,v) ≠ 1 ∨ acceptedCut A w (insert (u,v) (free price)) = false := by
    simpa only [twoCuts,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
      List.mem_finRange,forall_const,Bool.or_eq_true,beq_eq_false_iff_ne] using certified
  by_contra h
  rw [edgeCutCost_eq_sum_of_subset (graph A) (fun e => (price e : ℝ≥0)) actual] at h
  have small : (∑ e ∈ X, price e) ≤ 1 := by
    have sumCast : ((∑ e ∈ X, price e : Nat) : ℝ≥0) = ∑ e ∈ X, (price e : ℝ≥0) := by norm_cast
    rw [← sumCast] at h
    have below : (∑ e ∈ X, price e) < 2 := by exact_mod_cast (lt_of_not_ge h)
    omega
  by_cases absent : ∀ e ∈ X, price e = 0
  · have base : X ⊆ free price := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent e he⟩
    have ok := (acceptedCut_spec A w (free price)).mpr (extend cut base)
    rw [outline.1] at ok
    contradiction
  · push Not at absent
    obtain ⟨e,inside,positive⟩ := absent
    have bound : price e ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) inside).trans small
    have unit : price e = 1 := by omega
    have sup : X ⊆ insert e (free price) := by
      intro g hg
      by_cases same : g=e
      · exact Finset.mem_insert.mpr (Or.inl same)
      · have apart : ({e,g} : Finset (Edge n)) ⊆ X := by simp [Finset.insert_subset_iff,inside,hg]
        have bound : (∑ a ∈ ({e,g} : Finset (Edge n)), price a) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg apart (fun _ _ _ => Nat.zero_le _)).trans small
        have zero : price g = 0 := by
          simp [Finset.sum_insert,Ne.symm same,unit] at bound
          omega
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩)
    have excluded := (outline.2 e.1 e.2).resolve_left (by change ¬price e ≠ 1; exact fun ne => ne unit)
    have valid := (acceptedCut_spec A w (insert e (free price))).mpr (extend cut sup)
    rw [excluded] at valid
    contradiction

/-- The comparison uses exact rational input weights on the actual arcs. -/
def cheapFractional {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat) : Bool :=
  decide ((∑ e ∈ (Finset.univ : Finset (Edge n)).filter (fun e : Edge n => A[e.1.val][e.2.val] = true),
    ((price e : ℚ≥0) * (BinaryRational.decode w[e.1.val][e.2.val]).value)) < 2)

theorem certificate_lower {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    (comparator : cheapFractional A w price = true) (integer : twoCuts A w price = true) :
    2 ≤ RationalInstanceEdgeFactor.least A w := by
  have actual : (Finset.univ : Finset (Edge n)).filter (fun e : Edge n => A[e.1.val][e.2.val] = true) =
      graphEdges (graph A) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_graphEdges]
    rfl
  unfold cheapFractional at comparator
  simp only [decide_eq_true_eq,actual] at comparator
  let c : Edge n → ℝ≥0 := fun e => price e
  have priceBound : weightedEdgeCost (graph A) c (weights w) < 2 := by
    have cast := (NNRat.cast_lt (K := ℝ≥0)).mpr comparator
    simpa only [NNRat.cast_sum,NNRat.cast_mul,NNRat.cast_natCast,NNRat.cast_ofNat,
      weightedEdgeCost,RationalEdgeThresholds.weights,RationalEdgeThresholds.cost,c,
      BinaryFractionalWalkOracle.decodeCost,Prod.eta] using cast
  obtain ⟨X,arcs,cut,upper⟩ := (RationalInstanceEdgeFactor.least_valid A w).round c
  have lower := cut_price_two A w price integer arcs cut
  by_contra! fail
  have smaller : (RationalInstanceEdgeFactor.least A w : ℝ) ≤ 1 := by exact_mod_cast (show RationalInstanceEdgeFactor.least A w ≤ 1 by omega)
  have paid := mul_le_mul_of_nonneg_right smaller (weightedEdgeCost (graph A) c (weights w)).coe_nonneg
  rw [one_mul] at paid
  have before : (weightedEdgeCost (graph A) c (weights w) : ℝ) < 2 := by exact_mod_cast priceBound
  have impossible := (upper.trans paid).trans_lt before
  exact (not_lt_of_ge (by exact_mod_cast lower : (2 : ℝ) ≤ (edgeCutCost (graph A) c X : ℝ))) impossible

private def certifies {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat) : Bool :=
  cheapFractional A w price && twoCuts A w price

private theorem certifies_value {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    (accepted : certifies A w price = true) : 2 ≤ RationalInstanceEdgeFactor.least A w := by
  rw [certifies,Bool.and_eq_true] at accepted
  exact certificate_lower A w price accepted.1 accepted.2

private def doubleAt {n : Nat} (favored e : Edge n) : Nat := if favored = e then 2 else 1

/-- Try unit prices and each choice of one double-priced actual arc. -/
def automatic {n : Nat} (A : Adjacency n) (w : Weights n) : Bool :=
  certifies A w (fun _ => 1) ||
    (List.finRange n).any fun u => (List.finRange n).any fun v =>
      A[u.val][v.val] && certifies A w (doubleAt (u,v))

theorem automatic_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (checked : automatic A w = true) : 2 ≤ RationalInstanceEdgeFactor.least A w := by
  rw [automatic,Bool.or_eq_true] at checked
  rcases checked with first | rest
  · exact certifies_value A w _ first
  · obtain ⟨u,_,someV⟩ := List.any_eq_true.mp rest
    obtain ⟨v,_,found⟩ := List.any_eq_true.mp someV
    rw [Bool.and_eq_true] at found
    exact certifies_value A w _ found.2

/-- Exact factor two when the automatic lower certificate and grouped upper
bound meet. A declined certificate leaves the instance factor unresolved. -/
def exactFactorTwo {n : Nat} (A : Adjacency n) (w : Weights n) : Option Nat :=
  if decide (TwoSidedGroupedDistanceCover.bestAllowance A w ≤ 2) && automatic A w then
    some 2
  else none

theorem exactFactorTwo_value {n : Nat} (A : Adjacency n) (w : Weights n) {factor : Nat}
    (returned : exactFactorTwo A w = some factor) : factor = RationalInstanceEdgeFactor.least A w := by
  unfold exactFactorTwo at returned
  split at returned
  · rename_i taken
    obtain rfl := Option.some.inj returned
    rw [Bool.and_eq_true] at taken
    obtain ⟨top,checked⟩ := taken
    exact le_antisymm (automatic_value A w checked)
      ((TwoSidedGroupedDistanceCover.least_le_bestAllowance A w).trans (of_decide_eq_true top))
  · contradiction

/-- Use the grouped zero-or-one check and the factor-two certificate before
falling back to the existing exact positive-support search. -/
def least {n : Nat} (A : Adjacency n) (w : Weights n) : Nat :=
  match TwoSidedGroupedDistanceCover.exactFactor A w with
  | some factor => factor
  | none =>
    match exactFactorTwo A w with
    | some factor => factor
    | none => RationalInstanceEdgeFactor.leastSupported A w

theorem least_eq {n : Nat} (A : Adjacency n) (w : Weights n) :
    least A w = RationalInstanceEdgeFactor.least A w := by
  unfold least
  split
  · rename_i found
    exact TwoSidedGroupedDistanceCover.exactFactor_value A w found
  · split
    · rename_i found
      exact exactFactorTwo_value A w found
    · exact RationalInstanceEdgeFactor.leastSupported_eq A w

end DirectedFlowCutGap.FactorTwoPriceCertificate
