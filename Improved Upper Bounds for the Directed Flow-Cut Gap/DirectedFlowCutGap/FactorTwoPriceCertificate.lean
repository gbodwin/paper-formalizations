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

private def acceptedCutWithDemands {n : Nat} (A : Adjacency n) (demands : List (Edge n))
    (cut : Finset (Edge n)) : Bool :=
  (MeasuredDirectDemandClosure.packedChecks A demands (mask cut)).1

private def acceptedCut {n : Nat} (A : Adjacency n) (w : Weights n) (cut : Finset (Edge n)) : Bool :=
  acceptedCutWithDemands A (RationalEdgeThresholds.demands A w) cut

private theorem acceptedCut_spec {n : Nat} (A : Adjacency n) (w : Weights n) (cut : Finset (Edge n)) :
    acceptedCut A w cut = true ↔ IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  rw [acceptedCut,acceptedCutWithDemands,MeasuredDirectDemandClosure.packedChecks_value,MeasuredDirectDemandClosure.checks_value]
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

private def fractionalCost {n : Nat} (A : Adjacency n) (w : Weights n)
    (price : Edge n → Nat) : ℚ≥0 :=
  ∑ e ∈ (Finset.univ : Finset (Edge n)).filter (fun e : Edge n => A[e.1.val][e.2.val] = true),
    (price e : ℚ≥0) * (BinaryRational.decode w[e.1.val][e.2.val]).value

private theorem fractionalCost_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (price : Edge n → Nat) :
    (fractionalCost A w price : ℝ≥0) = weightedEdgeCost (graph A) (fun e => price e) (weights w) := by
  have actual : (Finset.univ : Finset (Edge n)).filter (fun e : Edge n => A[e.1.val][e.2.val] = true) =
      graphEdges (graph A) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_graphEdges]
    rfl
  simp only [fractionalCost,actual,NNRat.cast_sum,NNRat.cast_mul,NNRat.cast_natCast,
    weightedEdgeCost,RationalEdgeThresholds.weights,RationalEdgeThresholds.cost,
    BinaryFractionalWalkOracle.decodeCost]

/-- The comparison uses exact rational input weights on the actual arcs. -/
def cheapFractional {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat) : Bool :=
  decide (fractionalCost A w price < 2)

theorem certificate_lower {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    (comparator : cheapFractional A w price = true) (integer : twoCuts A w price = true) :
    2 ≤ RationalInstanceEdgeFactor.least A w := by
  let c : Edge n → ℝ≥0 := fun e => price e
  have priceBound : weightedEdgeCost (graph A) c (weights w) < 2 := by
    have priceSmall : fractionalCost A w price < 2 := of_decide_eq_true comparator
    rw [show weightedEdgeCost (graph A) c (weights w) = (fractionalCost A w price : ℝ≥0)
      from (fractionalCost_value A w price).symm]
    exact_mod_cast priceSmall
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

/-- Smaller finite candidates suffice when the lower certificate has a
small integer price budget. Zero-price edges can be included freely. -/
private def positiveArcs {n : Nat} (A : Adjacency n) (price : Edge n → Nat) : Finset (Edge n) :=
  Finset.univ.filter fun e => A[e.1.val][e.2.val] = true ∧ 0 < price e

private def budgetCandidates {n : Nat} (A : Adjacency n) (price : Edge n → Nat) (cap : Nat) :
    Finset (Finset (Edge n)) :=
  (Finset.range (min cap (positiveArcs A price).card+1)).biUnion fun k =>
    (positiveArcs A price).powersetCard k

/-- Check every extension of the free cut by a positive-price arc set of
cost at most `cap`. The number of candidate closure queries is bounded by
`candidate_count`, independently of the number of free arcs. -/
def rulesOutBudget {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    (cap : Nat) : Bool :=
  let demands := RationalEdgeThresholds.demands A w
  let base := free price
  let candidates := budgetCandidates A price cap
  let ruledOut := fun extension : Finset (Edge n) =>
    if (∑ e ∈ extension, price e) ≤ cap then
      !acceptedCutWithDemands A demands (extension ∪ base)
    else true
  letI : Decidable (∀ extension ∈ candidates, ruledOut extension = true) :=
    Finset.decidableDforallFinset
  decide (∀ extension ∈ candidates, ruledOut extension = true)

theorem candidate_count {n : Nat} (A : Adjacency n) (price : Edge n → Nat) (cap : Nat) :
    (budgetCandidates A price cap).card ≤
      ∑ k ∈ Finset.range (min cap (positiveArcs A price).card+1),
        Nat.choose (positiveArcs A price).card k := by
  simpa only [budgetCandidates,Finset.card_powersetCard] using
    (Finset.card_biUnion_le (s := Finset.range (min cap (positiveArcs A price).card+1))
      (t := fun k => (positiveArcs A price).powersetCard k))

/-- For a fixed price cap this bound is polynomial in the graph size. -/
theorem candidate_count_polynomial {n : Nat} (A : Adjacency n) (price : Edge n → Nat) (cap : Nat) :
    (budgetCandidates A price cap).card ≤ (cap+1)*(n*n+1)^cap := by
  let m := (positiveArcs A price).card
  have arcs : m ≤ n*n := by
    have all : m ≤ (Finset.univ : Finset (Edge n)).card := Finset.card_le_card (Finset.subset_univ _)
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using all
  have point (k : Nat) (listed : k ∈ Finset.range (min cap m+1)) :
      Nat.choose m k ≤ (n*n+1)^cap := by
    have exponent : k ≤ cap :=
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp listed)).trans (min_le_left _ _)
    exact (Nat.choose_le_pow m k).trans ((Nat.pow_le_pow_left (arcs.trans (Nat.le_succ _)) k).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) exponent))
  calc
    _ ≤ ∑ k ∈ Finset.range (min cap m+1), Nat.choose m k := candidate_count A price cap
    _ ≤ ∑ _k ∈ Finset.range (min cap m+1), (n*n+1)^cap := Finset.sum_le_sum point
    _ = (min cap m+1)*(n*n+1)^cap := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_left cap m) 1)

theorem cut_price_gt_budget {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    {cap : Nat} (certified : rulesOutBudget A w price cap = true) {X : Finset (Edge n)}
    (actual : X ⊆ graphEdges (graph A))
    (cut : IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) :
    (cap+1 : ℝ≥0) ≤ edgeCutCost (graph A) (fun e => (price e : ℝ≥0)) X := by
  by_contra failed
  rw [edgeCutCost_eq_sum_of_subset (graph A) (fun e => (price e : ℝ≥0)) actual] at failed
  have cast : ((∑ e ∈ X, price e : Nat) : ℝ≥0) = ∑ e ∈ X, (price e : ℝ≥0) := by norm_cast
  rw [← cast] at failed
  have affordable : (∑ e ∈ X, price e) ≤ cap := by
    have below : (∑ e ∈ X, price e) < cap+1 := by exact_mod_cast lt_of_not_ge failed
    omega
  let paid := X.filter fun e => 0 < price e
  have included : paid ⊆ positiveArcs A price := by
    intro e he
    obtain ⟨inCut,positive⟩ := Finset.mem_filter.mp he
    have edge : A[e.1.val][e.2.val] = true := ((mem_graphEdges (graph A) e).mp (actual inCut))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,edge,positive⟩
  have charge : (∑ e ∈ paid, price e) ≤ cap :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans affordable
  have size : paid.card ≤ cap := by
    calc
      paid.card = ∑ _e ∈ paid, (1 : Nat) := by simp
      _ ≤ ∑ e ∈ paid, price e := Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2
      _ ≤ cap := charge
  have listed : paid ∈ budgetCandidates A price cap := by
    unfold budgetCandidates
    have fits := le_min size (Finset.card_le_card included)
    exact Finset.mem_biUnion.mpr ⟨paid.card,Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨included,rfl⟩⟩
  unfold rulesOutBudget at certified
  dsimp only at certified
  have tested := (@of_decide_eq_true _
    (Finset.decidableDforallFinset (s := budgetCandidates A price cap)) certified) paid listed
  simp only [ite_eq_left charge,Bool.not_eq_true'] at tested
  change acceptedCut A w (paid ∪ free price) = false at tested
  have extension : X ⊆ paid ∪ free price := by
    intro e he
    by_cases positive : 0 < price e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,positive⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e,by omega⟩)
  have accepted := (acceptedCut_spec A w (paid ∪ free price)).mpr (extend cut extension)
  rw [tested] at accepted
  contradiction

theorem budget_certificate_lower {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    {factor cap : Nat} (positive : 0 < factor)
    (cheap : ((factor-1 : Nat) : ℚ≥0)*fractionalCost A w price < (cap+1 : ℚ≥0))
    (cuts : rulesOutBudget A w price cap = true) : factor ≤ RationalInstanceEdgeFactor.least A w := by
  let c : Edge n → ℝ≥0 := fun e => price e
  have bound : ((factor-1 : Nat) : ℝ≥0)*weightedEdgeCost (graph A) c (weights w) < (cap+1 : ℝ≥0) := by
    simpa only [NNRat.cast_mul,NNRat.cast_natCast,NNRat.cast_add,NNRat.cast_one,fractionalCost_value,c]
      using (NNRat.cast_lt (K := ℝ≥0)).mpr cheap
  obtain ⟨X,actual,cut,upper⟩ := (RationalInstanceEdgeFactor.least_valid A w).round c
  have lower := cut_price_gt_budget A w price cuts actual cut
  by_contra failure
  have smaller : RationalInstanceEdgeFactor.least A w ≤ factor-1 := by omega
  have paid := mul_le_mul_of_nonneg_right (show (RationalInstanceEdgeFactor.least A w : ℝ) ≤
      ((factor-1 : Nat) : ℝ) by exact_mod_cast smaller) (weightedEdgeCost (graph A) c (weights w)).coe_nonneg
  have strict : ((factor-1 : Nat) : ℝ)*(weightedEdgeCost (graph A) c (weights w) : ℝ) < (cap+1 : ℝ) := by
    exact_mod_cast bound
  exact (not_lt_of_ge (by exact_mod_cast lower : (cap+1 : ℝ) ≤ (edgeCutCost (graph A) c X : ℝ)))
    ((upper.trans paid).trans_lt strict)

/-- Certify an exact instance factor from a proposed integer price vector
and cap. The grouped upper bound and cut lower bound must both pass. -/
def exactWithBudget {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    (factor cap : Nat) : Option Nat :=
  if 0 < factor ∧ TwoSidedGroupedDistanceCover.bestAllowance A w ≤ factor ∧
      ((factor-1 : Nat) : ℚ≥0)*fractionalCost A w price < (cap+1 : ℚ≥0) then
    if rulesOutBudget A w price cap then some factor else none
  else none

theorem exactWithBudget_value {n : Nat} (A : Adjacency n) (w : Weights n) (price : Edge n → Nat)
    {factor cap value : Nat} (seen : exactWithBudget A w price factor cap = some value) :
    value = RationalInstanceEdgeFactor.least A w := by
  unfold exactWithBudget at seen
  split at seen
  · rename_i bounds
    split at seen
    · rename_i cuts
      obtain rfl := Option.some.inj seen
      exact le_antisymm (budget_certificate_lower A w price bounds.1 bounds.2.2 cuts)
        ((TwoSidedGroupedDistanceCover.least_le_bestAllowance A w).trans bounds.2.1)
    · contradiction
  · contradiction

end DirectedFlowCutGap.FactorTwoPriceCertificate
