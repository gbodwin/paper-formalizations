import DirectedFlowCutGap.GroupedEdgeFairTape
import DirectedFlowCutGap.RationalComputedPotential
import DirectedFlowCutGap.FactorTwoPriceCertificate

/-! Compute the smallest integer allowance for the emitted uniform family
by counting actual occurrences, including repeated rows. -/
namespace DirectedFlowCutGap.ActualGroupedMarginal

open scoped BigOperators NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalComputedPotential (period period_positive scaled scaled_value)
open TwoSidedGroupedDistanceCover (family family_spec)

variable {n : Nat}

private def occurrences (cuts : List (Finset (Fin n × Fin n))) (e : Fin n × Fin n) : Nat :=
  cuts.countP fun cut => decide (e ∈ cut)

def allowance (A : Adjacency n) (w : Weights n) : Nat :=
  let cuts := family A w
  let H := period w
  (Finset.univ : Finset (Fin n × Fin n)).sup fun e =>
    if A[e.1.val][e.2.val] then (H*occurrences cuts e) ⌈/⌉ (cuts.length*scaled w e)
    else 0

private theorem empty_mass (A : Adjacency n) (w : Weights n) (e : Fin n × Fin n)
    (actual : e ∈ graphEdges (graph A)) (zeroWeight : scaled w e = 0) :
    occurrences (family A w) e = 0 := by
  have h := scaled_value w e
  rw [zeroWeight,Nat.cast_zero] at h
  have positive : 0 < (period w : ℝ≥0) := by exact_mod_cast period_positive w
  have zero := (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt positive)
  have cap := (family_spec A w).2.2.2 e actual
  simpa only [zero,mul_zero,nonpos_iff_eq_zero,Nat.cast_eq_zero,occurrences] using cap

private theorem works_iff (A : Adjacency n) (w : Weights n) (b : Nat) : allowance A w ≤ b ↔
    ∀ e ∈ graphEdges (graph A), period w*occurrences (family A w) e ≤
      b*((family A w).length*scaled w e) := by
  let cuts := family A w
  let H := period w
  have positive := (family_spec A w).1
  have ratio (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
      (H*occurrences cuts e) ⌈/⌉ (cuts.length*scaled w e) ≤ b ↔
      H*occurrences cuts e ≤ b*(cuts.length*scaled w e) := by
    by_cases zero : scaled w e = 0
    · simp [zero,empty_mass A w e actual zero,cuts]
    · rw [ceilDiv_le_iff_le_mul (Nat.mul_pos positive (Nat.pos_of_ne_zero zero)),mul_comm b]
  unfold allowance
  dsimp only
  rw [Finset.sup_le_iff]
  constructor
  · intro bound e actual
    have edge : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp actual
    exact (ratio e actual).mp (by simpa only [edge,ite_true] using bound e (Finset.mem_univ e))
  · intro bound e _
    cases edge : A[e.1.val][e.2.val] with
    | false => simp
    | true =>
      have actual : e ∈ graphEdges (graph A) := (mem_graphEdges _ _).mpr edge
      simpa only [edge,ite_true] using (ratio e actual).mpr (bound e actual)

theorem allowance_iff (A : Adjacency n) (w : Weights n) (b : Nat) : allowance A w ≤ b ↔
    ∀ e ∈ graphEdges (graph A), (occurrences (family A w) e : ℝ≥0) ≤
      (family A w).length*(b : ℝ≥0)*weights w e := by
  rw [works_iff]
  have positive : 0 < (period w : ℝ≥0) := by exact_mod_cast period_positive w
  have edge (e : Fin n × Fin n) :
      period w*occurrences (family A w) e ≤ b*((family A w).length*scaled w e) ↔
      (occurrences (family A w) e : ℝ≥0) ≤ (family A w).length*(b : ℝ≥0)*weights w e := by
    rw [← mul_le_mul_iff_of_pos_left positive]
    conv_rhs => rw [show (period w : ℝ≥0)*((family A w).length*(b : ℝ≥0)*weights w e) =
          (b : ℝ≥0)*((family A w).length*((period w : ℝ≥0)*weights w e)) by ring, ← scaled_value w e]
    exact_mod_cast Iff.rfl
  simp only [edge]

private theorem count_cost (actual : Finset (Fin n × Fin n)) (price : Fin n × Fin n → ℝ≥0)
    (cuts : List (Finset (Fin n × Fin n))) :
    (cuts.map (fun cut => ∑ e ∈ actual, if e ∈ cut then price e else 0)).sum =
      ∑ e ∈ actual, ((occurrences cuts e : Nat) : ℝ≥0)*price e := by
  induction cuts with
  | nil => simp [occurrences]
  | cons cut rest ih =>
    rw [List.map_cons,List.sum_cons,ih,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases picked : e ∈ cut <;> simp [occurrences,picked,Nat.cast_add,add_mul,add_comm]

theorem factor_of_allowance (A : Adjacency n) (w : Weights n) {b : Nat} (bound : allowance A w ≤ b) :
    HasEdgeRoundingFactor (graph A) (weights w) (b : ℝ) := by
  classical
  let cuts := family A w
  let G := graph A
  have nonempty : 0 < cuts.length := (family_spec A w).1
  have valid (i : Fin cuts.length) := (family_spec A w).2.2.1 (cuts.get i) (List.get_mem cuts i)
  refine ⟨Nat.cast_nonneg _, fun price => ?_⟩
  have prices : (∑ i : Fin cuts.length, edgeCutCost G price (cuts.get i)) ≤
      (cuts.length : ℝ≥0)*((b : ℝ≥0)*weightedEdgeCost G price (weights w)) := by
    calc
      _ = ∑ i : Fin cuts.length, ∑ e ∈ graphEdges G, if e ∈ cuts.get i then price e else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have subset := (valid i).1
        rw [edgeCutCost_eq_sum_of_subset G price subset,← Finset.sum_filter]
        rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subset]
      _ = (cuts.map (fun cut => ∑ e ∈ graphEdges G, if e ∈ cut then price e else 0)).sum := by
        rw [← List.sum_ofFn]
        exact congrArg List.sum (List.ofFn_getElem_eq_map cuts
          (fun cut => ∑ e ∈ graphEdges G, if e ∈ cut then price e else 0))
      _ = ∑ e ∈ graphEdges G, (occurrences cuts e : ℝ≥0)*price e :=
        count_cost _ price cuts
      _ ≤ ∑ e ∈ graphEdges G, ((cuts.length : ℝ≥0)*(b : ℝ≥0)*weights w e)*price e := by
        apply Finset.sum_le_sum
        intro e actual
        exact mul_le_mul_of_nonneg_right ((allowance_iff A w b).mp bound e actual) bot_le
      _ = _ := by
        unfold weightedEdgeCost
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
  have winner : ∃ i : Fin cuts.length, edgeCutCost G price (cuts.get i) ≤
      (b : ℝ≥0)*weightedEdgeCost G price (weights w) := by
    by_contra! positiveCosts
    have active : (Finset.univ : Finset (Fin cuts.length)).Nonempty :=
      ⟨⟨0,nonempty⟩,Finset.mem_univ _⟩
    have tooLarge := Finset.sum_lt_sum_of_nonempty active (fun i _ => positiveCosts i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tooLarge
    exact (not_lt_of_ge prices) tooLarge
  obtain ⟨i,cheap⟩ := winner
  exact ⟨cuts.get i,(valid i).1,(valid i).2,by exact_mod_cast cheap⟩

def exactSmall (A : Adjacency n) (w : Weights n) : Option Nat :=
  let b := allowance A w
  if b ≤ 1 then some (if DistancePotentialCover.Grouped.groupCount A w = 0 then 0 else 1)
  else if decide (b ≤ 2) && FactorTwoPriceCertificate.automatic A w then some 2
  else none

theorem exactSmall_value (A : Adjacency n) (w : Weights n) {k : Nat}
    (found : exactSmall A w = some k) : k = RationalInstanceEdgeFactor.least A w := by
  unfold exactSmall at found
  dsimp only at found
  split at found
  · rename_i small
    obtain rfl := Option.some.inj found
    have upper := RationalInstanceEdgeFactor.least_le_of_factor A w 1 (factor_of_allowance A w small)
    by_cases absent : DistancePotentialCover.Grouped.groupCount A w = 0
    · simp [absent,(DistancePotentialCover.Grouped.groupCount_zero_iff A w).mp absent]
    · rw [ite_eq_right absent]
      have positive := mt (DistancePotentialCover.Grouped.groupCount_zero_iff A w).mpr absent
      omega
  · split at found
    · rename_i checked
      obtain rfl := Option.some.inj found
      rw [Bool.and_eq_true] at checked
      obtain ⟨cap,lower⟩ := checked
      exact le_antisymm (FactorTwoPriceCertificate.automatic_value A w lower)
        (RationalInstanceEdgeFactor.least_le_of_factor A w 2 (factor_of_allowance A w (of_decide_eq_true cap)))
    · cases found

def least (A : Adjacency n) (w : Weights n) : Nat :=
  match exactSmall A w with
  | some k => k
  | none => FactorTwoPriceCertificate.least A w

theorem least_eq (A : Adjacency n) (w : Weights n) : least A w = RationalInstanceEdgeFactor.least A w := by
  unfold least
  split
  · rename_i found
    exact exactSmall_value A w found
  · exact FactorTwoPriceCertificate.least_eq A w

theorem draw_law_original_factor (A : Adjacency n) (w : Weights n) (trials : Nat)
    (fits : allowance A w ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    let cuts := family A w
    let q := trials*FairBitWords.width cuts.length
    let p := (EncodedSolverBits.fairTape q).map
      (fun tape => (((GroupedEdgeFairTape.draw A w trials tape).1.map (fun r => r.1.1)).join))
    p none = BoundedBitRejection.law cuts.length trials none ∧
      ∀ e ∈ graphEdges (graph A), FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * weights w e := by
  apply GroupedEdgeFairTape.draw_law_from_marginal
  intro e actual
  have nonempty : (0 : ℝ) < (family A w).length := by exact_mod_cast (family_spec A w).1
  apply (div_le_iff₀ nonempty).mpr
  let k := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
  have raw := (allowance_iff A w k).mp fits e actual
  have cast : (occurrences (family A w) e : ℝ) ≤ (family A w).length*(k : ℝ)*weights w e := by
    exact_mod_cast raw
  exact cast.trans_eq (by ring)

end DirectedFlowCutGap.ActualGroupedMarginal
