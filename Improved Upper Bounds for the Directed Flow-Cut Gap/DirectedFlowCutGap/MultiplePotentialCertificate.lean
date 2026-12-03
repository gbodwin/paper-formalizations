import DirectedFlowCutGap.MultiplePotentialBands

/-! Check a supplied list of common-period potentials against the
original rational graph. The checker compares positive arc increments
with a supplied marginal allowance and checks reachability for any
original demand lacking a separating potential. -/
namespace DirectedFlowCutGap.MultiplePotentialBands

open scoped BigOperators NNReal NNRat
open BinaryArithmetic
open BinaryFractionalWalkOracle (graph)
open RationalEdgeThresholds (Weights weights)
variable {n k period loss : Nat}

private def missing (A : Vector (Vector Bool n) n) (w : Weights n)
    (P : Fin k → Fin n → Nat) (period : Nat) : List (Fin n × Fin n) :=
  (RationalEdgeThresholds.demands A w).filter fun (s,t) =>
    !(List.finRange k).any (fun j => decide (P j s+period ≤ P j t))

private theorem missing_mem {A : Vector (Vector Bool n) n} {w : Weights n}
    (P : Fin k → Fin n → Nat) (period : Nat) (s t : Fin n) :
    (s,t) ∈ missing A w P period ↔
      (s,t) ∈ edgeThresholdDemands (graph A) (weights w) ∧ ¬∃ j, P j s+period ≤ P j t := by
  simp only [missing,List.mem_filter,RationalEdgeThresholds.demands_iff,Bool.not_eq_true',
    List.any_eq_false,List.mem_finRange,forall_const,decide_eq_true_eq,not_exists]

private def edgePaid (A : Vector (Vector Bool n) n) (w : Weights n)
    (P : Fin k → Fin n → Nat) (period loss : Nat) (e : Fin n × Fin n) : Bool :=
  !A[e.1.val][e.2.val] ||
    decide (2*(∑ j : Fin k, (P j e.2-P j e.1))*value w[e.1.val][e.2.val].den ≤
      period*loss*value w[e.1.val][e.2.val].num)

private def checked (A : Vector (Vector Bool n) n) (w : Weights n)
    (P : Fin k → Fin n → Nat) (period loss : Nat) : Bool :=
  decide (0 < period) &&
    ((List.finRange n).all (fun u => (List.finRange n).all fun v => edgePaid A w P period loss (u,v))) &&
    (MeasuredDirectDemandClosure.packedChecks A (missing A w P period) (DirectDemandWire.mask ∅)).1

def checkedFamily (A : Vector (Vector Bool n) n) (w : Weights n)
    (P : Fin k → Fin n → Nat) (period loss : Nat) : Option (List (Finset (Fin n × Fin n))) :=
  if checked A w P period loss then some (family A P period) else none

private theorem checked_spec {A : Vector (Vector Bool n) n} {w : Weights n}
    {P : Fin k → Fin n → Nat} (accepted : checked A w P period loss = true) :
    0 < period ∧
      (∀ e ∈ graphEdges (graph A),
        2*((∑ j : Fin k, (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤ (period : ℝ≥0)*(loss : ℝ≥0)*weights w e) ∧
      (∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
        Nonempty (SimplePath (graph A) s t) → ∃ j, P j s+period ≤ P j t) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at accepted
  refine ⟨accepted.1.1,?_,?_⟩
  · intro e actual
    have listed : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp actual
    have cross := accepted.1.2 e.1 (List.mem_finRange _) e.2 (List.mem_finRange _)
    simp only [edgePaid,listed,Bool.not_true,Bool.false_or,decide_eq_true_eq] at cross
    let f := w[e.1.val][e.2.val]
    have pos : (0 : ℝ≥0) < value f.den := by exact_mod_cast f.den_pos
    change 2*((∑ j : Fin k, (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤
      (period : ℝ≥0)*(loss : ℝ≥0)*((((value f.num : ℚ≥0)/value f.den) : ℚ≥0) : ℝ≥0)
    rw [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_natCast,← mul_div_assoc,le_div_iff₀ pos]
    exact_mod_cast cross
  · intro s t far ⟨path⟩
    by_contra absent
    have missingPair := (missing_mem P period s t).mpr ⟨far,absent⟩
    have checks := accepted.2
    rw [MeasuredDirectDemandClosure.packedChecks_value,MeasuredDirectDemandClosure.checks_value] at checks
    obtain ⟨e,_,impossible⟩ := checks s t missingPair path
    exact Finset.notMem_empty e impossible

/-- A passing factor-two list certificate implies an ideal factor-one law.
Only the empty cut test is needed to distinguish exact factors zero and one. -/
def checkedExactFactor (A : Vector (Vector Bool n) n) (w : Weights n)
    (P : Fin k → Fin n → Nat) (period : Nat) : Option Nat :=
  if checked A w P period 2 then
    some (if RationalInstanceEdgeFactor.emptyCutAccepted A w then 0 else 1)
  else none

theorem checkedExactFactor_value {A : Vector (Vector Bool n) n} {w : Weights n}
    {P : Fin k → Fin n → Nat} {factor : Nat}
    (returned : checkedExactFactor A w P period = some factor) :
    factor = RationalInstanceEdgeFactor.least A w := by
  unfold checkedExactFactor at returned
  split at returned
  · rename_i certified
    obtain ⟨positive,marginal,separated⟩ := checked_spec certified
    have cap (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
        ((∑ j : Fin k, (P j e.2-P j e.1) : Nat) : ℝ≥0) ≤ (period : ℝ≥0)*weights w e := by
      have two : (0 : ℝ≥0) < 2 := by norm_num
      apply le_of_not_gt
      intro exceeds
      have tooMuch := mul_lt_mul_of_pos_left exceeds two
      have bounded := marginal e actual
      norm_num only [Nat.cast_ofNat] at bounded
      rw [show (period : ℝ≥0)*2*weights w e = 2*((period : ℝ≥0)*weights w e) by ring] at bounded
      exact (not_lt_of_ge bounded) tooMuch
    have one := factor_one A P positive (weights w) cap separated
    have upper := RationalInstanceEdgeFactor.least_le_of_factor A w 1 (by simpa only [Nat.cast_one] using one)
    have empty := RationalInstanceEdgeFactor.emptyCutAccepted_zero A w
    by_cases zero : RationalInstanceEdgeFactor.emptyCutAccepted A w = true
    · simp only [zero,ite_true,Option.some.injEq] at returned
      exact returned.symm.trans (empty.mp zero).symm
    · simp only [zero,Bool.false_eq_true,ite_false,Option.some.injEq] at returned
      have nonzero : RationalInstanceEdgeFactor.least A w ≠ 0 := fun gone => zero (empty.mpr gone)
      exact returned.symm.trans (by omega)
  · contradiction

theorem checkedFamily_spec {A : Vector (Vector Bool n) n} {w : Weights n}
    {P : Fin k → Fin n → Nat} {cuts : List (Finset (Fin n × Fin n))}
    (returned : checkedFamily A w P period loss = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ 2*(k*n+1) ∧
      (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A),
        (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤ (cuts.length : ℝ≥0)*(loss : ℝ≥0)*weights w e := by
  unfold checkedFamily at returned
  split at returned
  · rename_i certified
    obtain ⟨positive,marginal,separated⟩ := checked_spec certified
    obtain rfl := Option.some.inj returned
    have size := horizon A P positive
    refine ⟨size.1,size.2,family_cuts A P positive _ separated,?_⟩
    rintro ⟨u,v⟩ actual
    let allowance := ((loss : ℝ≥0)*weights w (u,v))/2
    have two : (0 : ℝ≥0) < 2 := by norm_num
    have twice := marginal (u,v) actual
    have fits : ((∑ j : Fin k, (P j v-P j u) : Nat) : ℝ≥0) ≤ period*allowance := by
      unfold allowance
      rw [← mul_div_assoc]
      apply (le_div_iff₀ two).mpr
      rw [mul_comm _ 2]
      simpa only [mul_assoc] using twice
    refine (family_marginal A P positive u v allowance fits).trans_eq ?_
    dsimp only [allowance]
    ring
  · contradiction

theorem checkedFamily_original_factor {A : Vector (Vector Bool n) n} {w : Weights n}
    {P : Fin k → Fin n → Nat} {cuts : List (Finset (Fin n × Fin n))}
    (returned : checkedFamily A w P period loss = some cuts)
    (allowed : loss ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    ∀ e ∈ graphEdges (graph A),
      (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (cuts.length : ℝ≥0)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  intro e actual
  apply ((checkedFamily_spec returned).2.2.2 e actual).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast allowed) bot_le) bot_le

end DirectedFlowCutGap.MultiplePotentialBands
