import DirectedFlowCutGap.WeightedPotentialSupport
import DirectedFlowCutGap.DefaultFamilySampler

/-! Draw a shift by the existing bounded rejection sampler. Only the
selected cut is constructed. An exhausted sampler uses shift zero. -/
namespace DirectedFlowCutGap.PotentialBandCut

open scoped NNReal ENNReal BigOperators
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (graph)
open RationalEdgeThresholds (Weights weights)
open FiniteDrawTrees (ideal uniformDraw)
open FiniteAmplification (probability probability_eq_sum)
open FairBitWords (width)
open BitSamplerCoupling (fallback DefaultOutput)
open DefaultFamilySampler (tapeBudget)
variable {n period : Nat}

private def choose (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) :
    FiniteDrawTrees.Tree (Finset (Fin n × Fin n) × Bool) :=
  FiniteDrawTrees.map (fun result => (cut A potential period result.value.val,result.failed))
    (LazyFairBitTrees.rejection period positive (width period))

private theorem fits (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) :
    FiniteDrawTrees.Within (tapeBudget period) (choose A potential positive) :=
  FiniteDrawTrees.within_map (LazyFairBitTrees.rejection_within period positive _) _

private theorem binary (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) :
    LazyFairBitTrees.Binary (choose A potential positive) :=
  LazyFairBitTrees.binary_map (LazyFairBitTrees.rejection_binary period positive _) _

abbrev Result (n : Nat) := (Finset (Fin n × Fin n) × Bool) × EncodedSolverBits.Tape

def draw (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) (tape : Bits) :
    Option (Result n) :=
  EncodedSolverBits.run (choose A potential positive) tape

def checkedDraw (A : Vector (Vector Bool n) n) (w : Weights n) (potential : Fin n → Nat)
    (period : Nat) (tape : Bits) : Option (Result n) :=
  if accepted : valid A w potential period = true then
    draw A potential (valid_spec accepted).1 tape
  else none

theorem checkedDraw_value {A : Vector (Vector Bool n) n} {w : Weights n} {potential : Fin n → Nat}
    (accepted : valid A w potential period = true) (tape : Bits) :
    checkedDraw A w potential period tape = draw A potential (valid_spec accepted).1 tape := by
  rw [checkedDraw,dite_eq_left accepted]

theorem draw_enough {A : Vector (Vector Bool n) n} {w : Weights n} {potential : Fin n → Nat}
    (positive : 0 < period) (certified : valid A w potential period = true) (tape : Bits)
    (enough : tapeBudget period ≤ tape.length) :
    ∃ X defaulted used, draw A potential positive tape = some ((X,defaulted),(tape.drop used,used)) ∧
      used ≤ tapeBudget period ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  obtain ⟨⟨X,defaulted⟩,used,found,bound⟩ :=
    EncodedSolverBits.complete (fits A potential positive) (binary A potential positive) tape enough
  have supported := EncodedSolverBits.run_support (binary A potential positive) found
  unfold choose ideal at supported
  rw [FiniteDrawTrees.law_map] at supported
  obtain ⟨selected,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  have exactCut : cut A potential period selected.value.val = X := congrArg Prod.fst same
  obtain ⟨_,mono,lengths⟩ := valid_spec certified
  refine ⟨X,defaulted,used,found,bound,exactCut ▸ cut_edges A potential period _,?_⟩
  rw [← exactCut]
  exact cut_demands A potential positive _ _ fun s t far reached =>
    (threshold_pair_iff A potential positive (weights w) mono lengths reached).mp far

private theorem chosen_law (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) :
    (ideal (choose A potential positive)).map Prod.fst =
      (@fallback period (width period) ⟨positive.ne'⟩).map (fun i => cut A potential period i.val) := by
  let raw := LazyFairBitTrees.rejection period positive (width period)
  unfold choose ideal
  rw [FiniteDrawTrees.law_map,PMF.map_comp]
  change (ideal raw).map (fun result => cut A potential period result.value.val) = _
  calc
    _ = ((ideal raw).map DefaultOutput.value).map (fun i => cut A potential period i.val) := (PMF.map_comp ..).symm
    _ = _ := by dsimp only [raw]; rw [LazyFairBitTrees.rejection_value_law]

theorem fairTape_law (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) :
    (EncodedSolverBits.fairTape (tapeBudget period)).map
      (fun tape => (draw A potential positive tape).map (fun reached => reached.1.1)) =
      (@fallback period (width period) ⟨positive.ne'⟩).map (fun i => some (cut A potential period i.val)) := by
  have raw := EncodedSolverBits.run_fairTape (fits A potential positive) (binary A potential positive)
  have values := congrArg (fun p : PMF (Option (Finset (Fin n × Fin n) × Bool)) => p.map (Option.map Prod.fst)) raw
  calc
    _ = ((ideal (choose A potential positive)).map some).map (Option.map Prod.fst) := by
      simpa only [PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,draw] using values
    _ = ((ideal (choose A potential positive)).map Prod.fst).map some := by
      simp only [PMF.map_comp,Function.comp_def,Option.map_some]
    _ = _ := by simp only [chosen_law,PMF.map_comp,Function.comp_def]

theorem uniform_rows_event (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (event : Finset (Fin n × Fin n) → Prop) [DecidablePred event] :
    probability (uniformDraw period positive) (fun i => event (cut A potential period i.val)) =
      ((((weightedRows A potential period).map (fun (X,count) => if event X then count else 0)).sum : Nat) : ℝ) /
        (period : ℝ) := by
  rw [rows_event_count A potential positive event,probability_eq_sum]
  simp only [uniformDraw,PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  have asProduct (k : Nat) : (if event (cut A potential period k) then (period : ℝ)⁻¹ else 0) =
      (if event (cut A potential period k) then 1 else 0)*(period : ℝ)⁻¹ := by split <;> simp
  simp_rw [asProduct]
  rw [← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun k : Nat => if event (cut A potential period k) then (1 : ℝ) else 0),
    ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← div_eq_mul_inv]

theorem uniform_marginal {A : Vector (Vector Bool n) n} {w : Weights n} {potential : Fin n → Nat}
    (positive : 0 < period) (certified : valid A w potential period = true)
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    probability (uniformDraw period positive) (fun i => e ∈ cut A potential period i.val) ≤ weights w e := by
  rw [uniform_rows_event A potential positive (fun X => e ∈ X)]
  apply (div_le_iff₀ (show (0 : ℝ) < period by exact_mod_cast positive)).2
  rw [mul_comm]
  have cap := NNReal.coe_le_coe.mpr ((rows_spec certified).2.2.2 e actual)
  simpa only [NNReal.coe_mul,NNReal.coe_natCast] using cap

theorem fairTape_marginal {A : Vector (Vector Bool n) n} {w : Weights n} {potential : Fin n → Nat}
    (positive : 0 < period) (certified : valid A w potential period = true)
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (tapeBudget period)).map
      (fun tape => (draw A potential positive tape).map (fun reached => reached.1.1)))
      (fun out => out.elim False (fun X => e ∈ X)) ≤ 2 * (weights w e : ℝ) := by
  have value := fairTape_law A potential positive
  rw [value]
  have mapEvent :
      probability ((@fallback period (width period) ⟨positive.ne'⟩).map
        (fun i => some (cut A potential period i.val))) (fun out => out.elim False (fun X => e ∈ X)) =
        probability (@fallback period (width period) ⟨positive.ne'⟩) (fun i => e ∈ cut A potential period i.val) := by
    unfold probability
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [mapEvent]
  exact (DefaultFamilySampler.fallback_multiplicative positive _).trans
    (mul_le_mul_of_nonneg_left (uniform_marginal positive certified e actual) (by norm_num))

theorem checkedDraw_fairTape_original_factor {A : Vector (Vector Bool n) n} {w : Weights n}
    {potential : Fin n → Nat}
    (certified : valid A w potential period = true) (vertices : 4 ≤ n)
    (large : 1 < totalEdgeWeight (graph A) (weights w))
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    probability ((EncodedSolverBits.fairTape (tapeBudget period)).map
      (fun tape => (checkedDraw A w potential period tape).map (fun reached => reached.1.1)))
      (fun out => out.elim False (fun X => e ∈ X)) ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*weights w e := by
  simp only [checkedDraw_value certified]
  apply (fairTape_marginal (valid_spec certified).1 certified e actual).trans
  have factor := ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt vertices large
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast factor) (weights w e).coe_nonneg

end DirectedFlowCutGap.PotentialBandCut
