import DirectedFlowCutGap.PrunedTrialBudget

/-! Source-length bounds with a separate exponential dependence on the
largest pruned corridor reached, bounded by the positive light input arcs. -/
namespace DirectedFlowCutGap.PrunedSourceBudget

open scoped BigOperators
open BinaryArithmetic (Bits value_bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value unpack_fields)
open MeasuredAutomaticMultiplier (run run_gate run_multiplier)
open MeasuredPrunedScan (trialBudget)
open MeasuredSearchSourceBudget (stop stop_le)
open PrunedSearchSupport (support support_le candidates candidates_le)
open PrunedTrialBudget (extra extra_eval work_le)
open MeasuredPrunedTrial (work)
open RationalCheckedFactorScan (scan scan_some)
open MeasuredCheckedFactorWire (trialsBudget)
open MeasuredFactorBudget (ledgerPolynomial budget_bound)

def peak {n : ℕ} (A : Adjacency n) (w : Weights n) (m : ℕ) : ℕ :=
  (Finset.range (stop A w m)).sup (fun i => candidates A w m (i+1))

theorem peak_le {n : ℕ} (A : Adjacency n) (w : Weights n) (m : ℕ) : peak A w m ≤ (support A w).card :=
  Finset.sup_le fun i _ => candidates_le A w m (Nat.succ_pos i)

def exponent (source : Bits) : ℕ :=
  match (unpackPaid source).1 with
  | none => 0
  | some ⟨n,(A,w)⟩ =>
    let params := run A w
    if 2 ≤ n ∧ params.1.1 = true then peak A w params.1.2 + 1 else 0

theorem support_bound {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) :
    exponent source ≤ (support A w).card+1 := by
  simp only [exponent,unpackPaid_value,parsed]
  split
  · exact Nat.add_le_add_right (peak_le ..) 1
  · exact Nat.zero_le _

theorem exponent_le (source : Bits) : exponent source ≤ source.length := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [exponent,parsed,Nat.zero_le]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    have cells := LiteralEdgeCells.unpack_bound ((unpackPaid_value source).symm.trans parsed)
    have supportSize := (support_le A w).1.trans (support_le A w).2
    exact (support_bound ((unpackPaid_value source).symm.trans parsed)).trans
      ((Nat.add_le_add_right supportSize 1).trans cells)

private theorem validation {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n} {m : ℕ}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (small : m ≤ 2*source.length) :
    trialsBudget A w m source.length 0 ≤ ledgerPolynomial.eval (2*source.length) := by
  have bound := budget_bound source m.bits 0 (x := 2*source.length) (by omega)
    (by rw [value_bits]; exact small) (by omega)
  simp only [MeasuredCheckedFactorWire.budget,parsed,Option.map_some,Option.getD_some,value_bits] at bound
  exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans bound)

private theorem trials {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n} {m : ℕ}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (small : m ≤ 2*source.length) :
    (∑ i ∈ Finset.range (stop A w m), work A w m (i+1) source.length) ≤
      ledgerPolynomial.eval (2*source.length) +
        2^(peak A w m+1)*(source.length*extra (2*source.length)) := by
  obtain ⟨dim,fit⟩ := unpack_fields parsed
  let x := 2*source.length
  let v := 2^(peak A w m+1)
  let old := fun i => MeasuredCheckedCorridor.budget A w (i+1) m source.length (n*n)
  have inside := stop_le A w m
  have earlier : (∑ i ∈ Finset.range (stop A w m), old i) ≤ ledgerPolynomial.eval x := by
    refine le_trans ?_ (validation parsed small)
    simp only [trialsBudget,max_eq_right (Nat.zero_le (n*n))]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono inside)
  calc
    _ ≤ ∑ i ∈ Finset.range (stop A w m), (old i+v*extra x) := by
      apply Finset.sum_le_sum
      intro i mem
      have hit : i+1 ≤ stop A w m := Finset.mem_range.mp mem
      have below : candidates A w m (i+1) ≤ peak A w m :=
        Finset.le_sup (f := fun j => candidates A w m (j+1)) mem
      exact work_le A w fit (dim.trans (by unfold x; omega)) (Nat.succ_pos i)
        (hit.trans inside) small (by omega)
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right below 1))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_left_comm]
      exact Nat.add_le_add earlier (Nat.mul_le_mul_left v (Nat.mul_le_mul_right _ (inside.trans dim)))

theorem trial_bound (source : Bits) :
    trialBudget source ≤ ledgerPolynomial.eval (2*source.length) +
      2^(exponent source)*(source.length*extra (2*source.length)) := by
  cases parsed : (unpackPaid source).1 with
  | none => simp only [trialBudget,parsed,Nat.zero_le]
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    have frame := (unpackPaid_value source).symm.trans parsed
    simp only [trialBudget,exponent,parsed]
    split
    · rename_i valid
      apply trials frame
      rw [run_multiplier]
      exact (TotalMassClipping.multiplier_dimension A w ((run_gate A w).mp valid.2)
        (by omega)).trans (Nat.mul_le_mul_left _ (LiteralEdgeCells.unpack_bound frame).le)
    · exact Nat.zero_le _

open Polynomial in
noncomputable def base : Polynomial ℕ :=
  MeasuredAutomaticDraw.chargePolynomial + X + ledgerPolynomial.comp (2*X)

open Polynomial in
noncomputable def perTree : Polynomial ℕ := X*extra (2*X)

theorem draw_bound (source tape : Bits) :
    (MeasuredPrunedDraw.draw source tape).2 ≤
      base.eval source.length + 2^(exponent source)*perTree.eval source.length := by
  refine (MeasuredPrunedDraw.draw_paid source tape).trans ?_
  simp only [base,perTree,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_X,extra_eval]
  rw [Nat.add_assoc (_ + source.length)]
  exact Nat.add_le_add_left (trial_bound source) _

theorem draw_source (source tape : Bits) :
    (MeasuredPrunedDraw.draw source tape).2 ≤
      base.eval source.length + 2^source.length*perTree.eval source.length :=
  (draw_bound source tape).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (exponent_le source))) _)

theorem draw_polynomial (source tape : Bits) (p : Polynomial ℕ)
    (small : 2^(exponent source) ≤ p.eval source.length) :
    (MeasuredPrunedDraw.draw source tape).2 ≤ (base+p*perTree).eval source.length := by
  rw [Polynomial.eval_add,Polynomial.eval_mul]
  exact (draw_bound source tape).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)

theorem draw_support {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) :
    (MeasuredPrunedDraw.draw source tape).2 ≤
      base.eval source.length + 2^((support A w).card+1)*perTree.eval source.length :=
  (draw_bound source tape).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (support_bound parsed))) _)

theorem draw_log {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (k : ℕ)
    (few : (support A w).card ≤ k*(source.length+1).log2) :
    (MeasuredPrunedDraw.draw source tape).2 ≤
      (base+MeasuredLogSearch.treeCap k*perTree).eval source.length :=
  draw_polynomial source tape (MeasuredLogSearch.treeCap k)
    ((Nat.pow_le_pow_right (by decide)
      ((support_bound parsed).trans (Nat.add_le_add_right few 1))).trans
        (MeasuredLogSearch.log_bound ..))

end DirectedFlowCutGap.PrunedSourceBudget
