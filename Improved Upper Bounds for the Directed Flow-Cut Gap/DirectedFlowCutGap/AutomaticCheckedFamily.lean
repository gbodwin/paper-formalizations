import DirectedFlowCutGap.TotalMassClipping
import DirectedFlowCutGap.MeasuredFactorBudget
import DirectedFlowCutGap.ExactEdgeFactorBoundaries

/-! Compute a checked family at the original factor from the graph
frame alone, including small and zero-dimensional cases. -/
namespace DirectedFlowCutGap.AutomaticCheckedFamily

open scoped BigOperators NNRat NNReal
open BinaryArithmetic (Bits value value_bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal)
open RationalTunableEdgeFamily (originalTotal_value)
open MeasuredCheckedFactorWire (Output exhaustive exhaustive_correct run_original)
open MeasuredRescaleWire (unpack)
open TotalMassClipping (multiplier multiplier_pos multiplier_dimension clipped_auto)
open ExactFlowCutGap (efg efg_bound efg_pos_of_big_budget)

def solve (source : Bits) : Option Output × ℕ :=
  let input := MeasuredRescaleWire.unpackPaid source
  match input.1 with
  | none => (none,input.2+2)
  | some ⟨n,(A,w)⟩ =>
    if 2 ≤ n ∧ 1 ≤ originalTotal A w then
      let result := MeasuredCheckedFactorWire.run source (multiplier A w).bits exhaustive
      (result.1,input.2+result.2+4)
    else (some ⟨n,(0,[∅])⟩,input.2+3)

theorem malformed {source : Bits} (bad : unpack source = none) : (solve source).1 = none := by
  simp only [solve,MeasuredRescaleWire.unpackPaid_value,bad]

private theorem empty_good {n : ℕ} (A : Adjacency n) (w : Weights n)
    (small : ¬(2 ≤ n ∧ 1 ≤ originalTotal A w)) : Good A w ∅ := by
  let W := totalEdgeWeight (graph A) (weights w)
  have zero : efg n W = 0 := by
    by_cases many : 2 ≤ n
    · have sub : originalTotal A w < 1 := lt_of_not_ge (fun h => small ⟨many,h⟩)
      apply ExactFlowCutGap.efg_zero_of_small_budget
      unfold W
      rw [← originalTotal_value]
      exact_mod_cast sub
    · exact ExactFlowCutGap.efg_zero_of_card_le_one (by omega) W
  have factor := efg_bound n W (graph A) (weights w) rfl
  rw [zero,Nat.cast_zero] at factor
  obtain ⟨Y,⟨_,cut⟩,cost⟩ := factor.real_cost_round (fun _ => 1) (fun _ => zero_le_one)
  have card : (Y.card : ℝ) ≤ 0 := by simpa [nsmul_eq_mul] using cost
  have empty : Y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast card))
  refine ⟨Finset.empty_subset _,fun s t h => ?_⟩
  rw [← empty]
  exact cut s t ((demands_iff A w _).mp h)

theorem solve_spec {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    let m := multiplier A w
    ∃ a L, (solve source).1 = some ⟨n,(a,L)⟩ ∧ a ≤ f ∧
      0 < L.length ∧
      L.length ≤ 2*(n*m)*(⌈RationalWeakFamily.edgeMagnitude (n*(n*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (f : ℝ) * (weights w e : ℝ) := by
  simp only [solve,MeasuredRescaleWire.unpackPaid_value,parsed]
  by_cases valid : 2 ≤ n ∧ 1 ≤ originalTotal A w
  · rw [ite_eq_left valid]
    have real : 1 ≤ totalEdgeWeight (graph A) (weights w) := by
      rw [← originalTotal_value]
      exact_mod_cast valid.2
    have pos := efg_pos_of_big_budget valid.1 real
    have mp : 0 < value (multiplier A w).bits := by rw [value_bits]; exact multiplier_pos A w
    have hit := run_original parsed valid.1 mp valid.2
      (by rw [value_bits]; exact clipped_auto A w pos valid.2) exhaustive exhaustive_correct
    simpa only [value_bits] using hit
  · rw [ite_eq_right valid]
    refine ⟨0,[∅],rfl,Nat.zero_le _,Nat.one_pos,by simp,?_,?_⟩
    · simpa only [List.forall_mem_singleton] using empty_good A w valid
    · intro e
      simp
      positivity

open Polynomial in
noncomputable def chargePolynomial : Polynomial ℕ :=
  ChargedSourceAssembly.parsePolynomial + (20*X*X+12*X+8) + 5 +
    MeasuredFactorBudget.ledgerPolynomial.comp (X+2*(X*X)+1)+4

theorem solve_paid (source : Bits) : (solve source).2 ≤ chargePolynomial.eval source.length := by
  let x := source.length
  let y := x+2*(x*x)+1
  let p := MeasuredFactorBudget.ledgerPolynomial
  have decode {n : ℕ} (dim : n ≤ x) :
      MeasuredRescaleWire.unpackBudget n x ≤ MeasuredRescaleWire.unpackBudget x x := by
    change ChargedSourceAssembly.parseBudget x+(20*n*n+12*n+8)+5 ≤
      ChargedSourceAssembly.parseBudget x+(20*x*x+12*x+8)+5
    gcongr
  have equivalent : chargePolynomial.eval source.length =
      MeasuredRescaleWire.unpackBudget x x + p.eval y + 4 := by
    simp only [chargePolynomial,ChargedSourceAssembly.parsePolynomial_eval,Polynomial.eval_add,
      Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
    rfl
  rw [equivalent]
  have parse := MeasuredRescaleWire.unpackPaid_paid source
  cases parsed : (MeasuredRescaleWire.unpackPaid source).1 with
  | none =>
    simp only [parsed,Option.map_none,Option.getD_none] at parse
    have entry := parse.trans (decode (Nat.zero_le x))
    simp only [solve,parsed]
    omega
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    have read := (MeasuredRescaleWire.unpackPaid_value source).symm.trans parsed
    have dim := (MeasuredRescaleWire.unpack_fields read).1
    simp only [parsed,Option.map_some,Option.getD_some] at parse
    have entry := parse.trans (decode dim)
    simp only [solve,parsed]
    split
    · rename_i valid
      have fee := MeasuredCheckedFactorWire.run_paid source (multiplier A w).bits exhaustive
        (cap := 1) (by intros; exact le_rfl)
      have small := multiplier_dimension A w valid.2 (by omega)
      have scaled : value (multiplier A w).bits ≤ y := by
        rw [value_bits]
        refine small.trans ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul dim dim)).trans ?_)
        unfold y x
        omega
      have check := MeasuredFactorBudget.budget_bound source (multiplier A w).bits 1
        (by unfold y x; omega) scaled (by unfold y; omega)
      exact Nat.add_le_add_right (Nat.add_le_add entry (fee.trans check)) 4
    · omega

end DirectedFlowCutGap.AutomaticCheckedFamily
