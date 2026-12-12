import DirectedFlowCutGap.AutomaticCheckedFamily
import DirectedFlowCutGap.AddressedRationalCycleWire

/-! Sample the graph-only checked family from a finite fair tape
and write the actual mask and unread suffix back to a bit frame. -/
namespace DirectedFlowCutGap.AutomaticCheckedDraw

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open AutomaticCheckedFamily (solve solve_spec)
open AddressedRationalCycleWire (drawCuts drawCuts_selected drawCuts_enough drawCuts_budget)
open MeasuredAdaptiveBudgetArithmetic (total total_width total_value)
open MeasuredFactorBudget (depth depth_bound)
open DefaultFamilySampler (tapeBudget)
open TotalMassClipping (multiplier multiplier_dimension)
open FiniteAmplification (probability)
open ExactFlowCutGap (efg)

def bitsNeeded (source : Bits) : ℕ :=
  match (solve source).1 with
  | none => 0
  | some ⟨_,_,L⟩ => tapeBudget L.length

def draw (source tape : Bits) : Option Bits × ℕ :=
  let built := solve source
  match built.1 with
  | none => (none,built.2+1)
  | some ⟨_,_,L⟩ =>
    let out := drawCuts L tape
    (out.1,built.2+out.2+1)

theorem malformed {source : Bits} (bad : unpack source = none) (tape : Bits) :
    (draw source tape).1 = none ∧ bitsNeeded source = 0 := by
  simp [draw,bitsNeeded,AutomaticCheckedFamily.malformed bad]

theorem draw_enough {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (consumed : ℕ), (draw source tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  obtain ⟨a,L,found,_,positive,_,valid,_⟩ := solve_spec parsed
  simp only [bitsNeeded,found] at enough
  obtain ⟨X,encoded,used,member,hit,read,spent⟩ := drawCuts_enough L positive tape enough
  obtain ⟨actual,cut⟩ := valid X member
  refine ⟨X,encoded,used,?_,read,?_,actual,fun s t demand => cut s t ((demands_iff A w _).mpr demand)⟩
  · simpa only [draw,found] using hit
  · simpa only [bitsNeeded,found] using spent

theorem fair_marginal {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (e : Edge n) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape).1))
        (fun out => out.elim False (fun X => e ∈ X)) ≤ 80*(f : ℝ)*(weights w e : ℝ) := by
  obtain ⟨a,L,found,_,positive,_,_,marginal⟩ := solve_spec parsed
  have fair := DefaultFamilySampler.fairTape_event L positive (fun X => e ∈ X)
  rw [RationalWeightedCycleWire.uniform_count L positive e] at fair
  simp only [bitsNeeded,found,draw,drawCuts_selected L positive]
  exact fair.trans ((mul_le_mul_of_nonneg_left (marginal e) (by norm_num)).trans_eq (by ring))

def slots {R : Type*} [Semiring R] (x : R) : R :=
  let M := 2*(x*x)
  2*(x*M)*depth (x*(x*M)) (x*x*(x+2)+1)+1

theorem slots_bound {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) :
    ∃ a L, (solve source).1 = some ⟨n,(a,L)⟩ ∧ L.length ≤ slots source.length := by
  obtain ⟨dim,fit⟩ := MeasuredRescaleWire.unpack_fields parsed
  by_cases valid : 2 ≤ n ∧ 1 ≤ originalTotal A w
  · obtain ⟨a,L,found,_,_,size,_⟩ := solve_spec parsed
    have m := multiplier_dimension A w valid.2 (by omega)
    have bound := m.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul dim dim))
    have mag := depth_bound (n*(n*multiplier A w)) _ (total A w).1 (total_width A w fit)
    rw [total_value] at mag
    refine ⟨a,L,found,size.trans ?_⟩
    unfold slots
    dsimp only
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul (by gcongr)
    refine mag.trans ?_
    unfold depth MeasuredAdaptiveBudgetArithmetic.totalWidth
    gcongr
  · exact ⟨0,[∅],by simp only [solve,MeasuredRescaleWire.unpackPaid_value,parsed,ite_eq_right valid],
      by simp [slots]⟩

theorem bits_bound {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) :
    bitsNeeded source ≤ tapeBudget (slots source.length) := by
  obtain ⟨a,L,found,bound⟩ := slots_bound parsed
  simp only [bitsNeeded,found,tapeBudget,FairBitWords.width]
  have mono : L.length.log2 ≤ (slots source.length).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right bound
  have le := Nat.add_le_add_right mono 1
  exact Nat.mul_le_mul le le

private def emit {R : Type*} [Semiring R] (x : R) : R :=
  BinaryFamilySampler.budget (slots x) (slots x+1)+16*(slots x+1)^2+3+
    (MeasuredDirectDemandMask.tableBudget x 2+MeasuredPairedOutputCodec.budget x+2)+1

open Polynomial in
noncomputable def chargePolynomial : Polynomial ℕ :=
  AutomaticCheckedFamily.chargePolynomial+emit X+1

private theorem emit_eval (x : ℕ) : chargePolynomial.eval x =
    AutomaticCheckedFamily.chargePolynomial.eval x + emit x + 1 := by
  simp only [chargePolynomial,emit,BinaryFamilySampler.budget,slots,depth,
    MeasuredDirectDemandMask.tableBudget,BinaryArrayBatch.childCeiling,
    MeasuredPairedOutputCodec.budget_eval,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_zero,Polynomial.eval_one]

private theorem sample_paid {n x : ℕ} (L : List (Finset (Edge n))) (tape : Bits)
    (fit : L.length ≤ slots x) (dim : n ≤ x) : (drawCuts L tape).2 ≤ emit x := by
  have codec := MeasuredPairedOutputCodec.budget_mono dim
  refine (drawCuts_budget L tape fit).trans ?_
  unfold emit MeasuredLiteralDefaultSampler.sampleBudget BinaryFamilySampler.listCharge
    MeasuredDirectDemandMask.tableBudget BinaryArrayBatch.childCeiling
  gcongr

theorem draw_paid (source tape : Bits) :
    (draw source tape).2 ≤ chargePolynomial.eval source.length := by
  have first := AutomaticCheckedFamily.solve_paid source
  rw [emit_eval]
  cases parsed : unpack source with
  | none =>
    simp only [draw,AutomaticCheckedFamily.malformed parsed]
    omega
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    obtain ⟨a,L,found,fit⟩ := slots_bound parsed
    have second := sample_paid L tape fit (MeasuredRescaleWire.unpack_fields parsed).1
    simp only [draw,found]
    exact Nat.add_le_add_right (Nat.add_le_add first second) 1

end DirectedFlowCutGap.AutomaticCheckedDraw
