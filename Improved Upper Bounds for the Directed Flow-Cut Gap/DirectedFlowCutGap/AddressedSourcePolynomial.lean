import DirectedFlowCutGap.AddressedCachedSourceInput
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Interpret the same arithmetic resource envelope in the polynomial
semiring. Specializing to naturals gives the executable framer's bound. -/
namespace DirectedFlowCutGap.AddressedSourcePolynomial

private def step {R : Type*} [Semiring R] (code heap bits : R) : R :=
  (code+16+128)*(heap+1)*(bits+1)

private def terminal {R : Type*} [Semiring R] (code heap bits gas : R) : R :=
  (code+16+128)*gas*(heap+bits+2*gas+1)^2+step code (heap+gas) (bits+gas)

private def lookup {R : Type*} [Semiring R] (heap word key : R) : R :=
  let h := heap+2*key+2
  let fuel := 7*key+4*word+6
  64*h^3+8*key+33+terminal 19 h h fuel+8*(word+fuel+1)

private def bounds {R : Type*} [Semiring R] (code physical span bits : R) : R :=
  let key := 3*span
  let width := 1024*span^2
  let count := 4*span
  let h := physical+100000*span^3
  let fuel := 400000*span^3
  let append := 3*lookup (physical+6*key+3) physical key+16*(physical+1)^2+32*(key+1)^2+384*(key+2)+
    16*(2*bits+3)+512*(44*(physical+bits+4)+2)^2+185+(3*(1024*(width+2)^2)+1)+
    64*h^3+18*(count*(2*width+1))+terminal 244 h h fuel
  let cap := physical+1
  let extent := terminal 5 cap cap (4*cap+1)+8*cap+8*(4*cap+2)+4*cap+16
  append+extent+4*physical+12*bits+(code+16)+24*(fuel+1)+8*(fuel+1)+53

private def query {R : Type*} [Semiring R] (code physical extent bits : R) : R :=
  let key := extent+bits+4
  2*lookup (physical+2*key+1) physical key+16*(bits+physical+1)+64*(key+2)+12*physical+
    54+4*bits+13+(code+16)

private def cells {R : Type*} [Semiring R] (extent logical bits : R) : R := 100000*(2*extent+logical+bits+10)^3

private def frameExtent {R : Type*} [Semiring R] (fuel : R) : R := 8+fuel*(3*(1+fuel)+11)

private def frameRecords {R : Type*} [Semiring R] (records fuel : R) : R :=
  records+(fuel+1)*cells (frameExtent fuel) (1+fuel) (0+fuel)

private def stepFormula {R : Type*} [Semiring R] (code physical extent logical width : R) : R :=
  bounds code physical (2*extent+logical+width+10) width+
    query code physical extent width+step code logical width+24

private def runFormula {R : Type*} [Semiring R] (code records fuel : R) : R :=
  let logical := 1+fuel
  let extent := frameExtent fuel
  let physical := frameRecords records fuel
  (fuel+1)*(stepFormula code physical extent logical (0+fuel)+12)

open Polynomial in
set_option maxRecDepth 2048 in
theorem step_work_polynomial (code : ℕ) (physical extent logical width : Polynomial ℕ) :
    ∃ work : Polynomial ℕ, ∀ x, work.eval x =
      AddressedCachedController.stepWork code (physical.eval x) (extent.eval x) (logical.eval x) (width.eval x) := by
  refine ⟨stepFormula (C code) physical extent logical width,fun x => ?_⟩
  change (stepFormula (C code) physical extent logical width).eval x =
    stepFormula code (physical.eval x) (extent.eval x) (logical.eval x) (width.eval x)
  simp only [stepFormula,bounds,query,lookup,terminal,step,eval_add,eval_mul,eval_pow,eval_C,eval_ofNat,eval_one]

open Polynomial in
theorem query_work_polynomial (physical extent width : Polynomial ℕ) :
    ∃ work : Polynomial ℕ, ∀ x, work.eval x =
      AddressedCachedTableRead.queryWork (physical.eval x) (extent.eval x) (width.eval x) := by
  refine ⟨query 0 physical extent width+16,fun x => ?_⟩
  change (query 0 physical extent width+16).eval x =
    query 0 (physical.eval x) (extent.eval x) (width.eval x)+16
  simp only [query,lookup,terminal,step,eval_add,eval_mul,eval_pow,eval_ofNat,eval_zero,eval_one]

open Polynomial in
set_option maxRecDepth 2048 in
theorem initialized_run_polynomial (code records : ℕ) (fuel : Polynomial ℕ) :
    ∃ work : Polynomial ℕ, ∀ x,
      work.eval x = AddressedCachedRunBudget.paidLimit code 1 0 records 8 (fuel.eval x) := by
  refine ⟨runFormula (C code) (C records) fuel,fun x => ?_⟩
  change (runFormula (C code) (C records) fuel).eval x = runFormula code records (fuel.eval x)
  simp only [runFormula,stepFormula,frameExtent,frameRecords,cells,bounds,query,lookup,terminal,step,eval_add,eval_mul,
    eval_pow,eval_C,eval_ofNat,eval_zero,eval_one]

open Polynomial in
theorem terminal_query_polynomial (records : ℕ) (fuel : Polynomial ℕ) : ∃ fee : Polynomial ℕ, ∀ x,
    let t := fuel.eval x
    fee.eval x = AddressedCachedTableRead.queryWork
      (AddressedCachedRunBudget.physicalLimit 1 0 records 8 t)
      (AddressedCachedRunBudget.extentLimit 1 8 t+3*(1+t)+11) t := by
  let H := 1+fuel
  let E := frameExtent fuel+3*H+11
  let P := frameRecords (C records) fuel
  refine ⟨query 0 P E fuel+16,fun x => ?_⟩
  change (query 0 P E fuel+16).eval x =
    query 0 (frameRecords records (fuel.eval x)) (frameExtent (fuel.eval x)+3*(1+fuel.eval x)+11) (fuel.eval x)+16
  simp only [H,E,P,frameExtent,frameRecords,cells,query,lookup,terminal,step,eval_add,eval_mul,eval_pow,
    eval_C,eval_ofNat,eval_zero,eval_one]

private def framingFormula {R : Type*} [Semiring R] (records startup length : R) : R :=
  let fuel := 8*(length+6)
  startup+runFormula 64 records fuel+8*(length+6)+4*length+16

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem framing_work : ∃ p : Polynomial ℕ, ∀ n, p.eval n = AddressedRawSourceFraming.workBound n := by
  let R := AddressedRawSourceFraming.initialRecords
  let S := (AddressedCachedBootstrap.start (0 : Fin 1) []).2
  refine ⟨framingFormula (Polynomial.C R) (Polynomial.C S) Polynomial.X,fun n => ?_⟩
  change (framingFormula (Polynomial.C R) (Polynomial.C S) Polynomial.X).eval n = framingFormula R S n
  simp only [framingFormula,runFormula,stepFormula,frameExtent,frameRecords,cells,bounds,query,lookup,terminal,step,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_zero,Polynomial.eval_one]

theorem read_work_polynomial : ∃ p : Polynomial ℕ, ∀ source : BinaryArithmetic.Bits,
    (AddressedRawSourceFraming.read source).2 ≤ p.eval source.length := by
  obtain ⟨p,hp⟩ := framing_work
  exact ⟨p,fun source => by rw [hp]; exact AddressedRawSourceFraming.read_paid source⟩

private def scanFormula {R : Type*} [Semiring R] (records length : R) : R :=
  let fuel := 8*(length+6)
  let H := 1+fuel
  let E := frameExtent fuel+3*H+11
  let visits := H*(2+4*H)
  let limit := frameRecords records fuel+3*(visits*(4*(E+fuel+4)+2))
  16*(fuel+1)^2+3*(visits*(query 0 limit E fuel+16))+16

open AddressedRawSourceFraming (initialRecords)
open AddressedCachedSourceInput (tablesBudget validationBudget)

set_option maxRecDepth 2048 in
theorem tables_work : ∃ p : Polynomial ℕ, ∀ n, p.eval n = tablesBudget n := by
  obtain ⟨framing,paid⟩ := framing_work
  refine ⟨framing+scanFormula (Polynomial.C initialRecords) Polynomial.X+8,fun n => ?_⟩
  change (framing+scanFormula (Polynomial.C initialRecords) Polynomial.X+8).eval n =
    AddressedRawSourceFraming.workBound n+scanFormula initialRecords n+8
  simp only [scanFormula,frameExtent,frameRecords,cells,query,lookup,terminal,step,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_zero,Polynomial.eval_one,paid]

theorem validation_work : ∃ p : Polynomial ℕ, ∀ n, p.eval n = validationBudget n := by
  obtain ⟨p,paid⟩ := tables_work
  exact ⟨p+ChargedSourceAssembly.parsePolynomial+8,fun n => by
    simp only [Polynomial.eval_add,Polynomial.eval_ofNat,paid,ChargedSourceAssembly.parsePolynomial_eval,validationBudget]⟩

end DirectedFlowCutGap.AddressedSourcePolynomial
