import GreedyShortcuts.ChainCoverSolverWork
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open PriceInput

/-- A uniform upper bound of the form `(M+1)^(1+o(1))` on nonnegative
integer work. The argument permits a constant cost for empty input. -/
def AlmostLinearWork (W : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
    (W m : ℝ) ≤ B * ((m : ℝ)+1)^(1+ε)

private theorem log_factor_le_power (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    1+(Nat.log2 (2*R+1) : ℝ) ≤ (1+2/(ε*Real.log 2))*((R : ℝ)+1)^ε := by
  let x := (R : ℝ)+1
  have hx1 : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg R)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPower := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at hPower
  have hLogX : Real.log x ≤ x^ε / ε := by
    apply (le_div_iff₀ hε).mpr
    linarith
  have hLogR : Real.log (2*(R : ℝ)+1) ≤ 2*Real.log x := by
    have hSq : 2*(R : ℝ)+1 ≤ x*x := by dsimp only [x]; nlinarith
    simpa only [Real.log_mul hx.ne' hx.ne',two_mul] using
      (Real.log_le_log (by positivity) hSq)
  have hLogNat := Real.log2_le_logb (2*R+1)
  rw [Real.logb,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hLogNat
  have hLogBound : (Nat.log2 (2*R+1) : ℝ) ≤ (2/(ε*Real.log 2))*x^ε := by
    apply hLogNat.trans
    apply (div_le_iff₀ hlog2).mpr
    calc
      _ ≤ 2*Real.log x := hLogR
      _ ≤ 2*(x^ε / ε) := mul_le_mul_of_nonneg_left hLogX zero_le_two
      _ = _ := by field_simp [hε.ne',hlog2.ne']
  have hOne := Real.one_le_rpow hx1 hε.le
  rw [add_mul,one_mul]
  exact add_le_add hOne hLogBound

/-- One logarithmic overhead factor is compatible with the
almost-linear bound. Choose half the requested exponent before absorbing it. -/
theorem almostLinearWork_of_log_factor {W : ℕ → ℕ}
    (hWork : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
      (W m : ℝ) ≤ B*((m : ℝ)+1)^(1+ε)*(1+(Nat.log2 (2*m+1) : ℝ))) :
    AlmostLinearWork W := by
  intro ε hε
  have hhalf : 0 < ε/2 := div_pos hε (by norm_num)
  obtain ⟨B,hB,hBound⟩ := hWork (ε/2) hhalf
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 1+2/(ε/2*Real.log 2)
  refine ⟨B*c,by dsimp only [c]; positivity,?_⟩
  intro m
  let x := (m : ℝ)+1
  have hx : 0 < x := by dsimp only [x]; positivity
  calc
    _ ≤ B*x^(1+ε/2)*(1+(Nat.log2 (2*m+1) : ℝ)) := hBound m
    _ ≤ B*x^(1+ε/2)*(c*x^(ε/2)) :=
      mul_le_mul_of_nonneg_left (log_factor_le_power m hhalf) (by positivity)
    _ = (B*c)*(x^(1+ε/2)*x^(ε/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hx]; congr 2; ring

private theorem linear_log_le_power (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((R : ℝ)+1)*(1+(Nat.log2 (2*R+1) : ℝ)) ≤
      (1+2/(ε*Real.log 2))*((R : ℝ)+1)^(1+ε) := by
  let x := (R : ℝ)+1
  have hx : 0 < x := by dsimp only [x]; positivity
  calc
    _ ≤ x*((1+2/(ε*Real.log 2))*x^ε) :=
      mul_le_mul_of_nonneg_left (log_factor_le_power R hε) hx.le
    _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]; ring

/-- Propagate the actual work counters of the supplied-solver wrapper.
The premise is a runtime specification of the solver callback on the
literal packed requests. Dictionary dispatches, solver calls and solver
work are the counters returned by the unchanged measured program. -/
theorem coverWithMeasuredSolver_almostLinear_counters
    (solve : {n : ℕ} → Request n → Option (List ℕ) × ℕ)
    (W : ℕ → ℕ) (hW : Monotone W)
    (hSolve : ∀ {n} (q : Request n), n ≤ q.arcs.length+1 → q.DataBound (q.arcs.length+1) 1 →
      (solve q).2 ≤ W q.arcs.length) (hLinear : AlmostLinearWork W) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (records : List (ℕ × ℕ)) (ell : ℕ),
      let work := (coverWithMeasuredSolver solve records ell).2
      ((work.dictionaryDispatches + work.solverCalls + work.solverWork : ℕ) : ℝ) ≤
        C*((records.length : ℝ)+1)^(1+ε) := by
  intro ε hε
  obtain ⟨B,hB,hLinear⟩ := hLinear ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 42*(1+2/(ε*Real.log 2))
  let b : ℝ := 2*B*39^(1+ε)
  refine ⟨c+2+b,by dsimp only [c,b]; positivity,?_⟩
  intro records ell
  let work := (coverWithMeasuredSolver solve records ell).2
  let R := records.length
  let m := (strictRecords records).length
  let x := (R : ℝ)+1
  obtain ⟨hDict,hCalls,hSolver⟩ := coverWithMeasuredSolver_budget solve W hW hSolve records ell
  have hx1 : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg R)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hDictR : (work.dictionaryDispatches : ℝ) ≤
      42*(R : ℝ)*(1+(Nat.log2 (2*R+1) : ℝ)) := by
    have hh : (work.dictionaryDispatches : ℝ) ≤ 14*(R : ℝ)*(3*(Nat.log2 (2*R+1) : ℝ)+3) := by
      exact_mod_cast hDict
    convert hh using 1
    ring
  have hDictBound : (work.dictionaryDispatches : ℝ) ≤ c*x^(1+ε) := by
    calc
      _ ≤ 42*x*(1+(Nat.log2 (2*R+1) : ℝ)) := hDictR.trans (by dsimp only [x]; gcongr; linarith)
      _ = 42*(x*(1+(Nat.log2 (2*R+1) : ℝ))) := by ring
      _ ≤ _ := by
        dsimp only [c]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (linear_log_le_power R hε) (by norm_num)
  have hCallsR : (work.solverCalls : ℝ) ≤ 2 := by exact_mod_cast hCalls
  have hCallsBound : (work.solverCalls : ℝ) ≤ 2*x^(1+ε) :=
    hCallsR.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hx1 (by positivity)) (show (0:ℝ) ≤ 2 by norm_num))
  have hm : m ≤ R := strictRecords_length_le records
  have hcallSize1 : 13*m+1 ≤ 34*R+4 := by omega
  have hcallSize2 : 34*m+4 ≤ 34*R+4 := by omega
  have hBoth : work.solverWork ≤ 2*W (34*R+4) := by
    rw [two_mul]
    exact hSolver.trans (Nat.add_le_add (hW hcallSize1) (hW hcallSize2))
  have hBothR : (work.solverWork : ℝ) ≤ 2*(W (34*R+4) : ℝ) := by exact_mod_cast hBoth
  have hscale : ((34*R+4 : ℕ) : ℝ)+1 ≤ 39*x := by
    dsimp only [x]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) R]
  have hPower := Real.rpow_le_rpow (by positivity) hscale (show 0 ≤ 1+ε by positivity)
  have hSolveBound : (work.solverWork : ℝ) ≤ b*x^(1+ε) := by
    calc
      _ ≤ 2*(B*(((34*R+4 : ℕ) : ℝ)+1)^(1+ε)) :=
        hBothR.trans (mul_le_mul_of_nonneg_left (hLinear _) (by norm_num))
      _ ≤ 2*(B*(39*x)^(1+ε)) := by gcongr
      _ = _ := by dsimp only [b]; rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 39) hx.le]; ring
  change ((work.dictionaryDispatches + work.solverCalls + work.solverWork : ℕ) : ℝ) ≤ _
  push_cast
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add hDictBound hCallsBound) hSolveBound

end GreedyShortcuts.ChainCoverFlow.SparseInput
