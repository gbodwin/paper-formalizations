import MeasuredSolverBridge
import GreedyShortcuts.ChainCoverAlmostLinear

/-! Specialize the pinned solver's word-step bound to the literal
packed requests and derive the monotone budget needed by the wrapper. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open Finset Filter Topology PriceInput

private noncomputable def rowTime (K : ℝ) (ε : ℕ → ℝ) (m : ℕ) : ℝ :=
  max K 0 * ((m : ℝ)+1) + ((m : ℝ)+2)^(1+ε m)*Real.log ((m : ℝ)+3)*Real.log 3

private theorem timeBound_le_rowTime {n : ℕ} (q : Request n) (K : ℝ) (ε : ℕ → ℝ)
    (hDim : n ≤ q.arcs.length+1) (hData : q.DataBound (q.arcs.length+1) 1) :
    MinCostFlow.timeBound K ε q.externalInstance ≤ rowTime K ε q.arcs.length := by
  obtain ⟨hCap,hCost⟩ := q.externalInstance_dataBound hData
  unfold MinCostFlow.timeBound rowTime
  rw [q.externalInstance_rows]
  have hN : (q.externalInstance.n : ℝ) ≤ (q.arcs.length : ℝ)+1 := by
    change (n : ℝ) ≤ _
    exact_mod_cast hDim
  have hCapacity : Real.log ((q.externalInstance.maxCapacity : ℝ)+2) ≤
      Real.log ((q.arcs.length : ℝ)+3) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show q.externalInstance.maxCapacity+2 ≤ q.arcs.length+3 by omega)
  have hCostBound : Real.log ((q.externalInstance.maxCost : ℝ)+2) ≤ Real.log 3 := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show q.externalInstance.maxCost+2 ≤ 3 by omega)
  have hLogM : 0 ≤ Real.log ((q.arcs.length : ℝ)+3) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q.arcs.length])
  have hLogC : 0 ≤ Real.log ((q.externalInstance.maxCost : ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q.externalInstance.maxCost])
  apply add_le_add
  · exact mul_le_mul (le_max_left _ _) hN (Nat.cast_nonneg _) (le_max_right _ _)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hCapacity (by positivity)) hCostBound
      hLogC (by positivity)

private theorem rowTime_polynomial (K : ℝ) (ε : ℕ → ℝ) (hLimit : Tendsto ε atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, rowTime K ε m ≤ B*((m : ℝ)+1)^(1+η) := by
  let delta := η/2
  have hδ : 0 < delta := by dsimp only [delta]; positivity
  have he : ∀ᶠ m in atTop, ε m < delta := hLimit.eventually (gt_mem_nhds hδ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  let initial := ∑ j ∈ range M, ((j : ℝ)+2)^(1+ε j)
  have hInitial : 0 ≤ initial := sum_nonneg (fun _ _ => by positivity)
  let C := initial+2^(1+delta)
  let L := 3^delta/delta
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨max K 0+C*L*Real.log 3,by positivity,?_⟩
  intro m
  let x := (m : ℝ)+1
  have hx1 : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hPower : ((m : ℝ)+2)^(1+ε m) ≤ C*x^(1+delta) := by
    by_cases hm : m < M
    · have hsum : ((m : ℝ)+2)^(1+ε m) ≤ initial :=
        single_le_sum (f := fun j : ℕ => ((j : ℝ)+2)^(1+ε j))
          (fun _ _ => by positivity) (mem_range.mpr hm)
      calc
        _ ≤ initial := hsum
        _ ≤ C := le_add_of_nonneg_right (by positivity)
        _ ≤ _ := le_mul_of_one_le_right hC (Real.one_le_rpow hx1 (by positivity))
    · have hb : (m : ℝ)+2 ≤ 2*x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
      calc
        _ ≤ ((m : ℝ)+2)^(1+delta) := Real.rpow_le_rpow_of_exponent_le
          (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (by linarith [hM m (Nat.le_of_not_gt hm)])
        _ ≤ (2*x)^(1+delta) := Real.rpow_le_rpow (by positivity) hb (by positivity)
        _ = 2^(1+delta)*x^(1+delta) := Real.mul_rpow (by norm_num) hx.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hInitial) (by positivity)
  have hLog : Real.log ((m : ℝ)+3) ≤ L*x^delta := by
    let y := (m : ℝ)+3
    have hy : 0 < y := by dsimp only [y]; positivity
    have hb : y ≤ 3*x := by dsimp only [y,x]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy delta)
    rw [Real.log_rpow hy] at h
    calc
      _ ≤ y^delta/delta := (le_div_iff₀ hδ).mpr (by linarith)
      _ ≤ (3*x)^delta/delta := div_le_div_of_nonneg_right (Real.rpow_le_rpow hy.le hb hδ.le) hδ.le
      _ = _ := by dsimp only [L]; rw [Real.mul_rpow (by norm_num) hx.le]; ring
  have hLinear : x ≤ x^(1+η) := by
    nth_rw 1 [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  unfold rowTime
  change max K 0*x + ((m : ℝ)+2)^(1+ε m)*Real.log ((m : ℝ)+3)*Real.log 3 ≤ _
  calc
    _ ≤ max K 0*x^(1+η) + (C*x^(1+delta))*(L*x^delta)*Real.log 3 := by
      apply add_le_add (mul_le_mul_of_nonneg_left hLinear (le_max_right _ _))
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      exact mul_le_mul hPower hLog (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))
        (by positivity)
    _ = max K 0*x^(1+η) + C*L*Real.log 3*(x^(1+delta)*x^delta) := by ring
    _ = _ := by
      change _ = (max K 0+C*L*Real.log 3)*x^(1+η)
      rw [← Real.rpow_add hx,show 1+delta+delta = 1+η by dsimp only [delta]; ring]
      ring

private noncomputable def rowWork (K : ℝ) (ε : ℕ → ℝ) (m : ℕ) : ℕ :=
  (range (m+1)).sup (fun j => ⌈rowTime K ε j⌉₊)

private theorem rowWork_mono (K : ℝ) (ε : ℕ → ℝ) : Monotone (rowWork K ε) := by
  intro m r h
  exact sup_mono (range_mono (Nat.add_le_add_right h 1))

private theorem rowWork_almostLinear (K : ℝ) (ε : ℕ → ℝ) (hLimit : Tendsto ε atTop (𝓝 0)) :
    AlmostLinearWork (rowWork K ε) := by
  intro η hη
  obtain ⟨B,hB,hAll⟩ := rowTime_polynomial K ε hLimit η hη
  refine ⟨B+1,by positivity,?_⟩
  intro m
  let z := ((m : ℝ)+1)^(1+η)
  have hz : 1 ≤ z := Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg m)) (by positivity)
  have hMax : rowWork K ε m ≤ ⌈B*z⌉₊ := by
    apply Finset.sup_le
    intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    apply Nat.ceil_mono
    exact (hAll j).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hjm 1) (by positivity)) hB)
  have hRound : (⌈B*z⌉₊ : ℝ) ≤ B*z+1 := by
    have hf := Nat.floor_le (show 0 ≤ B*z by positivity)
    have hc : (⌈B*z⌉₊ : ℝ) ≤ (⌊B*z⌋₊ : ℝ)+1 := by exact_mod_cast Nat.ceil_le_floor_add_one (B*z)
    exact hc.trans (by linarith)
  exact (show (rowWork K ε m : ℝ) ≤ (⌈B*z⌉₊ : ℝ) by exact_mod_cast hMax).trans
    (hRound.trans (by change B*z+1 ≤ (B+1)*z; rw [add_mul,one_mul]; linarith))

/-- The realized steps on the generated packed requests fit the work
interface of the checked cover wrapper. -/
theorem WordRAMCostedSolver.almostLinear_work (solver : WordRAMCostedSolver) :
    ∃ W : ℕ → ℕ, Monotone W ∧ AlmostLinearWork W ∧
      ∀ {n} (q : Request n), n ≤ q.arcs.length+1 → q.DataBound (q.arcs.length+1) 1 →
        (solver.solve q).2 ≤ W q.arcs.length := by
  let K := solver.timeConstant
  let ε := solver.exponent
  refine ⟨rowWork K ε,rowWork_mono K ε,rowWork_almostLinear K ε solver.exponent_tendsto,?_⟩
  intro n q hDim hData
  obtain ⟨_,_,_,_,hTime⟩ := solver.realization q
  have hBound := hTime.trans (timeBound_le_rowTime q K ε hDim hData)
  have hCeil : (solver.solve q).2 ≤ ⌈rowTime K ε q.arcs.length⌉₊ := by
    exact_mod_cast hBound.trans (Nat.le_ceil _)
  exact hCeil.trans (le_sup (f := fun j => ⌈rowTime K ε j⌉₊) (mem_range.mpr (Nat.lt_succ_self _)))

end GreedyShortcuts.ChainCoverFlow.SparseInput
