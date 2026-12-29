import AssembleRawCoverHost
import GivenPreparedCoverHost

/- Local projection. The cited solver is a theorem parameter throughout. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

private def rawCompileBound (r : ℕ) : ℕ :=
  3383*r+840*r*(Nat.log 2 (2*r+1)+1)+975

private theorem rawCompileBound_le (r : ℕ) :
    rawCompileBound r ≤ 5198*((r+1)*(1+Nat.log2 (2*r+1))) := by
  let z := 1+Nat.log2 (2*r+1)
  have hz : 1 ≤ z := by dsimp only [z]; omega
  have h1 : r ≤ (r+1)*z := (Nat.le_succ r).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : r*z ≤ (r+1)*z := Nat.mul_le_mul_right _ (Nat.le_succ r)
  have h3 : 1 ≤ (r+1)*z := Nat.mul_pos (by omega) (by omega)
  unfold rawCompileBound
  rw [← Nat.log2_eq_log_two,Nat.add_comm (Nat.log2 (2*r+1)) 1,Nat.mul_assoc 840]
  change 3383*r+840*(r*z)+975 ≤ 5198*((r+1)*z)
  omega

private theorem addRawCompile_almostLinear {W : ℕ → ℕ} (hW : AlmostLinearWork W) :
    AlmostLinearWork (fun r => rawCompileBound r + W r) := by
  apply almostLinearWork_of_log_factor
  intro ε hε
  obtain ⟨B,hB,hBound⟩ := hW ε hε
  refine ⟨5198+B,by positivity,?_⟩
  intro r
  let x : ℝ := (r:ℝ)+1
  let y : ℝ := x^(1+ε)
  let z : ℝ := 1+(Nat.log2 (2*r+1):ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg r)
  have hy : x ≤ y := by
    nth_rw 1 [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hz : 1 ≤ z := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hzy : y ≤ y*z := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ y)
  have hCost : (rawCompileBound r : ℝ) ≤ 5198*(x*z) := by
    dsimp only [x,z]
    exact_mod_cast rawCompileBound_le r
  change ((rawCompileBound r + W r : ℕ) : ℝ) ≤ (5198+B)*y*z
  push_cast
  calc
    _ ≤ 5198*(x*z)+B*y := add_le_add hCost (hBound r)
    _ ≤ 5198*(y*z)+B*(y*z) := add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (by positivity)) (by norm_num))
      (mul_le_mul_of_nonneg_left hzy hB)
    _ = _ := by ring

/-- With the pinned exact solver and concrete procedure table, the raw
stage runs from the ordinary input initialization in almost-linear time.
It leaves the original label map, exact split-row tape and optimum amounts
for a later extraction continuation. -/
theorem givenNativeRawFirst_almostLinear (hFlow : MinCostFlow.MinCostFlowStatement) :
    ∃ (solver : WordRAMCostedSolver) (W : ℕ → ℕ), AlmostLinearWork W ∧
      ∀ (finish : ℕ → Stmt) (extraction : ℕ → List Stmt) (n ell : ℕ) (records : List (ℕ × ℕ))
        (rank : ℕ → ℕ), (∀ e ∈ records, e.1 ≠ e.2 → rank e.1 < rank e.2) →
        (∀ e ∈ records, e.1 < n ∧ e.2 < n) →
        let w := wordSize (10*(solver.wordConstant+1)) (nativeCoverInput n ell records)
        let s := nativeCoverSpace records.length
        let dest := nativeCoverSolverStart records.length
        ∃ (after : State) (p : Prepared) (first : List ℕ) (work : ℕ),
          Runs w (nativeCoverProgram solver finish extraction) (fun _ => false) (nativeCoverRawStage solver)
            (startState (nativeCoverRawArgs n records.length) (initMem (nativeCoverInput n ell records)) 0)
            .normal after work ∧ p.Matches records ∧ (preparedSplitRequest p ell).ReturnedOptimum first ∧
          (∀ j : Fin p.labels.size, p.label j = after.mem (s.labelsDest+after.mem (after.regs 14+j.val)) ∧
            after.regs 14+j.val < dest-1 ∧ s.labelsDest+after.mem (after.regs 14+j.val) < dest-1) ∧
          ListAt after.mem (after.regs 27) first ∧ after.regs 27+first.length < after.regs 26 ∧
          ZeroFrom after.mem (after.regs 26) ∧ after.regs 26 ≤ 3*2^(w-3) ∧
          ListAt after.mem (after.regs 22) (fieldsInput (requestFields (preparedSplitRequest p ell).externalInstance)) ∧
          after.regs 22+3*(requestFields (preparedSplitRequest p ell).externalInstance).length ≤ dest-1 ∧
          after.regs 15 = p.labels.size ∧ after.regs 24 = min ell p.labels.size ∧ work ≤ W records.length ∧
          after.mem 2 = records.length ∧ dest ≤ after.regs 26 := by
  obtain ⟨solver⟩ := givenSolver_satisfies_cover_contract hFlow
  obtain ⟨W,hW,hCall⟩ := solver.splitCallBound_almostLinear
  refine ⟨solver,fun r => rawCompileBound r+W r,addRawCompile_almostLinear hW,?_⟩
  intro finish extraction n ell records rank hRank hRange w s dest
  let b := w-3
  obtain ⟨hWidth,hRadix,hStart,hData,hGuest⟩ := nativeCoverInput_width solver.wordConstant n ell records
  change w = b+3 at hWidth
  change n^2 ≤ 2^w at hRadix
  change dest ≤ 2^b at hStart
  change 18*(13*records.length+2)^2 < 2^b at hData
  change solver.wordConstant*(2*Nat.log 2 (13*records.length+2)+8) ≤ b at hGuest
  obtain ⟨after,p,first,work,hRun,hMatch,hOpt,hLabels,hValues,hBelow,hZero,_,hTape,hTapeBelow,hSize,hK,
    hWork,hNext,hCount,hFront⟩ :=
    (nativeCoverProgram_compiler solver finish extraction).solveFirst_runs solver
      (nativeCoverProgram_solver solver finish extraction) (nativeCoverProgram_solverProc solver finish extraction)
      n ell b records rank hRank hRange (by rw [← hWidth]; exact hRadix) hStart hData hGuest
  refine ⟨after,p,first,work,?_,hMatch,hOpt,hLabels,hValues,hBelow,hZero,hNext,hTape,hTapeBelow,hSize,hK,?_,
    hCount,hFront⟩
  · rw [hWidth,nativeCoverRawStage_eq solver finish extraction]
    exact hRun
  · exact hWork.trans (Nat.add_le_add_left (hCall hMatch ell) _)

#print axioms givenNativeRawFirst_almostLinear

end GreedyShortcuts.ChainCoverFlow.SparseInput
