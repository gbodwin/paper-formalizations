import BuildFirstSplitTapes
import IndexTopologicalOrder

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

/-- First-solver field count, including both dimensions and all supplies. -/
def firstRequestFieldCount (n m : ℕ) : ℕ := 34*n+5*m+9

private def recoverEdgeCount : Expr :=
  .bin .div (.bin .sub (.reg 3) (.reg 16)) (.const 2)

private def calculateFirstFields : Expr :=
  .bin .add (.bin .add (.bin .mul (.const 34) (.reg 15)) (.bin .mul (.const 5) (.reg 19))) (.const 9)

private def placeFirstRequest (ellAt : ℕ) : Stmt :=
  .assign 19 recoverEdgeCount ;;
  .assign 20 (.bin .add (.reg 18) (.reg 15)) ;;
  .assign 21 calculateFirstFields ;;
  .assign 22 (.bin .add (.reg 20) (.reg 21)) ;;
  .assign 23 (.bin .add (.reg 22) (.bin .mul (.const 3) (.reg 21))) ;;
  .assign 24 (.load (.const ellAt))

private def clipPathCount : Stmt :=
  .cond (.bin .lt (.reg 15) (.reg 24)) (.assign 24 (.reg 15)) .nop

/-- Recover actual edge count, place both tapes after the ranks, and clip
the original requested path count read from an untouched header word. -/
def allocateFirstRequest (ellAt : ℕ) : Stmt :=
  placeFirstRequest ellAt ;; clipPathCount

theorem allocateFirstRequest_runs {w ellAt ell n m cursor table : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State}
    (h3 : st.regs 3 = cursor+2*m) (h15 : st.regs 15 = n)
    (h16 : st.regs 16 = cursor) (h18 : st.regs 18 = table)
    (hRead : st.mem ellAt = ell) (hHeader : ellAt < 2^w)
    (hOrder : cursor+2*m ≤ table)
    (hFit : table+n+4*firstRequestFieldCount n m < 2^w) :
    let count := firstRequestFieldCount n m
    let mags := table+n
    let tape := mags+count
    let dest := tape+3*count
    ∃ after work, Runs w host bits (allocateFirstRequest ellAt) st .normal after work ∧
      after.mem = st.mem ∧ after.pos = st.pos ∧
      after.regs 19 = m ∧ after.regs 20 = mags ∧ after.regs 21 = count ∧
      after.regs 22 = tape ∧ after.regs 23 = dest ∧ after.regs 24 = min ell n ∧
      (∀ i, i < 19 → after.regs i = st.regs i) ∧ work ≤ 45 := by
  let count := firstRequestFieldCount n m
  let mags := table+n
  let tape := mags+count
  let dest := tape+3*count
  have hTwo : 2 < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hThree : 3 < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hFive : 5 < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hNine : 9 < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hThirtyFour : 34 < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hM : m < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hDifference : cursor+2*m-cursor = 2*m := by omega
  have hDouble : 2*m < 2^w := by omega
  have hDivide : 2*m/2 = m := by omega
  have hNMul : 34*n < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hMMul : 5*m < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hSum : 34*n+5*m < 2^w := by dsimp [firstRequestFieldCount] at hFit; omega
  have hCount : count < 2^w := by dsimp [count] at *; omega
  have hMags : mags < 2^w := by dsimp [mags]; omega
  have hTape : tape < 2^w := by dsimp [tape,mags,count]; omega
  have hTimes : 3*count < 2^w := by dsimp [count] at *; omega
  have hDest : dest < 2^w := by dsimp [dest,tape,mags,count]; omega
  let first := Function.update (Function.update st.regs 19 m) 20 mags
  let middle := Function.update (Function.update first 21 count) 22 tape
  let placed := Function.update middle 23 dest
  let beforeClip := {st with regs := Function.update placed 24 ell}
  have hPlace : Runs w host bits (placeFirstRequest ellAt) st .normal beforeClip 38 := by
    refine ⟨6,?_⟩
    simp [placeFirstRequest,recoverEdgeCount,calculateFirstFields,exec,Expr.eval,Expr.size,BinOp.eval,
      h3,h15,h16,h18,hRead,hHeader,hTwo,hThree,hFive,hNine,hThirtyFour,hM,hDifference,hDouble,hDivide,
      hNMul,hMMul,hSum,← show count = 34*n+5*m+9 from rfl,hCount,hMags,hTape,hTimes,hDest,
      beforeClip,placed,middle,first,← show mags = table+n from rfl,
      ← show tape = mags+count from rfl,← show dest = tape+3*count from rfl]
  let after := {st with regs := Function.update placed 24 (min ell n)}
  have hKeep (i : ℕ) (hi : i < 19) : after.regs i = st.regs i := by
    simp only [after,placed,middle,first,Function.update_of_ne (show i ≠ 24 by omega),
      Function.update_of_ne (show i ≠ 23 by omega),Function.update_of_ne (show i ≠ 22 by omega),
      Function.update_of_ne (show i ≠ 21 by omega),Function.update_of_ne (show i ≠ 20 by omega),
      Function.update_of_ne (show i ≠ 19 by omega)]
  rcases lt_or_ge n ell with hSmall | hSmall
  · have hm : min ell n = n := min_eq_right hSmall.le
    have hClip : Runs w host bits clipPathCount beforeClip .normal after 6 := by
      refine runs_cond_iff.mpr ⟨1,2,?_,?_,rfl⟩
      · simp [Expr.eval,BinOp.eval,beforeClip,placed,middle,first,h15,hSmall,show 1 < 2^w by omega]
      · refine ⟨1,?_⟩
        simp [exec,Expr.eval,Expr.size,beforeClip,after,placed,middle,first,h15,hm,Function.update_idem]
    refine ⟨after,45,runs_seq_iff.mpr (Or.inr ⟨beforeClip,38,6,hPlace,hClip,rfl⟩),rfl,rfl,
      ?_,?_,?_,?_,?_,?_,hKeep,by decide⟩
    all_goals simp [after,placed,middle,first] <;> rfl
  · have hm : min ell n = ell := min_eq_left hSmall
    have hSame : after = beforeClip := by simp [after,beforeClip,hm]
    have hClip : Runs w host bits clipPathCount beforeClip .normal after 5 := by
      refine runs_cond_iff.mpr ⟨0,1,?_,?_,rfl⟩
      · simp [Expr.eval,BinOp.eval,beforeClip,placed,middle,first,h15,not_lt_of_ge hSmall,
          show 0 < 2^w by omega]
      · rw [hSame]
        exact ⟨1,rfl⟩
    refine ⟨after,44,runs_seq_iff.mpr (Or.inr ⟨beforeClip,38,5,hPlace,hClip,rfl⟩),rfl,rfl,
      ?_,?_,?_,?_,?_,?_,hKeep,by decide⟩
    all_goals simp [after,placed,middle,first] <;> rfl

end GreedyShortcuts.ChainCoverFlow.SparseInput
