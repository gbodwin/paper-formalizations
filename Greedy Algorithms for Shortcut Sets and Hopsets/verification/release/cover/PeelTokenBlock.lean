import TokenSlotArithmetic

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

private def leafLeft : Expr := .load (.reg 2)
private def leafRight : Expr := .load (.bin .add (.reg 2) (.const 1))
private def upperSlot (r : ℕ) : Expr := .bin .add (.reg r) (.reg 3)

private def takeFromLeft : Stmt :=
  .store (upperSlot 1) leafRight ;; .assign 2 leafLeft

private def takeEntireLeft : Stmt :=
  .store (upperSlot 0) leafLeft ;;
  .store (upperSlot 1) leafRight ;;
  .assign 4 (.const 0)

private def takeFromRight : Stmt :=
  .store (upperSlot 0) leafLeft ;;
  .assign 2 leafRight ;;
  .assign 4 (.bin .sub (.reg 4) (.reg 5))

/-- Peel one complete level from a proper token block split. Registers
zero and one address the two partial directories. Register two points to
the block and registers three and four hold its height and requested mass. -/
def peelTokenBlock : Stmt :=
  .assign 3 (.bin .sub (.reg 3) (.const 1)) ;;
  .assign 5 (.bin .shiftLeft (.const 1) (.reg 3)) ;;
  .cond (.bin .lt (.reg 4) (.reg 5)) takeFromLeft
    (.cond (.bin .eq (.reg 4) (.reg 5)) takeEntireLeft takeFromRight)

theorem peelTokenBlock_runs {w leftSlots rightSlots root left right d q : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State}
    (h0 : st.regs 0 = leftSlots) (h1 : st.regs 1 = rightSlots) (h2 : st.regs 2 = root)
    (h3 : st.regs 3 = d+1) (h4 : st.regs 4 = q)
    (hReadLeft : st.mem root = left) (hReadRight : st.mem (root+1) = right)
    (hL : leftSlots+d < rightSlots) (hR : rightSlots+d < root)
    (hRoot : root+1 < 2^w) (hCap : 2^(d+1) < 2^w) (hQ : q < 2^(d+1)) :
    let half := 2^d
    ∃ after work, Runs w host bits peelTokenBlock st .normal after work ∧
      after.mem = (if q < half then Function.update st.mem (rightSlots+d) right
        else if q = half then Function.update (Function.update st.mem (leftSlots+d) left) (rightSlots+d) right
        else Function.update st.mem (leftSlots+d) left) ∧
      after.regs 0 = leftSlots ∧ after.regs 1 = rightSlots ∧ after.regs 3 = d ∧
      after.regs 2 = (if q < half then left else if q = half then root else right) ∧
      after.regs 4 = (if q < half then q else q-half) ∧ after.pos = st.pos ∧ work ≤ 36 := by
  change ∃ after work, Runs w host bits peelTokenBlock st .normal after work ∧
    after.mem = (if q < 2^d then Function.update st.mem (rightSlots+d) right
      else if q = 2^d then Function.update (Function.update st.mem (leftSlots+d) left) (rightSlots+d) right
      else Function.update st.mem (leftSlots+d) left) ∧
    after.regs 0 = leftSlots ∧ after.regs 1 = rightSlots ∧ after.regs 3 = d ∧
    after.regs 2 = (if q < 2^d then left else if q = 2^d then root else right) ∧
    after.regs 4 = (if q < 2^d then q else q-2^d) ∧ after.pos = st.pos ∧ work ≤ 36
  have hHalfPos : 0 < 2^d := Nat.two_pow_pos _
  have hPow : 2^(d+1) = 2^d*2 := by rw [pow_succ]
  have hHalf : 2^d < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  have hZero : 0 < 2^w := by omega
  have hDepth : d < 2^w := Nat.lt_two_pow_self.trans hHalf
  have hLFit : leftSlots+d < 2^w := by omega
  have hRFit : rightSlots+d < 2^w := by omega
  let regs := Function.update (Function.update st.regs 3 d) 5 (2^d)
  let prep := {st with regs := regs}
  have hNL : root ≠ leftSlots+d := by omega
  have hNR : root ≠ rightSlots+d := by omega
  have hSideL : root+1 ≠ leftSlots+d := by omega
  by_cases hLess : q < 2^d
  · let after := {prep with mem := Function.update st.mem (rightSlots+d) right, regs := Function.update regs 2 left}
    refine ⟨after,26,⟨5,?_⟩,?_,?_,?_,?_,?_,?_,rfl,by decide⟩
    · simp [peelTokenBlock,takeFromLeft,upperSlot,leafLeft,leafRight,exec,Expr.eval,BinOp.eval,Expr.size,
        prep,regs,after,h1,h2,h3,h4,hReadLeft,hReadRight,hOne,hHalf,hDepth,Nat.shiftLeft_eq,
        hLess,hRFit,hRoot,hNR]
    all_goals simp [after,regs,h0,h1,h4,hLess]
  · by_cases hEqual : q = 2^d
    · let stored := Function.update (Function.update st.mem (leftSlots+d) left) (rightSlots+d) right
      let changed := Function.update regs 4 0
      let after := {prep with mem := stored, regs := changed}
      refine ⟨after,36,⟨7,?_⟩,?_,?_,?_,?_,?_,?_,rfl,by decide⟩
      · simp [peelTokenBlock,takeEntireLeft,upperSlot,leafLeft,leafRight,exec,Expr.eval,BinOp.eval,Expr.size,
          prep,regs,after,stored,changed,h0,h1,h2,h3,h4,hReadLeft,hReadRight,hOne,hZero,hHalf,hDepth,Nat.shiftLeft_eq,
          hEqual,hLFit,hRFit,hRoot,hSideL]
      all_goals simp [after,stored,changed,regs,h0,h1,h2,hEqual]
    · let stored := Function.update st.mem (leftSlots+d) left
      let changed := Function.update (Function.update regs 2 right) 4 (q-2^d)
      let after := {prep with mem := stored, regs := changed}
      have hDelta : q-2^d < 2^w := by omega
      refine ⟨after,35,⟨7,?_⟩,?_,?_,?_,?_,?_,?_,rfl,by decide⟩
      · simp [peelTokenBlock,takeFromRight,upperSlot,leafLeft,leafRight,exec,Expr.eval,BinOp.eval,Expr.size,
          prep,regs,after,stored,changed,h0,h2,h3,h4,hReadLeft,hReadRight,hOne,hZero,hHalf,hDepth,Nat.shiftLeft_eq,
          hLess,hEqual,hLFit,hRoot,hSideL,hDelta]
      all_goals simp [after,stored,changed,regs,h0,h1,hLess,hEqual]

end GreedyShortcuts.ChainCoverFlow.SparseInput
