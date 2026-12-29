import InsertTokenBlock

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

private def nextTokenSlot : Stmt :=
  .assign 0 (.bin .add (.reg 0) (.const 1)) ;;
  .assign 1 (.bin .sub (.reg 1) (.const 1)) ;;
  .assign 2 (.bin .add (.reg 2) (.const 1))

private def foundToken (pickProc : ℕ) : Stmt :=
  .call 4 pickProc [.reg 3,.reg 2] ;;
  .ret (.bin .add (.reg 4) (.const 1))

private def scanTokenSlot (pickProc : ℕ) : Stmt :=
  .assign 3 (.load (.reg 0)) ;; .cond (.reg 3) (foundToken pickProc) nextTokenSlot

private def scanTokenDirectory (pickProc : ℕ) : Stmt := .loop (.reg 1) (scanTokenSlot pickProc)

/-- Read a path identifier from the first occupied slot, or return zero for an
empty directory. A present token is encoded by its identifier plus one. -/
def pickDirectoryToken (pickProc : ℕ) : Stmt :=
  scanTokenDirectory pickProc ;; .ret (.const 0)

def tokenOwnerWord {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some i => i.val+1

private def scanOutcome {k : ℕ} : Option (Fin k) → Outcome
  | none => .normal
  | some i => .returned (i.val+1)

set_option maxHeartbeats 650000 in
private theorem scanTokenDirectory_runs {w k base past addr level pickProc : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} (slots : List (Option (TokenBlockRef k)))
    (hPick : host.procs[pickProc]? = some pickTokenRoot)
    (hSlots : TokenSlotsAt st.mem base past addr level slots)
    (hArgs : st.regs 0 = addr ∧ st.regs 1 = slots.length ∧ st.regs 2 = level)
    (hAddr : addr+slots.length < 2^w) (hLevel : level+slots.length < 2^w)
    (hK : k < 2^w) (hOne : 1 < 2^w) :
    ∃ (after : State) (work : ℕ) (chosen : Option (Fin k)),
      Runs w host bits (scanTokenDirectory pickProc) st (scanOutcome chosen) after work ∧
      (match chosen with
        | none => tokenSlotContents slots = 0
        | some i => i ∈ tokenSlotContents slots) ∧
      after.mem = st.mem ∧ after.pos = st.pos ∧ work ≤ 34*slots.length+10*level+16 := by
  induction slots generalizing addr level st with
  | nil =>
    exact ⟨st,2,none,runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hArgs.2.1],rfl,rfl,rfl⟩),
      rfl,rfl,rfl,by simp⟩
  | cons slot slots ih =>
    have hSize : (slot::slots).length = slots.length+1 := rfl
    have hNonzero : (slot::slots).length ≠ 0 := by simp
    have hAddrWord : addr < 2^w := by omega
    have hLevelWord : level < 2^w := by omega
    cases slot with
    | none =>
      obtain ⟨hZero,hTail⟩ := hSlots
      let read := {st with regs := Function.update st.regs 3 0}
      let regs := Function.update (Function.update read.regs 0 (addr+1)) 1 slots.length
      let after := {st with regs := Function.update regs 2 (level+1)}
      have hAddr' : addr+1 < 2^w := by omega
      have hLevel' : level+1 < 2^w := by omega
      have hLen : slots.length < 2^w := by omega
      have hStep : Runs w host bits (scanTokenSlot pickProc) st .normal after 20 := by
        exact ⟨6,by simp [scanTokenSlot,nextTokenSlot,exec,Expr.eval,BinOp.eval,Expr.size,
          read,regs,after,hArgs.1,hArgs.2.1,hArgs.2.2,hZero,hAddr',hLevel',hOne,hLen]⟩
      obtain ⟨done,work,chosen,hRun,hSound,hMem,hPos,hCost⟩ :=
        ih (st := after) hTail ⟨by simp [after,regs],by simp [after,regs],by simp [after]⟩ (by omega) (by omega)
      refine ⟨done,work+22,chosen,?_,?_,hMem,hPos,by omega⟩
      · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨(none::slots).length,after,20,work,
          by simp only [Expr.eval,hArgs.2.1],hNonzero,hStep,hRun,by simp [Expr.size]; omega⟩))
      · cases chosen <;> exact hSound
    | some block =>
      obtain ⟨hRoot,hBlock,_⟩ := hSlots
      have hNZ : block.root ≠ 0 := Nat.ne_of_gt hBlock.nonzero
      obtain ⟨picked,token,hRun,hToken,hMem,hPos⟩ :=
        pickTokenRoot_runs (host := host) (bits := bits) (pos := st.pos) hBlock hK hLevelWord hOne
      let loaded := {st with regs := Function.update st.regs 3 block.root}
      let called := {picked with regs := Function.update loaded.regs 4 token.val}
      have hRead : Runs w host bits (.assign 3 (.load (.reg 0))) st .normal loaded 3 :=
        runs_assign_iff.mpr ⟨_,by simp [Expr.eval,hArgs.1,hRoot],rfl,rfl,rfl⟩
      have hCall : Runs w host bits (.call 4 pickProc [.reg 3,.reg 2]) loaded .normal called
          (10*level+10) := by
        refine runs_call_iff.mpr ⟨[block.root,level],_,.returned token.val,picked,10*level+7,?_,
          hPick,hRun,rfl,rfl,by simp [Expr.size,argsSize]; omega⟩
        simp [evalArgs,Expr.eval,loaded,hArgs.2.2]
      have hValue : token.val+1 < 2^w := (Nat.succ_le_of_lt token.isLt).trans_lt hK
      have hRet : Runs w host bits (.ret (.bin .add (.reg 4) (.const 1))) called
          (.returned (token.val+1)) called 4 :=
        runs_ret_iff.mpr ⟨_,by simp [Expr.eval,BinOp.eval,called,hOne,hValue],rfl,rfl,rfl⟩
      have hFound : Runs w host bits (foundToken pickProc) loaded (.returned (token.val+1)) called (10*level+15) :=
        runs_seq_iff.mpr (Or.inr ⟨called,10*level+10,4,hCall,hRet,by omega⟩)
      have hBranch : Runs w host bits (.cond (.reg 3) (foundToken pickProc) nextTokenSlot)
          loaded (.returned (token.val+1)) called (10*level+17) :=
        runs_cond_iff.mpr ⟨block.root,10*level+15,by simp [Expr.eval,loaded],
          by simpa only [hNZ,ite_false] using hFound,by simp [Expr.size]; omega⟩
      have hBody : Runs w host bits (scanTokenSlot pickProc) st (.returned (token.val+1)) called (10*level+21) :=
        runs_seq_iff.mpr (Or.inr ⟨loaded,3,10*level+17,hRead,hBranch,by omega⟩)
      refine ⟨called,10*level+23,some token,?_,?_,hMem,hPos,by omega⟩
      · exact runs_loop_iff.mpr (Or.inr (Or.inl ⟨(some block::slots).length,token.val+1,10*level+21,
          by simp only [Expr.eval,hArgs.2.1],hNonzero,hBody,rfl,by simp [Expr.size]; omega⟩))
      · apply Multiset.mem_add.mpr
        left
        change token ∈ block.members
        cases hc : block.members with
        | nil => simp [hc] at hToken
        | cons i rest =>
          simp only [hc,List.head?_cons,Option.some.injEq] at hToken
          exact List.mem_cons.mpr (Or.inl hToken.symm)

theorem pickDirectoryToken_runs {w k base past addr pickProc pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ} (slots : List (Option (TokenBlockRef k)))
    (hPick : host.procs[pickProc]? = some pickTokenRoot)
    (hSlots : TokenSlotsAt mem base past addr 0 slots)
    (hAddr : addr+slots.length < 2^w) (hLevel : slots.length < 2^w)
    (hK : k < 2^w) (hOne : 1 < 2^w) :
    ∃ (after : State) (work : ℕ) (chosen : Option (Fin k)),
      Runs w host bits (pickDirectoryToken pickProc) (startState [addr,slots.length,0] mem pos)
        (.returned (tokenOwnerWord chosen)) after work ∧
      (match chosen with
        | none => tokenSlotContents slots = 0
        | some i => i ∈ tokenSlotContents slots) ∧
      after.mem = mem ∧ after.pos = pos ∧ work ≤ 34*slots.length+19 := by
  obtain ⟨after,work,chosen,hRun,hSound,hMem,hPos,hCost⟩ :=
    scanTokenDirectory_runs (addr := addr) (level := 0) (bits := bits)
      (st := startState [addr,slots.length,0] mem pos) slots hPick hSlots ⟨rfl,rfl,rfl⟩
      hAddr (by simpa only [zero_add] using hLevel) hK hOne
  cases chosen with
  | none =>
    have hRet : Runs w host bits (.ret (.const 0)) after (.returned 0) after 2 :=
      runs_ret_iff.mpr ⟨_,by simp [Expr.eval],rfl,rfl,rfl⟩
    exact ⟨after,work+3,none,runs_seq_iff.mpr (Or.inr ⟨after,work,2,hRun,hRet,by omega⟩),
      hSound,hMem,hPos,by omega⟩
  | some token =>
    exact ⟨after,work+1,some token,runs_seq_iff.mpr (Or.inl ⟨token.val+1,work,hRun,rfl,rfl⟩),
      hSound,hMem,hPos,by omega⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
