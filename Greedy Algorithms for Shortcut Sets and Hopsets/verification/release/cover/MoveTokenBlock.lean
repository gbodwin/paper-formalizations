import TokenSlotArithmetic

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

/-- Move a complete tree in one source slot into the destination
directory by a carry, then clear the source slot. -/
def moveTokenBlock (insertProc : ℕ) : Stmt :=
  .call 3 insertProc [.reg 1,.load (.reg 0),.reg 2] ;;
  .store (.reg 0) (.const 0) ;;
  .ret (.reg 3)

theorem moveTokenBlock_runs {w k src dest h base past root pos insertProc joinProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} {tokens : List (Fin k)}
    (slots : List (Option (TokenBlockRef k)))
    (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hSrc : mem src = root) (hIncoming : TokenBlockAt k mem base past h root tokens)
    (hSlots : TokenSlotsAt mem base past dest h slots)
    (hCapacity : (tokenSlotContents slots).card+2^h < 2^(h+slots.length))
    (hApart : src < dest ∨ dest+slots.length ≤ src)
    (hSrcBelow : src < base) (hSeparate : dest+slots.length ≤ base)
    (hBase : base ≤ past) (hPast : 0 < past) (hFit : past+2*slots.length < 2^w) :
    ∃ (after : State) (next work : ℕ) (out : List (Option (TokenBlockRef k))),
      Runs w host bits (moveTokenBlock insertProc) (startState [src,dest,past] mem pos) (.returned next) after work ∧
      after.mem src = 0 ∧ TokenSlotsAt after.mem base next dest h out ∧ out.length = slots.length ∧
      tokenSlotContents out = (tokens : Multiset (Fin k))+tokenSlotContents slots ∧
      past ≤ next ∧ next ≤ past+2*slots.length ∧
      (∀ a, a ≠ src → (a < dest ∨ dest+slots.length ≤ a) → (a < past ∨ next ≤ a) → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 36*slots.length+21 := by
  obtain ⟨carried,next,work,out,hRun,hOut,hLength,hBag,hNext,hAllocated,hFrame,hPos,hWork⟩ :=
    insertTokenBlock_runs (host := host) (bits := bits) (pos := pos) slots hInsert hJoin hSlots hIncoming
      (hSlots.hasFree hCapacity) hSeparate hBase hPast hFit
  let started := startState [src,dest,past] mem pos
  let called := {carried with regs := Function.update started.regs 3 next}
  let after := {called with mem := Function.update called.mem src 0}
  have hInvoke : Runs w host bits (.call 3 insertProc [.reg 1,.load (.reg 0),.reg 2]) started .normal called (work+5) := by
    refine runs_call_iff.mpr ⟨[dest,root,past],_,.returned next,carried,work,?_,hInsert,hRun,rfl,rfl,?_⟩
    · simp [evalArgs,Expr.eval,started,startState,hSrc]
    · simp [argsSize,Expr.size]
      omega
  have hStore : Runs w host bits (.store (.reg 0) (.const 0)) called .normal after 3 :=
    runs_store_iff.mpr ⟨src,0,by simp [Expr.eval,called,started,startState],
      by simp [Expr.eval],rfl,rfl,rfl⟩
  have hRet : Runs w host bits (.ret (.reg 3)) after (.returned next) after 2 :=
    runs_ret_iff.mpr ⟨next,by simp [Expr.eval,after,called],rfl,rfl,rfl⟩
  have hTail : Runs w host bits (.store (.reg 0) (.const 0) ;; .ret (.reg 3)) called (.returned next) after 6 :=
    runs_seq_iff.mpr (Or.inr ⟨after,3,2,hStore,hRet,rfl⟩)
  have hKept (a : ℕ) (ha : a ≠ src) : after.mem a = carried.mem a := Function.update_of_ne ha _ _
  refine ⟨after,next,work+12,out,?_,by simp [after],?_,hLength,hBag,hNext,hAllocated,?_,hPos,by omega⟩
  · exact runs_seq_iff.mpr (Or.inr ⟨called,work+5,6,hInvoke,hTail,by omega⟩)
  · exact hOut.frame le_rfl (fun a ha hb => hKept a (by rw [hLength] at hb; omega))
      (fun a ha _ => hKept a (by omega))
  · exact fun a ha hb hc => (hKept a ha).trans (hFrame a hb hc)

end GreedyShortcuts.ChainCoverFlow.SparseInput
