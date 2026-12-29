import CoverTokenBlocks
import Mathlib.Data.Multiset.Basic

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

structure TokenBlockRef (k : ℕ) where
  root : ℕ
  members : List (Fin k)

/-- Slot j holds a complete tree of height j or the null word. The
tree region follows the slot region. -/
def TokenSlotsAt {k : ℕ} (mem : ℕ → ℕ) (base past : ℕ) :
    ℕ → ℕ → List (Option (TokenBlockRef k)) → Prop
  | _,_,[] => True
  | addr,h,none::rest => mem addr = 0 ∧ TokenSlotsAt mem base past (addr+1) (h+1) rest
  | addr,h,some block::rest => mem addr = block.root ∧
      TokenBlockAt k mem base past h block.root block.members ∧
      TokenSlotsAt mem base past (addr+1) (h+1) rest

def tokenSlotContents {k : ℕ} : List (Option (TokenBlockRef k)) → Multiset (Fin k)
  | [] => 0
  | none::rest => tokenSlotContents rest
  | some block::rest => (block.members : Multiset (Fin k))+tokenSlotContents rest

theorem TokenSlotsAt.frame {k base past next addr h : ℕ} {mem after : ℕ → ℕ}
    {slots : List (Option (TokenBlockRef k))} (hSlots : TokenSlotsAt mem base past addr h slots)
    (hNext : past ≤ next) (hSlot : ∀ a, addr ≤ a → a < addr+slots.length → after a = mem a)
    (hTree : ∀ a, base ≤ a → a < past → after a = mem a) :
    TokenSlotsAt after base next addr h slots := by
  induction slots generalizing addr h with
  | nil => trivial
  | cons head rest ih =>
    have hKeep := hSlot addr le_rfl (by simp)
    cases head with
    | none =>
      obtain ⟨hValue,hTail⟩ := hSlots
      exact ⟨hKeep.trans hValue,ih hTail (fun a ha hb => hSlot a (by omega) (by simp; omega))⟩
    | some block =>
      obtain ⟨hValue,hBlock,hTail⟩ := hSlots
      exact ⟨hKeep.trans hValue,hBlock.frame hNext hTree,
        ih hTail (fun a ha hb => hSlot a (by omega) (by simp; omega))⟩

private def useEmptyTokenSlot : Stmt := .store (.reg 0) (.reg 1) ;; .ret (.reg 2)

private def carryTokenBlock (self joinProc : ℕ) : Stmt :=
  .call 3 joinProc [.reg 2,.load (.reg 0),.reg 1] ;;
  .store (.reg 0) (.const 0) ;;
  .call 4 self [.bin .add (.reg 0) (.const 1),.reg 2,.reg 3] ;;
  .ret (.reg 4)

/-- Insert a block with a binary carry. Register zero is the first
candidate slot, one the incoming block and two the first free tree address. -/
def insertTokenBlock (self joinProc : ℕ) : Stmt :=
  .cond (.load (.reg 0)) (carryTokenBlock self joinProc) useEmptyTokenSlot

theorem insertTokenBlock_runs {w k addr h base past root pos self joinProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} {tokens : List (Fin k)}
    (slots : List (Option (TokenBlockRef k)))
    (hProc : host.procs[self]? = some (insertTokenBlock self joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hSlots : TokenSlotsAt mem base past addr h slots)
    (hRoot : TokenBlockAt k mem base past h root tokens)
    (hFree : none ∈ slots) (hSeparate : addr+slots.length ≤ base) (hBase : base ≤ past)
    (hHeap : 0 < past) (hFit : past+2*slots.length < 2^w) :
    ∃ (after : State) (next work : ℕ) (out : List (Option (TokenBlockRef k))),
      Runs w host bits (insertTokenBlock self joinProc) (startState [addr,root,past] mem pos) (.returned next) after work ∧
      TokenSlotsAt after.mem base next addr h out ∧ out.length = slots.length ∧
      tokenSlotContents out = (tokens : Multiset (Fin k))+tokenSlotContents slots ∧
      past ≤ next ∧ next ≤ past+2*slots.length ∧
      (∀ a, (a < addr ∨ addr+slots.length ≤ a) → (a < past ∨ next ≤ a) → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 36*slots.length+9 := by
  induction slots generalizing addr h past root pos mem tokens with
  | nil => simp at hFree
  | cons head rest ih =>
    let start := startState [addr,root,past] mem pos
    have hZero : 0 < 2^w := by omega
    have hOne : 1 < 2^w := by omega
    cases head with
    | none =>
      obtain ⟨hEmpty,hTail⟩ := hSlots
      let out := some (⟨root,tokens⟩ : TokenBlockRef k)::rest
      let stored := Function.update mem addr root
      let after := {start with mem := stored}
      have hKeep (i : ℕ) (hi : i ≠ addr) : stored i = mem i := Function.update_of_ne hi _ _
      have hBody : Runs w host bits useEmptyTokenSlot start (.returned past) after 6 := by
        exact ⟨2,by simp [useEmptyTokenSlot,exec,Expr.eval,Expr.size,start,startState,after,stored]⟩
      have hRun : Runs w host bits (insertTokenBlock self joinProc) start (.returned past) after 9 := by
        apply runs_cond_iff.mpr
        exact ⟨0,6,by simp [Expr.eval,start,startState,hEmpty],by simpa using hBody,rfl⟩
      have hBlock : TokenBlockAt k stored base past h root tokens :=
        hRoot.frame le_rfl (fun i hi _ => hKeep i (by simp only [List.length_cons] at hSeparate; omega))
      have hTail' : TokenSlotsAt stored base past (addr+1) (h+1) rest :=
        hTail.frame le_rfl (fun i hi _ => hKeep i (by omega))
          (fun i hi _ => hKeep i (by simp only [List.length_cons] at hSeparate; omega))
      exact ⟨after,past,9,out,hRun,⟨by simp [after,stored],hBlock,hTail'⟩,rfl,rfl,le_rfl,
        by omega,fun i hi _ => hKeep i (by simp only [List.length_cons] at hi; omega),rfl,by omega⟩
    | some old =>
      obtain ⟨hFilled,hOld,hTail⟩ := hSlots
      have hOldRoot := hOld.nonzero
      have hFreeRest : none ∈ rest := by simpa using hFree
      simp only [List.length_cons] at hSeparate hFit
      obtain ⟨joined,hJoinRun,hNew,hJoinFrame,hJoinPos⟩ :=
        joinTokenRoots_runs (w := w) (bits := bits) (pos := pos) hOld hRoot hBase hHeap (by omega)
      let called := {joined with regs := Function.update start.regs 3 (past+2)}
      have hCallJoin : Runs w host bits (.call 3 joinProc [.reg 2,.load (.reg 0),.reg 1]) start .normal called 19 := by
        refine runs_call_iff.mpr ⟨[past,old.root,root],_,.returned (past+2),joined,14,?_,hJoin,hJoinRun,rfl,rfl,rfl⟩
        simp [evalArgs,Expr.eval,start,startState,hFilled]
      let cleared := {called with mem := Function.update joined.mem addr 0}
      have hClear : Runs w host bits (.store (.reg 0) (.const 0)) called .normal cleared 3 := by
        exact ⟨1,by simp [exec,called,Expr.eval,Expr.size,hZero,start,startState,cleared]⟩
      have hClearFrame (i : ℕ) (hi : i ≠ addr) : cleared.mem i = joined.mem i :=
        Function.update_of_ne hi _ _
      have hTail' : TokenSlotsAt cleared.mem base (past+2) (addr+1) (h+1) rest := by
        apply hTail.frame (by omega)
        · intro i hi hj
          exact (hClearFrame i (by omega)).trans (hJoinFrame i (Or.inl (by omega)))
        · intro i hi hj
          exact (hClearFrame i (by omega)).trans (hJoinFrame i (Or.inl hj))
      have hNew' : TokenBlockAt k cleared.mem base (past+2) (h+1) past (old.members++tokens) :=
        hNew.frame le_rfl (fun i hi _ => hClearFrame i (by omega))
      obtain ⟨finished,next,tailWork,out,hTailRun,hOutput,hLength,hTokens,hNext,hNextUpper,hTailFrame,hTailPos,hBudget⟩ :=
        ih (addr := addr+1) (h := h+1) (past := past+2) (root := past) (pos := cleared.pos)
          (mem := cleared.mem) (tokens := old.members++tokens) hTail' hNew' hFreeRest
          (by omega) (by omega) (by omega) (by omega)
      have hAddr : addr+1 < 2^w := by omega
      let after := {finished with regs := Function.update cleared.regs 4 next}
      have hCallRest : Runs w host bits (.call 4 self [.bin .add (.reg 0) (.const 1),.reg 2,.reg 3])
          cleared .normal after (tailWork+6) := by
        refine runs_call_iff.mpr ⟨[addr+1,past,past+2],_,.returned next,finished,tailWork,?_,hProc,hTailRun,rfl,rfl,?_⟩
        · simp [evalArgs,Expr.eval,BinOp.eval,cleared,called,start,startState,hOne,hAddr]
        · simp [argsSize,Expr.size]
          omega
      have hReturn : Runs w host bits (.ret (.reg 4)) after (.returned next) after 2 :=
        runs_ret_iff.mpr ⟨next,by simp [Expr.eval,after],rfl,rfl,rfl⟩
      have hThen : Runs w host bits (.call 4 self [.bin .add (.reg 0) (.const 1),.reg 2,.reg 3] ;; .ret (.reg 4))
          cleared (.returned next) after (tailWork+9) :=
        runs_seq_iff.mpr (Or.inr ⟨after,tailWork+6,2,hCallRest,hReturn,by omega⟩)
      have hMiddle : Runs w host bits (.store (.reg 0) (.const 0) ;;
            .call 4 self [.bin .add (.reg 0) (.const 1),.reg 2,.reg 3] ;; .ret (.reg 4))
          called (.returned next) after (tailWork+13) :=
        runs_seq_iff.mpr (Or.inr ⟨cleared,3,tailWork+9,hClear,hThen,by omega⟩)
      have hBody : Runs w host bits (carryTokenBlock self joinProc) start (.returned next) after (tailWork+33) :=
        runs_seq_iff.mpr (Or.inr ⟨called,19,tailWork+13,hCallJoin,hMiddle,by omega⟩)
      have hRun : Runs w host bits (insertTokenBlock self joinProc) start (.returned next) after (tailWork+36) := by
        apply runs_cond_iff.mpr
        exact ⟨old.root,tailWork+33,by simp [Expr.eval,start,startState,hFilled],
          by simpa only [Nat.ne_of_gt hOldRoot,ite_false] using hBody,by simp [Expr.size]; omega⟩
      have hRemoved : after.mem addr = 0 :=
        (hTailFrame addr (Or.inl (by omega)) (Or.inl (by omega))).trans (by simp [cleared])
      refine ⟨after,next,tailWork+36,none::out,hRun,⟨hRemoved,hOutput⟩,by simp [hLength],?_,
        by omega,by simp only [List.length_cons]; omega,?_,hTailPos.trans hJoinPos,?_⟩
      · simp only [tokenSlotContents,hTokens,← Multiset.coe_add]
        ac_rfl
      · intro i hi hj
        simp only [List.length_cons] at hi
        exact (hTailFrame i (by omega) (by omega)).trans
          ((hClearFrame i (by omega)).trans (hJoinFrame i (by omega)))
      · simp only [List.length_cons]
        omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
