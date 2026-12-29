import WordRAM.Exec
import WordRAM.Memory
import WordRAM.Logic
import Mathlib.Data.List.Basic

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

/-- A complete binary tree of path identifiers stored in immutable
two-word nodes. At height zero the pointer itself is the one-based identifier. -/
inductive TokenBlockAt (k : ℕ) (mem : ℕ → ℕ) (base past : ℕ) :
    ℕ → ℕ → List (Fin k) → Prop
  | leaf (token : Fin k) : TokenBlockAt k mem base past 0 (token.val+1) [token]
  | join {h root left right : ℕ} {xs ys : List (Fin k)}
      (hRoot : 0 < root) (hBase : base ≤ root) (hPast : root+2 ≤ past)
      (hLeft : mem root = left) (hRight : mem (root+1) = right)
      (l : TokenBlockAt k mem base past h left xs) (r : TokenBlockAt k mem base past h right ys) :
      TokenBlockAt k mem base past (h+1) root (xs++ys)

theorem TokenBlockAt.nonzero {k base past h root : ℕ} {mem : ℕ → ℕ} {xs : List (Fin k)}
    (hBlock : TokenBlockAt k mem base past h root xs) : 0 < root := by
  cases hBlock
  · omega
  · assumption

theorem TokenBlockAt.length {k base past h root : ℕ} {mem : ℕ → ℕ} {xs : List (Fin k)}
    (hBlock : TokenBlockAt k mem base past h root xs) : xs.length = 2^h := by
  induction hBlock with
  | leaf => rfl
  | join _ _ _ _ _ _ _ hl hr => rw [List.length_append,hl,hr,pow_succ]; omega

theorem TokenBlockAt.frame {k base past next h root : ℕ} {mem after : ℕ → ℕ} {xs : List (Fin k)}
    (hBlock : TokenBlockAt k mem base past h root xs) (hExtend : past ≤ next)
    (hFrame : ∀ a, base ≤ a → a < past → after a = mem a) :
    TokenBlockAt k after base next h root xs := by
  induction hBlock with
  | leaf t => exact .leaf t
  | join hRoot hBase hPast hLeft hRight _ _ hl hr =>
    exact .join hRoot hBase (by omega)
      ((hFrame _ hBase (by omega)).trans hLeft)
      ((hFrame _ (by omega) (by omega)).trans hRight) hl hr

/-- Allocate an immutable branch for two equally tall trees. Return the
first free address. Its root pointer is the old free address. -/
def joinTokenRoots : Stmt :=
  .store (.reg 0) (.reg 1) ;;
  .store (.bin .add (.reg 0) (.const 1)) (.reg 2) ;;
  .ret (.bin .add (.reg 0) (.const 2))

theorem joinTokenRoots_runs {w k base past h left right pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ} {xs ys : List (Fin k)}
    (hl : TokenBlockAt k mem base past h left xs) (hr : TokenBlockAt k mem base past h right ys)
    (hBase : base ≤ past) (hStart : 0 < past) (hFit : past+2 < 2^w) :
    ∃ after, Runs w host bits joinTokenRoots (startState [past,left,right] mem pos) (.returned (past+2)) after 14 ∧
      TokenBlockAt k after.mem base (past+2) (h+1) past (xs++ys) ∧
      (∀ i, i < past ∨ past+2 ≤ i → after.mem i = mem i) ∧ after.pos = pos := by
  let stored := Function.update (Function.update mem past left) (past+1) right
  let after := startState [past,left,right] stored pos
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hFirst : past+1 < 2^w := by omega
  have hFrame (i : ℕ) (hi : i < past ∨ past+2 ≤ i) : stored i = mem i := by
    simp [stored,Function.update_of_ne (show i ≠ past+1 by omega),Function.update_of_ne (show i ≠ past by omega)]
  refine ⟨after,⟨3,?_⟩,?_,hFrame,rfl⟩
  · simp [joinTokenRoots,exec,Expr.eval,Expr.size,BinOp.eval,startState,after,stored,hOne,hTwo,hFirst,hFit]
  · exact .join hStart hBase le_rfl (by simp [after,startState,stored]) (by simp [after,startState,stored])
      (hl.frame (by omega) (fun _ _ hi => hFrame _ (Or.inl hi)))
      (hr.frame (by omega) (fun _ _ hi => hFrame _ (Or.inl hi)))

private def descendTokenRoots : Stmt :=
  .loop (.reg 1) (.assign 0 (.load (.reg 0)) ;; .assign 1 (.bin .sub (.reg 1) (.const 1)))

/-- Pick the first identifier in a nonempty block in time linear in the tree height. -/
def pickTokenRoot : Stmt :=
  descendTokenRoots ;; .ret (.bin .sub (.reg 0) (.const 1))

private theorem descendTokenRoots_runs {w k base past h root : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} {xs : List (Fin k)}
    (hBlock : TokenBlockAt k st.mem base past h root xs) (h0 : st.regs 0 = root)
    (h1 : st.regs 1 = h) (hHeight : h < 2^w) (hOne : 1 < 2^w) :
    ∃ after t, Runs w host bits descendTokenRoots st .normal after (10*h+2) ∧
      xs.head? = some t ∧ after.regs 0 = t.val+1 ∧ after.mem = st.mem ∧ after.pos = st.pos := by
  generalize hMem : st.mem = mem at hBlock
  induction hBlock generalizing st with
  | leaf t =>
    refine ⟨st,t,?_,rfl,h0,hMem,rfl⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,h1],rfl,rfl,rfl⟩)
  | @join h root left right xs ys hRoot hBase hPast hLeft hRight hl hr ih _ =>
    let loaded := Function.update st.regs 0 left
    let mid := {st with regs := Function.update loaded 1 h}
    have hH : h < 2^w := by omega
    have hStep : Runs w host bits (.assign 0 (.load (.reg 0)) ;; .assign 1 (.bin .sub (.reg 1) (.const 1)))
        st .normal mid 8 := by
      exact ⟨2,by simp [exec,Expr.eval,Expr.size,BinOp.eval,h0,h1,hMem,hOne,hH,hLeft,loaded,mid]⟩
    obtain ⟨after,t,hRun,hHead,hId,hPreserve,hPos⟩ := ih (st := mid) (by simp [mid,loaded])
      (by simp [mid]) hH hMem
    refine ⟨after,t,?_,?_,hId,hPreserve,hPos⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨h+1,mid,8,10*h+2,
        by simp [Expr.eval,h1],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
    · cases xs with
      | nil => simp at hHead
      | cons x rest => exact hHead

theorem pickTokenRoot_runs {w k base past h root pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ} {xs : List (Fin k)}
    (hBlock : TokenBlockAt k mem base past h root xs)
    (hK : k < 2^w) (hHeight : h < 2^w) (hOne : 1 < 2^w) :
    ∃ after t, Runs w host bits pickTokenRoot (startState [root,h] mem pos) (.returned t.val) after (10*h+7) ∧
      xs.head? = some t ∧ after.mem = mem ∧ after.pos = pos := by
  obtain ⟨after,t,hRun,hHead,hId,hMem,hPos⟩ :=
    descendTokenRoots_runs (w := w) (bits := bits) (st := startState [root,h] mem pos)
      hBlock rfl rfl hHeight hOne
  have hSmall : t.val < 2^w := t.isLt.trans hK
  have hRet : Runs w host bits (.ret (.bin .sub (.reg 0) (.const 1))) after (.returned t.val) after 4 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,BinOp.eval,hId,hOne,hSmall],rfl,rfl,rfl⟩
  exact ⟨after,t,runs_seq_iff.mpr (Or.inr ⟨after,10*h+2,4,hRun,hRet,by omega⟩),hHead,hMem,hPos⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
