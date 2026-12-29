import TokenSlotArithmetic

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

private def insertNextToken (insertProc : ℕ) : Stmt :=
  .call 2 insertProc [.reg 0,.reg 1,.reg 2] ;;
  .assign 1 (.bin .sub (.reg 1) (.const 1))

private def seedTokenLoop (insertProc : ℕ) : Stmt := .loop (.reg 1) (insertNextToken insertProc)

/-- Seed one bucket with the path identifiers in reverse numeric order.
The directory stores the bag of all identifiers. -/
def seedTokenDirectory (insertProc : ℕ) : Stmt := seedTokenLoop insertProc ;; .ret (.reg 2)

private def seedValues (k q : ℕ) (hq : q ≤ k) : List (Fin k) :=
  (List.finRange q).map (Fin.castLE hq)

private theorem seedValues_succ (q k : ℕ) (hq : q+1 ≤ k) :
    seedValues k (q+1) hq =
      seedValues k q (Nat.le_of_succ_le hq) ++ [⟨q,hq⟩] := by
  simp only [seedValues,List.finRange_succ_last,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl

set_option maxHeartbeats 650000 in
private theorem seedTokenLoop_runs {w k src base past q insertProc joinProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (slots : List (Option (TokenBlockRef k)))
    (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hRegs : st.regs 0 = src ∧ st.regs 1 = q ∧ st.regs 2 = past)
    (hSlots : TokenSlotsAt st.mem base past src 0 slots)
    (hCount : q ≤ k) (hK : k < 2^w)
    (hCapacity : (tokenSlotContents slots).card+q < 2^slots.length)
    (hSrc : src+slots.length ≤ base) (hBase : base ≤ past) (hPast : 0 < past)
    (hFit : past+2*slots.length*q < 2^w) :
    ∃ (after : State) (heap work : ℕ) (out : List (Option (TokenBlockRef k))),
      Runs w host bits (seedTokenLoop insertProc) st .normal after work ∧
      TokenSlotsAt after.mem base heap src 0 out ∧ out.length = slots.length ∧
      tokenSlotContents out = (seedValues k q hCount : Multiset (Fin k))+tokenSlotContents slots ∧
      after.regs 2 = heap ∧ past ≤ heap ∧ heap ≤ past+2*slots.length*q ∧
      (∀ a, (a < src ∨ src+slots.length ≤ a) → (a < past ∨ heap ≤ a) → after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ (36*slots.length+20)*q+2 := by
  induction q generalizing slots st past with
  | zero =>
    refine ⟨st,past,2,slots,?_,hSlots,rfl,by simp [seedValues],hRegs.2.2,le_rfl,by simp,
      fun _ _ _ => rfl,rfl,by simp⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hRegs.2.1],rfl,rfl,rfl⟩)
  | succ q ih =>
    let token : Fin k := ⟨q,hCount⟩
    have hOne : 1 < 2^w := by omega
    have hqFit : q < 2^w := by omega
    have hFrontFit : past+2*slots.length < 2^w := by
      rw [Nat.mul_succ] at hFit
      omega
    have hSpace : (tokenSlotContents slots).card+2^0 < 2^(0+slots.length) := by simp; omega
    obtain ⟨added,heap,c,updated,hAdd,hUpdated,hLen,hBag,hGrow,hBound,hFrame,hPos,hCost⟩ :=
      insertTokenBlock_runs (host := host) (bits := bits) (pos := st.pos) slots hInsert hJoin hSlots
        (TokenBlockAt.leaf token) (hSlots.hasFree hSpace) hSrc hBase hPast hFrontFit
    let mid := {added with regs := Function.update st.regs 2 heap}
    have hCall : Runs w host bits (.call 2 insertProc [.reg 0,.reg 1,.reg 2]) st .normal mid (c+4) := by
      refine runs_call_iff.mpr ⟨[src,q+1,past],_,.returned heap,added,c,?_,hInsert,hAdd,rfl,rfl,?_⟩
      · simp [evalArgs,Expr.eval,hRegs.1,hRegs.2.1,hRegs.2.2]
      · simp [argsSize,Expr.size]
        omega
    let dec := {mid with regs := Function.update mid.regs 1 q}
    have hDec : Runs w host bits (.assign 1 (.bin .sub (.reg 1) (.const 1))) mid .normal dec 4 :=
      runs_assign_iff.mpr ⟨q,by simp [Expr.eval,BinOp.eval,mid,hRegs.2.1,hOne,hqFit],rfl,rfl,rfl⟩
    have hStep : Runs w host bits (insertNextToken insertProc) st .normal dec (c+9) :=
      runs_seq_iff.mpr (Or.inr ⟨mid,c+4,4,hCall,hDec,by omega⟩)
    have hRemain : (tokenSlotContents updated).card+q < 2^updated.length := by
      rw [hLen,hBag,Multiset.card_add,Multiset.coe_card,List.length_singleton]
      omega
    have hNextFit : heap+2*updated.length*q < 2^w := by
      rw [hLen]
      rw [Nat.mul_succ] at hFit
      omega
    obtain ⟨after,finish,work,out,hRun,hOut,hOutLen,hOutBag,hReg,hHeap,hEnd,hKeep,hEndPos,hWork⟩ :=
      ih (st := dec) updated ⟨by simp [dec,mid,hRegs.1],by simp [dec],by simp [dec,mid]⟩
        hUpdated (Nat.le_of_succ_le hCount) hRemain (by omega) (by omega) (by omega) hNextFit
    refine ⟨after,finish,c+work+11,out,?_,hOut,hOutLen.trans hLen,?_,hReg,hGrow.trans hHeap,?_,?_,
      hEndPos.trans hPos,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨q+1,dec,c+9,work,
        by simp [Expr.eval,hRegs.2.1],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
    · rw [hOutBag,hBag,seedValues_succ,← Multiset.coe_add,add_assoc]
    · rw [hLen] at hEnd
      rw [Nat.mul_succ]
      omega
    · intro a ha hb
      exact (hKeep a (by omega) (by omega)).trans (hFrame a ha (by omega))
    · rw [hLen] at hWork
      rw [Nat.mul_succ]
      omega

theorem seedTokenDirectory_runs {w k src base past pos insertProc joinProc : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (slots : List (Option (TokenBlockRef k)))
    (hInsert : host.procs[insertProc]? = some (insertTokenBlock insertProc joinProc))
    (hJoin : host.procs[joinProc]? = some joinTokenRoots)
    (hSlots : TokenSlotsAt mem base past src 0 slots) (hEmpty : tokenSlotContents slots = 0)
    (hK : k < 2^w) (hCap : k < 2^slots.length) (hSrc : src+slots.length ≤ base)
    (hBase : base ≤ past) (hPast : 0 < past) (hFit : past+2*slots.length*k < 2^w) :
    ∃ (after : State) (heap work : ℕ) (out : List (Option (TokenBlockRef k))),
      Runs w host bits (seedTokenDirectory insertProc) (startState [src,k,past] mem pos) (.returned heap) after work ∧
      TokenSlotsAt after.mem base heap src 0 out ∧ out.length = slots.length ∧
      tokenSlotContents out = (List.finRange k : Multiset (Fin k)) ∧
      past ≤ heap ∧ heap ≤ past+2*slots.length*k ∧
      (∀ a, (a < src ∨ src+slots.length ≤ a) → (a < past ∨ heap ≤ a) → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ (36*slots.length+20)*k+5 := by
  obtain ⟨after,heap,work,out,hRun,hOut,hLen,hBag,hReg,hExtend,hBound,hFrame,hPos,hWork⟩ :=
    seedTokenLoop_runs (src := src) (q := k) (past := past)
      (bits := bits) (st := startState [src,k,past] mem pos) slots hInsert hJoin
      ⟨rfl,rfl,rfl⟩ hSlots le_rfl hK (by simpa [hEmpty] using hCap) hSrc hBase hPast hFit
  have hRet : Runs w host bits (.ret (.reg 2)) after (.returned heap) after 2 :=
    runs_ret_iff.mpr ⟨heap,by simp [Expr.eval,hReg],rfl,rfl,rfl⟩
  refine ⟨after,heap,work+3,out,runs_seq_iff.mpr (Or.inr ⟨after,work,2,hRun,hRet,by omega⟩),
    hOut,hLen,?_,hExtend,hBound,hFrame,hPos,by omega⟩
  have hId : seedValues k k le_rfl = List.finRange k := by
    unfold seedValues
    have h : (Fin.castLE (le_rfl : k ≤ k)) = id := funext fun i => Fin.ext rfl
    rw [h,List.map_id]
  rw [hBag,hId,hEmpty,add_zero]

end GreedyShortcuts.ChainCoverFlow.SparseInput
