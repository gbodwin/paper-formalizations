import WriteRankedSplitArc

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.Spanner

private def advanceSplitTapes : Stmt :=
  .assign 0 (.bin .add (.reg 0) (.const 15)) ;;
  .assign 1 (.bin .add (.reg 1) (.const 5))

private def writeSplitArcWithArgs (arcProc : ℕ) (rowArgs : List Expr) : Stmt :=
  .call 8 arcProc ([.reg 0,.reg 1]++rowArgs) ;; advanceSplitTapes

private theorem writeSplitArcWithArgs_runs {w n arcProc blockProc fieldProc tape mags : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State}
    (args : List Expr) (row : BoundedArc n)
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hCap : 16 ≤ 2^w) (hTape : tape+15 < 2^w) (hBelow : mags+5 ≤ tape)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags)
    (hEval : evalArgs w st args = some (splitArcWords row)) :
    ∃ after, Runs w host bits (writeSplitArcWithArgs arcProc args) st .normal after (argsSize args+183) ∧
      ListAt after.mem tape (fieldsInput (splitRowFields row)) ∧
      ListAt after.mem mags ((splitRowFields row).map PackedField.magnitude) ∧
      after.regs 0 = tape+15 ∧ after.regs 1 = mags+5 ∧
      (∀ i, 2 ≤ i → i ≠ 8 → after.regs i = st.regs i) ∧
      (∀ i, (i < tape ∨ tape+15 ≤ i) → (i < mags ∨ mags+5 ≤ i) → after.mem i = st.mem i) ∧
      after.pos = st.pos := by
  obtain ⟨written,hBody,hFields,hMags,hFrame,hPos⟩ := writeRequestArc_runs (bits := bits)
    (tape := tape) (mags := mags) (mem := st.mem) (pos := st.pos) row hBlock hField hTape.le hBelow
  let called := {written with regs := Function.update st.regs 8 0}
  have hArgs : evalArgs w st ([.reg 0,.reg 1]++args) = some ([tape,mags]++splitArcWords row) := by
    simp [evalArgs,Expr.eval,h0,h1,hEval]
  have hCall : Runs w host bits (.call 8 arcProc ([.reg 0,.reg 1]++args)) st .normal called
      (argsSize args+173) := by
    refine runs_call_iff.mpr ⟨_,_,.normal,written,170,hArgs,hArc,hBody,rfl,rfl,?_⟩
    simp [argsSize,Expr.size]
    omega
  let advanced := Function.update (Function.update called.regs 0 (tape+15)) 1 (mags+5)
  let after := {called with regs := advanced}
  have hFifteen : 15 < 2^w := by omega
  have hFive : 5 < 2^w := by omega
  have hMagFit : mags+5 < 2^w := by omega
  have hMove : Runs w host bits advanceSplitTapes called .normal after 9 := by
    refine ⟨2,?_⟩
    simp [advanceSplitTapes,exec,Expr.eval,Expr.size,BinOp.eval,after,advanced,called,h0,h1,
      hFifteen,hFive,hTape,hMagFit]
  refine ⟨after,runs_seq_iff.mpr (Or.inr ⟨called,_,9,hCall,hMove,by omega⟩),hFields,hMags,
    by simp [after,advanced],by simp [after,advanced],?_,hFrame,hPos⟩
  intro i hi hn
  simp [after,advanced,called,hn,show i ≠ 0 by omega,show i ≠ 1 by omega]

/-- Emit the supplied finite list of arc-expression templates. The two
output pointers advance after each call to the existing request writer. -/
def writeSplitArcBatch (arcProc : ℕ) : List (List Expr) → Stmt
  | [] => .nop
  | args::rest => writeSplitArcWithArgs arcProc args ;; writeSplitArcBatch arcProc rest

theorem writeSplitArcBatch_runs {w n arcProc blockProc fieldProc tape mags exprBound : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State}
    (plan : List (List Expr × BoundedArc n))
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hCap : 16 ≤ 2^w) (hTape : tape+15*plan.length < 2^w) (hBelow : mags+5*plan.length ≤ tape)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags)
    (hSize : ∀ item ∈ plan, argsSize item.1 ≤ exprBound)
    (hEval : ∀ item ∈ plan, ∀ current : WordRAM.State,
      (∀ i, 2 ≤ i → i ≠ 8 → current.regs i = st.regs i) →
      evalArgs w current item.1 = some (splitArcWords item.2)) :
    let fields := plan.flatMap (fun item => splitRowFields item.2)
    ∃ after work, Runs w host bits (writeSplitArcBatch arcProc (plan.map Prod.fst)) st .normal after work ∧
      ListAt after.mem tape (fieldsInput fields) ∧ ListAt after.mem mags (fields.map PackedField.magnitude) ∧
      after.regs 0 = tape+15*plan.length ∧ after.regs 1 = mags+5*plan.length ∧
      (∀ i, 2 ≤ i → i ≠ 8 → after.regs i = st.regs i) ∧
      (∀ i, (i < tape ∨ tape+15*plan.length ≤ i) → (i < mags ∨ mags+5*plan.length ≤ i) → after.mem i = st.mem i) ∧
      after.pos = st.pos ∧ work ≤ (184+exprBound)*plan.length+1 := by
  induction plan generalizing st tape mags with
  | nil =>
    exact ⟨st,1,⟨1,rfl⟩,listAt_nil _ _,listAt_nil _ _,by simpa using h0,by simpa using h1,
      fun _ _ _ => rfl,fun _ _ _ => rfl,rfl,by omega⟩
  | cons item rest ih =>
    obtain ⟨args,row⟩ := item
    simp only [List.length_cons] at hTape hBelow
    obtain ⟨mid,hRow,hHeadTape,hHeadMags,hMid0,hMid1,hMidKeep,hMidFrame,hMidPos⟩ :=
      writeSplitArcWithArgs_runs (host := host) (bits := bits) args row hArc hBlock hField hCap
        (by omega) (by omega) h0 h1 (hEval (args,row) List.mem_cons_self st (fun _ _ _ => rfl))
    obtain ⟨after,tailWork,hTail,hTailTape,hTailMags,hAfter0,hAfter1,hAfterKeep,hAfterFrame,hAfterPos,hTailWork⟩ :=
      ih (st := mid) (tape := tape+15) (mags := mags+5) (by omega) (by omega) hMid0 hMid1
        (fun p hp => hSize p (List.mem_cons_of_mem _ hp))
        (fun p hp current hKeep => hEval p (List.mem_cons_of_mem _ hp) current
          (fun i hi hn => (hKeep i hi hn).trans (hMidKeep i hi hn)))
    let front := splitRowFields row
    let tail := rest.flatMap (fun item => splitRowFields item.2)
    have hLen : front.length = 5 := rfl
    have hFieldLen : (fieldsInput front).length = 15 := by simp [hLen]
    have hMagLen : (front.map PackedField.magnitude).length = 5 := by simp [hLen]
    refine ⟨after,argsSize args+183+tailWork+1,?_,?_,?_,?_,?_,?_,?_,hAfterPos.trans hMidPos,?_⟩
    · exact runs_seq_iff.mpr (Or.inr ⟨mid,_,_,hRow,hTail,rfl⟩)
    · change ListAt after.mem tape (fieldsInput (front++tail))
      simp only [fieldsInput,List.flatMap_append]
      apply listAt_append.mpr
      constructor
      · intro i hi
        change i < (fieldsInput front).length at hi
        have hI : i < 15 := by simpa only [hFieldLen] using hi
        exact (hAfterFrame _ (Or.inl (by omega)) (Or.inr (by omega))).trans (hHeadTape i hi)
      · change ListAt after.mem (tape+(fieldsInput front).length) (fieldsInput tail)
        rwa [hFieldLen]
    · change ListAt after.mem mags ((front++tail).map PackedField.magnitude)
      rw [List.map_append]
      apply listAt_append.mpr
      refine ⟨?_,by simpa only [hMagLen] using hTailMags⟩
      intro i hi
      have hI : i < 5 := by simpa only [hMagLen] using hi
      exact (hAfterFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hHeadMags i hi)
    · change after.regs 0 = tape+15*(rest.length+1)
      exact hAfter0.trans (by omega)
    · change after.regs 1 = mags+5*(rest.length+1)
      exact hAfter1.trans (by omega)
    · exact fun i hi hn => (hAfterKeep i hi hn).trans (hMidKeep i hi hn)
    · intro i ht hm
      simp only [List.length_cons] at ht hm
      exact (hAfterFrame i (by omega) (by omega)).trans (hMidFrame i (by omega) (by omega))
    · have hFirst := hSize (args,row) List.mem_cons_self
      change argsSize args ≤ exprBound at hFirst
      rw [List.length_cons,Nat.mul_succ]
      omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
