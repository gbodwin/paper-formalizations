import WriteSplitVertexArcs

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.Spanner

private def nextSplitVertex : Stmt :=
  .assign 2 (.bin .add (.reg 2) (.const 4)) ;;
  .assign 6 (.bin .sub (.reg 6) (.const 1))

/-- Scan a contiguous range of compact indices and write six local arcs per
vertex. Its starting split index and remaining count are in registers. -/
def writeAllSplitVertexArcs (arcProc : ℕ) : Stmt :=
  .loop (.reg 6) (writeSplitVertexArcs arcProc ;; nextSplitVertex)

theorem writeAllSplitVertexArcs_runs {w n arcProc blockProc fieldProc tape mags k start : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State} (vertices : List (Fin n))
    (hOrder : vertices.map Fin.val = List.range' start vertices.length)
    (hLast : start+vertices.length ≤ n)
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hCap : 16 ≤ 2^w) (hNodes : 4*n+2 < 2^w)
    (hTape : tape+90*vertices.length < 2^w) (hBelow : mags+30*vertices.length ≤ tape)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags)
    (h2 : st.regs 2 = 1+4*start) (h3 : st.regs 3 = k) (h4 : st.regs 4 = 4*n+1)
    (h6 : st.regs 6 = vertices.length) :
    let fields := vertices.flatMap (fun v => (splitLocalRows k v).flatMap splitRowFields)
    ∃ after work, Runs w host bits (writeAllSplitVertexArcs arcProc) st .normal after work ∧
      ListAt after.mem tape (fieldsInput fields) ∧ ListAt after.mem mags (fields.map PackedField.magnitude) ∧
      after.regs 0 = tape+90*vertices.length ∧ after.regs 1 = mags+30*vertices.length ∧ after.regs 6 = 0 ∧
      (∀ i, 3 ≤ i → i ≠ 6 → i ≠ 8 → after.regs i = st.regs i) ∧
      (∀ i, (i < tape ∨ tape+90*vertices.length ≤ i) → (i < mags ∨ mags+30*vertices.length ≤ i) →
        after.mem i = st.mem i) ∧ after.pos = st.pos ∧ work ≤ 1171*vertices.length+2 := by
  induction vertices generalizing st tape mags start with
  | nil =>
    refine ⟨st,2,?_,listAt_nil _ _,listAt_nil _ _,by simpa using h0,by simpa using h1,h6,
      fun _ _ _ _ => rfl,fun _ _ _ => rfl,rfl,by omega⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,h6],rfl,rfl,rfl⟩)
  | cons v rest ih =>
    change v.val::rest.map Fin.val = start::List.range' (start+1) rest.length at hOrder
    obtain ⟨hv,hOrderRest⟩ := List.cons.inj hOrder
    simp only [List.length_cons] at hLast hTape hBelow h6
    obtain ⟨written,vertexWork,hVertex,hHeadFields,hHeadMags,hWritten0,hWritten1,hWrittenKeep,hWrittenFrame,
      hWrittenPos,hVertexWork⟩ :=
      writeSplitVertexArcs_runs (host := host) (bits := bits) v hArc hBlock hField hCap hNodes
        (by omega) (by omega) h0 h1 (by simpa only [hv] using h2) h3 h4
    have hOne : 1 < 2^w := by omega
    have hFour : 4 < 2^w := by omega
    have hNextFit : 1+4*start+4 < 2^w := by omega
    have hCountFit : rest.length < 2^w := by omega
    have hWritten2 := (hWrittenKeep 2 le_rfl (by decide)).trans h2
    have hWritten6 := (hWrittenKeep 6 (by decide) (by decide)).trans h6
    let moved := Function.update written.regs 2 (1+4*(start+1))
    let movedState := {written with regs := moved}
    let mid := {movedState with regs := Function.update moved 6 rest.length}
    have hMove : Runs w host bits nextSplitVertex written .normal mid 9 := by
      have hAdvance : Runs w host bits (.assign 2 (.bin .add (.reg 2) (.const 4)))
          written .normal movedState 4 := by
        refine runs_assign_iff.mpr ⟨1+4*(start+1),?_,rfl,rfl,rfl⟩
        simp [Expr.eval,BinOp.eval,hWritten2,hFour,hNextFit]
        omega
      have hCount : Runs w host bits (.assign 6 (.bin .sub (.reg 6) (.const 1)))
          movedState .normal mid 4 := by
        refine runs_assign_iff.mpr ⟨rest.length,?_,rfl,rfl,rfl⟩
        simp [Expr.eval,BinOp.eval,movedState,moved,hWritten6,hOne,hCountFit]
      exact runs_seq_iff.mpr (Or.inr ⟨movedState,4,4,hAdvance,hCount,rfl⟩)
    have hKeep (i : ℕ) (hi : 3 ≤ i) (hn : i ≠ 6) (hs : i ≠ 8) : mid.regs i = st.regs i := by
      simpa only [mid,moved,Function.update_of_ne hn,Function.update_of_ne (show i ≠ 2 by omega)] using
        hWrittenKeep i (by omega) hs
    obtain ⟨after,tailWork,hTail,hTailFields,hTailMags,hAfter0,hAfter1,hAfter6,hAfterKeep,hAfterFrame,
      hAfterPos,hTailWork⟩ :=
      ih (st := mid) (tape := tape+90) (mags := mags+30) (start := start+1) hOrderRest (by omega)
        (by omega) (by omega) (by simpa [mid,moved] using hWritten0) (by simpa [mid,moved] using hWritten1)
        (by simp [mid,moved]) ((hKeep 3 le_rfl (by decide) (by decide)).trans h3)
        ((hKeep 4 (by decide) (by decide) (by decide)).trans h4) (by simp [mid])
    let front := (splitLocalRows k v).flatMap splitRowFields
    let tail := rest.flatMap (fun u => (splitLocalRows k u).flatMap splitRowFields)
    have hFrontLength : front.length = 30 := rfl
    have hFieldLength : (fieldsInput front).length = 90 := by simp [hFrontLength]
    have hMagLength : (front.map PackedField.magnitude).length = 30 := by simp [hFrontLength]
    have hStep : Runs w host bits (writeSplitVertexArcs arcProc ;; nextSplitVertex) st .normal mid (vertexWork+10) :=
      runs_seq_iff.mpr (Or.inr ⟨written,_,9,hVertex,hMove,by omega⟩)
    refine ⟨after,vertexWork+10+tailWork+2,?_,?_,?_,?_,?_,hAfter6,?_,?_,hAfterPos.trans hWrittenPos,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨rest.length+1,mid,_,_,by simp [Expr.eval,h6],by simp,
        hStep,hTail,by simp [Expr.size]; omega⟩))
    · change ListAt after.mem tape (fieldsInput (front++tail))
      simp only [fieldsInput,List.flatMap_append]
      apply listAt_append.mpr
      constructor
      · intro i hi
        change i < (fieldsInput front).length at hi
        have hBound : i < 90 := by simpa only [hFieldLength] using hi
        exact (hAfterFrame _ (Or.inl (by omega)) (Or.inr (by omega))).trans (hHeadFields i hi)
      · change ListAt after.mem (tape+(fieldsInput front).length) (fieldsInput tail)
        rwa [hFieldLength]
    · change ListAt after.mem mags ((front++tail).map PackedField.magnitude)
      rw [List.map_append]
      apply listAt_append.mpr
      refine ⟨?_,by simpa only [hMagLength] using hTailMags⟩
      intro i hi
      have hBound : i < 30 := by simpa only [hMagLength] using hi
      exact (hAfterFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hHeadMags i hi)
    · simpa [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hAfter0
    · simpa [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hAfter1
    · intro i hi hn hs
      exact (hAfterKeep i hi hn hs).trans (hKeep i hi hn hs)
    · intro i ht hm
      simp only [List.length_cons] at ht hm
      exact (hAfterFrame i (by omega) (by omega)).trans (hWrittenFrame i (by omega) (by omega))
    · simp only [List.length_cons]
      omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
