import WriteSplitArcBatch

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.Spanner

private def splitLocalArcTemplates : List (List Expr) :=
  let entry := Expr.reg 2
  let bypass := Expr.bin .add entry (.const 1)
  let mark := Expr.bin .add entry (.const 2)
  let exit := Expr.bin .add entry (.const 3)
  let k := Expr.reg 3
  [[.const 0,entry,k,.const 0,.const 0],
   [entry,bypass,k,.const 0,.const 0],
   [bypass,exit,k,.const 0,.const 0],
   [entry,mark,.const 1,.const 1,.const 1],
   [mark,exit,.const 1,.const 0,.const 0],
   [exit,.reg 4,k,.const 0,.const 0]]

/-- Emit the six local split-flow arcs for the current compact index. -/
def writeSplitVertexArcs (arcProc : ℕ) : Stmt := writeSplitArcBatch arcProc splitLocalArcTemplates

theorem writeSplitVertexArcs_runs {w n arcProc blockProc fieldProc tape mags k : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State} (v : Fin n)
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hCap : 16 ≤ 2^w) (hNodes : 4*n+2 < 2^w) (hTape : tape+90 < 2^w) (hBelow : mags+30 ≤ tape)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags)
    (h2 : st.regs 2 = 1+4*v.val) (h3 : st.regs 3 = k) (h4 : st.regs 4 = 4*n+1) :
    let fields := (splitLocalRows k v).flatMap splitRowFields
    ∃ after work, Runs w host bits (writeSplitVertexArcs arcProc) st .normal after work ∧
      ListAt after.mem tape (fieldsInput fields) ∧ ListAt after.mem mags (fields.map PackedField.magnitude) ∧
      after.regs 0 = tape+90 ∧ after.regs 1 = mags+30 ∧
      (∀ i, 2 ≤ i → i ≠ 8 → after.regs i = st.regs i) ∧
      (∀ i, (i < tape ∨ tape+90 ≤ i) → (i < mags ∨ mags+30 ≤ i) → after.mem i = st.mem i) ∧
      after.pos = st.pos ∧ work ≤ 1159 := by
  let plan := splitLocalArcTemplates.zip (splitLocalRows k v)
  have hPlanLen : plan.length = 6 := rfl
  have hPlanArgs : plan.map Prod.fst = splitLocalArcTemplates := rfl
  have hPlanFields : plan.flatMap (fun item => splitRowFields item.2) = (splitLocalRows k v).flatMap splitRowFields := rfl
  have hPlanValues : plan.map (fun item => (item.1,splitArcWords item.2)) =
      splitLocalArcTemplates.zip ((splitLocalRows k v).map splitArcWords) := rfl
  have hSize (item : List Expr × BoundedArc (4*n+2)) (hi : item ∈ plan) : argsSize item.1 ≤ 9 := by
    have hArgs : item.1 ∈ plan.map Prod.fst := List.mem_map.mpr ⟨item,hi,rfl⟩
    rw [hPlanArgs] at hArgs
    simp [splitLocalArcTemplates] at hArgs
    rcases hArgs with h | h | h | h | h | h <;> rw [h] <;> decide
  have hZero : 0 < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hThree : 3 < 2^w := by omega
  have hFirst : 1+4*v.val+1 < 2^w := by have := v.isLt; omega
  have hSecond : 1+4*v.val+2 < 2^w := by have := v.isLt; omega
  have hThird : 1+4*v.val+3 < 2^w := by have := v.isLt; omega
  have hEval (item : List Expr × BoundedArc (4*n+2)) (hi : item ∈ plan)
      (current : WordRAM.State) (hKeep : ∀ i, 2 ≤ i → i ≠ 8 → current.regs i = st.regs i) :
      evalArgs w current item.1 = some (splitArcWords item.2) := by
    have h2' := (hKeep 2 (by decide) (by decide)).trans h2
    have h3' := (hKeep 3 (by decide) (by decide)).trans h3
    have h4' := (hKeep 4 (by decide) (by decide)).trans h4
    have hMapped : (item.1,splitArcWords item.2) ∈ plan.map (fun step => (step.1,splitArcWords step.2)) :=
      List.mem_map.mpr ⟨item,hi,rfl⟩
    rw [hPlanValues,splitLocalRows_values] at hMapped
    simp [splitLocalArcTemplates,List.zip] at hMapped
    rcases hMapped with ⟨hA,hV⟩ | ⟨hA,hV⟩ | ⟨hA,hV⟩ | ⟨hA,hV⟩ | ⟨hA,hV⟩ | ⟨hA,hV⟩ <;>
      rw [hA,hV] <;> simp [evalArgs,Expr.eval,BinOp.eval,h2',h3',h4',
        hZero,hOne,hTwo,hThree,hFirst,hSecond,hThird]
  simpa only [hPlanArgs,hPlanFields,hPlanLen,writeSplitVertexArcs] using
    writeSplitArcBatch_runs (exprBound := 9) (bits := bits) plan hArc hBlock hField hCap
      (by simpa only [hPlanLen] using hTape) (by simpa only [hPlanLen] using hBelow) h0 h1 hSize hEval

end GreedyShortcuts.ChainCoverFlow.SparseInput
