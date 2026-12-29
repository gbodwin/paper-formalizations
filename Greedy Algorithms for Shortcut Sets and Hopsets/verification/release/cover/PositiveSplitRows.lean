import PreparedResidualTape

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

abbrev SplitAmountRow (n : ℕ) := BoundedArc n × ℕ

/-- A positive row is named by its one-based original row index.
Zero denotes the end of a list. -/
def positiveSplitHead {n : ℕ} (tail : Fin n) (off : ℕ) : List (SplitAmountRow n) → ℕ
  | [] => 0
  | r::rest => if r.2 ≠ 0 ∧ r.1.arc.tail = tail then off+1 else positiveSplitHead tail (off+1) rest

structure SplitRowTable where
  heads : ℕ
  links : ℕ

/-- A directory points to the first positive row for each tail. Each
positive row points to the next one in the exact original tape order. -/
structure SplitRowTable.Holds {n : ℕ} (table : SplitRowTable) (mem : ℕ → ℕ)
    (off : ℕ) (rows : List (SplitAmountRow n)) : Prop where
  head : ∀ u : Fin n, mem (table.heads+u.val) = positiveSplitHead u off rows
  link : ∀ before row after, rows = before++row::after → row.2 ≠ 0 →
    mem (table.links+off+before.length) = positiveSplitHead row.1.arc.tail (off+before.length+1) after

private def putPositiveSplitRow {n : ℕ} (table : SplitRowTable) (mem : ℕ → ℕ)
    (off : ℕ) (row : SplitAmountRow n) : ℕ → ℕ :=
  if row.2 = 0 then mem else
    let a := table.heads+row.1.arc.tail.val
    Function.update (Function.update mem (table.links+off) (mem a)) a (off+1)

private theorem putPositiveSplitRow_frame {n off addr : ℕ} (table : SplitRowTable) (mem : ℕ → ℕ)
    (row : SplitAmountRow n) (hHead : addr ≠ table.heads+row.1.arc.tail.val) (hLink : addr ≠ table.links+off) :
    putPositiveSplitRow table mem off row addr = mem addr := by
  by_cases hz : row.2 = 0 <;> simp [putPositiveSplitRow,hz,Function.update_of_ne hHead,Function.update_of_ne hLink]

private theorem SplitRowTable.Holds.cons {n off : ℕ} {table : SplitRowTable} {mem : ℕ → ℕ}
    {rows : List (SplitAmountRow n)} (hold : table.Holds mem (off+1) rows) (row : SplitAmountRow n)
    (hSeparate : table.heads+n ≤ table.links) :
    table.Holds (putPositiveSplitRow table mem off row) off (row::rows) := by
  have hTail := row.1.arc.tail.isLt
  constructor
  · intro u
    have hUnrelated : table.heads+u.val ≠ table.links+off := by have := u.isLt; omega
    by_cases hz : row.2 = 0
    · simpa [putPositiveSplitRow,positiveSplitHead,hz] using hold.head u
    · by_cases he : row.1.arc.tail = u
      · subst u
        simp [putPositiveSplitRow,positiveSplitHead,hz]
      · have hOther : table.heads+u.val ≠ table.heads+row.1.arc.tail.val := by
          intro h
          exact he (Fin.ext (by omega))
        rw [putPositiveSplitRow_frame table mem row hOther hUnrelated]
        simpa [positiveSplitHead,he] using hold.head u
  · intro before edge after hSplit hPositive
    cases before with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hSplit
      have hAddr : table.links+off ≠ table.heads+row.1.arc.tail.val := by omega
      simpa [putPositiveSplitRow,hPositive,Function.update_of_ne hAddr] using hold.head row.1.arc.tail
    | cons older rest =>
      have hSuffix : rows = rest++edge::after := (List.cons.inj hSplit).2
      have hOld := hold.link rest edge after hSuffix hPositive
      have hIndex : table.links+off+(older::rest).length = table.links+(off+1)+rest.length := by simp; omega
      rw [hIndex,putPositiveSplitRow_frame table mem row (by omega) (by omega)]
      rw [show off+(older::rest).length+1 = off+1+rest.length+1 by simp; omega]
      exact hOld

private def splitRowTailAddress : Expr :=
  .bin .add (.bin .add (.reg 1) (.bin .mul (.const 15) (.reg 0))) (.const 1)

private def splitRowLinkAddress : Expr := .bin .add (.reg 4) (.reg 0)

private def savePositiveSplitRow : Stmt :=
  .assign 6 (.bin .add (.reg 3) (.load splitRowTailAddress)) ;;
  .store splitRowLinkAddress (.load (.reg 6)) ;;
  .store (.reg 6) (.bin .add (.reg 0) (.const 1))

private def scanSplitRow : Stmt :=
  .assign 0 (.bin .sub (.reg 0) (.const 1)) ;;
  .assign 5 (.load (.bin .add (.reg 2) (.reg 0))) ;;
  .cond (.reg 5) savePositiveSplitRow .nop

/-- Group the positive amounts by tail, using only original tape indices
and one link cell per row. Scan backward to preserve row order. -/
def loadPositiveSplitRows : Stmt := .loop (.reg 0) scanSplitRow

private structure SplitRowTable.Registers (table : SplitRowTable) (st : State) (src flow count : ℕ) : Prop where
  count : st.regs 0 = count
  fields : st.regs 1 = src
  amounts : st.regs 2 = flow
  heads : st.regs 3 = table.heads
  links : st.regs 4 = table.links

set_option maxHeartbeats 550000 in
private theorem scanSplitRow_runs {n w i src flow : ℕ}
    {table : SplitRowTable} {host : Program} {bits : ℕ → Bool} {st : State}
    (row : SplitAmountRow n) (hArgs : table.Registers st src flow (i+1))
    (hWord : 16 ≤ 2^w) (hTapeFit : src+15*(i+1) ≤ table.heads) (hAmountFit : flow+i+1 ≤ table.heads)
    (hDisjoint : table.heads+n ≤ table.links) (hTableFit : table.links+i+1 < 2^w)
    (hTape : ListAt st.mem (src+15*i) (fieldsInput (splitRowFields row.1)))
    (hAmount : st.mem (flow+i) = row.2) :
    ∃ after work, Runs w host bits scanSplitRow st .normal after work ∧
      after.mem = putPositiveSplitRow table st.mem i row ∧ table.Registers after src flow i ∧
      after.pos = st.pos ∧ work ≤ 37 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hArgs
  have hTail := row.1.arc.tail.isLt
  have hField : st.mem (src+15*i+1) = row.1.arc.tail.val := by
    have h := hTape 1 (by simp [fieldsInput,splitRowFields,PackedField.inputWords])
    simpa [fieldsInput,splitRowFields,PackedField.inputWords] using h
  have hConst1 : 1 < 2^w := by omega
  have hConst15 : 15 < 2^w := by omega
  have hCount : i < 2^w := by omega
  have hCount1 : i+1 < 2^w := by omega
  have hRead : flow+i < 2^w := by omega
  have hProduct : 15*i < 2^w := by omega
  have hOffset : src+15*i < 2^w := by omega
  have hTailAddr : src+15*i+1 < 2^w := by omega
  have hHeadSlot : table.heads+row.1.arc.tail.val < 2^w := by omega
  have hLinkSlot : table.links+i < 2^w := by omega
  let regs := Function.update (Function.update st.regs 0 i) 5 row.2
  by_cases hZero : row.2 = 0
  · let after := {st with regs := regs}
    refine ⟨after,14,⟨4,?_⟩,by simp [after,putPositiveSplitRow,hZero],?_,rfl,by decide⟩
    · simp [scanSplitRow,exec,Expr.eval,Expr.size,BinOp.eval,after,regs,h0,h2,hConst1,hCount,hRead,hAmount,hZero]
    · exact ⟨by simp [after,regs],by simp [after,regs,h1],by simp [after,regs,h2],
        by simp [after,regs,h3],by simp [after,regs,h4]⟩
  · let a := table.heads+row.1.arc.tail.val
    let linked := Function.update st.mem (table.links+i) (st.mem a)
    let stored := Function.update linked a (i+1)
    let after := {st with mem := stored, regs := Function.update regs 6 a}
    refine ⟨after,37,⟨6,?_⟩,by simp [after,stored,linked,a,putPositiveSplitRow,hZero],?_,rfl,by decide⟩
    · simp [scanSplitRow,savePositiveSplitRow,splitRowTailAddress,splitRowLinkAddress,
        exec,Expr.eval,Expr.size,BinOp.eval,after,regs,stored,linked,a,h0,h1,h2,h3,h4,
        hConst1,hConst15,hCount,hRead,hAmount,hZero,hProduct,hOffset,hTailAddr,hField,hHeadSlot,hLinkSlot,hCount1]
    · exact ⟨by simp [after,regs],by simp [after,regs,h1],by simp [after,regs,h2],
        by simp [after,regs,h3],by simp [after,regs,h4]⟩

private theorem loadPositiveSplitRows_loop {n w src flow cap : ℕ} {table : SplitRowTable}
    {host : Program} {bits : ℕ → Bool} (todo done : List (SplitAmountRow n)) {st : State}
    (hArgs : table.Registers st src flow todo.length) (hWord : 16 ≤ 2^w)
    (hTapeFit : src+15*todo.length ≤ table.heads) (hAmountFit : flow+todo.length ≤ table.heads)
    (hDisjoint : table.heads+n ≤ table.links) (hTableFit : table.links+cap < 2^w)
    (hCapacity : todo.length+done.length ≤ cap)
    (hTape : ListAt st.mem src (splitRowTape (todo.map Prod.fst)))
    (hAmounts : ListAt st.mem flow (todo.map Prod.snd))
    (hDone : table.Holds st.mem todo.length done) :
    ∃ after work, Runs w host bits loadPositiveSplitRows st .normal after work ∧
      table.Holds after.mem 0 (todo++done) ∧
      (∀ a, (a < table.heads ∨ table.heads+n ≤ a) → (a < table.links ∨ table.links+cap ≤ a) →
        after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ 39*todo.length+2 := by
  induction todo using List.reverseRecOn generalizing done st with
  | nil =>
    refine ⟨st,2,?_,hDone,fun _ _ _ => rfl,rfl,by simp⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hArgs.count,rfl,rfl,rfl⟩)
  | append_singleton todo row ih =>
    let i := todo.length
    have hLen : (todo++[row]).length = i+1 := by simp [i]
    have hForce : (todo++[row]).length ≠ 0 := by omega
    have hCount : table.Registers st src flow (i+1) := hLen ▸ hArgs
    have hSplit : splitRowTape ((todo++[row]).map Prod.fst) =
        splitRowTape (todo.map Prod.fst)++fieldsInput (splitRowFields row.1) := by simp [splitRowTape]
    rw [hSplit] at hTape
    obtain ⟨hFront,hRow⟩ := listAt_append.mp hTape
    have hPrefix : (splitRowTape (todo.map Prod.fst)).length = 15*i := by simp [i]
    rw [hPrefix] at hRow
    have hSplitAmount : (todo++[row]).map Prod.snd = todo.map Prod.snd++[row.2] := by simp
    rw [hSplitAmount] at hAmounts
    obtain ⟨hFrontAmounts,hValue⟩ := listAt_append.mp hAmounts
    have hRead : st.mem (flow+i) = row.2 := by
      rw [List.length_map] at hValue
      exact (listAt_cons.mp hValue).1
    obtain ⟨mid,c,hStep,hMem,hMidRegs,hPos,hCost⟩ :=
      scanSplitRow_runs (host := host) (bits := bits) row hCount hWord (by omega) (by omega) hDisjoint
        (by omega) hRow hRead
    have hBelow (a : ℕ) (ha : a < table.heads) : mid.mem a = st.mem a := by
      rw [hMem,putPositiveSplitRow_frame table st.mem row (by omega) (by omega)]
    have hNext : table.Holds mid.mem i (row::done) := by
      rw [hMem]
      exact (hLen ▸ hDone : table.Holds st.mem (i+1) done).cons row hDisjoint
    have hTapeNext : ListAt mid.mem src (splitRowTape (todo.map Prod.fst)) := by
      intro u hu
      rw [hPrefix] at hu
      exact (hBelow _ (by omega)).trans (hFront u (hPrefix ▸ hu))
    have hAmountsNext : ListAt mid.mem flow (todo.map Prod.snd) := by
      intro u hu
      have hI : u < i := by simpa [i] using hu
      exact (hBelow _ (by omega)).trans (hFrontAmounts u hu)
    obtain ⟨after,work,hRun,hTable,hFrame,hPosFinal,hCostFinal⟩ :=
      ih (row::done) hMidRegs (by omega) (by omega)
        (by rw [List.length_cons]; dsimp only [i] at *; omega) hTapeNext hAmountsNext hNext
    refine ⟨after,c+work+2,?_,?_,?_,hPosFinal.trans hPos,by omega⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨(todo++[row]).length,mid,c,work,
        by simp [Expr.eval,hArgs.count],hForce,hStep,hRun,by simp [Expr.size]; omega⟩))
    · simpa only [List.append_assoc,List.singleton_append] using hTable
    · intro a ha hb
      refine (hFrame a ha hb).trans ?_
      rw [hMem]
      have hTail := row.1.arc.tail.isLt
      exact putPositiveSplitRow_frame table st.mem row (by omega) (by omega)

/-- Load exactly the positive rows of the supplied row and amount tapes. -/
theorem loadPositiveSplitRows_runs {n w src flow pos : ℕ} {table : SplitRowTable} {mem : ℕ → ℕ}
    {host : Program} {bits : ℕ → Bool} (rows : List (SplitAmountRow n))
    (hWord : 16 ≤ 2^w) (hTapeFit : src+15*rows.length ≤ table.heads)
    (hAmountFit : flow+rows.length ≤ table.heads) (hSeparate : table.heads+n ≤ table.links)
    (hFit : table.links+rows.length < 2^w)
    (hTape : ListAt mem src (splitRowTape (rows.map Prod.fst)))
    (hAmounts : ListAt mem flow (rows.map Prod.snd))
    (hEmpty : ∀ u : Fin n, mem (table.heads+u.val) = 0) :
    ∃ after work, Runs w host bits loadPositiveSplitRows
      (startState [rows.length,src,flow,table.heads,table.links] mem pos) .normal after work ∧
      table.Holds after.mem 0 rows ∧
      (∀ a, (a < table.heads ∨ table.heads+n ≤ a) → (a < table.links ∨ table.links+rows.length ≤ a) →
        after.mem a = mem a) ∧ after.pos = pos ∧ work ≤ 39*rows.length+2 := by
  have hDone : table.Holds (n := n) mem rows.length [] := by
    refine ⟨hEmpty,?_⟩
    intro before row after h _
    simp at h
  obtain ⟨after,work,hRun,hTable,hFrame,hPos,hCost⟩ :=
    loadPositiveSplitRows_loop (host := host) (bits := bits) (cap := rows.length) rows []
      (st := startState [rows.length,src,flow,table.heads,table.links] mem pos)
      ⟨rfl,rfl,rfl,rfl,rfl⟩ hWord hTapeFit hAmountFit hSeparate hFit (by simp) hTape hAmounts hDone
  exact ⟨after,work,hRun,by simpa only [List.append_nil] using hTable,hFrame,hPos,hCost⟩

/-- Apply the row grouping to the actual first-request fields and its
decoded optimum. The table links index the original field and flow tapes. -/
theorem loadPreparedPositiveSplitRows_runs (p : Prepared) (ell : ℕ) (values : List ℕ)
    {w tape flow pos : ℕ} {host : Program} {bits : ℕ → Bool} {table : SplitRowTable} {mem : ℕ → ℕ}
    (hWord : 16 ≤ 2^w)
    (hTape : ListAt mem tape (fieldsInput (requestFields (preparedSplitRequest p ell).externalInstance)))
    (hAmounts : ListAt mem flow values) (hOpt : (preparedSplitRequest p ell).ReturnedOptimum values)
    (hTapeFit : tape+6+15*(preparedSplitRequest p ell).arcs.length ≤ table.heads)
    (hAmountFit : flow+values.length ≤ table.heads)
    (hSeparate : table.heads+(4*p.labels.size+2) ≤ table.links)
    (hFit : table.links+(preparedSplitRequest p ell).arcs.length < 2^w)
    (hEmpty : ∀ u : Fin (4*p.labels.size+2), mem (table.heads+u.val) = 0) :
    let q := preparedSplitRequest p ell
    ∃ after work, Runs w host bits loadPositiveSplitRows
      (startState [q.arcs.length,tape+6,flow,table.heads,table.links] mem pos) .normal after work ∧
      table.Holds after.mem 0 (q.arcs.zip values) ∧
      (∀ a, (a < table.heads ∨ table.heads+(4*p.labels.size+2) ≤ a) →
        (a < table.links ∨ table.links+q.arcs.length ≤ a) → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 39*q.arcs.length+2 := by
  let q := preparedSplitRequest p ell
  let rows := q.arcs.zip values
  have hValueLen : values.length = q.arcs.length := by
    obtain ⟨amounts,hEq,_⟩ := hOpt
    simp [q,hEq,Request.serialize]
  have hRows : rows.length = q.arcs.length := by simp [rows,hValueLen]
  have hFst : rows.map Prod.fst = q.arcs := List.map_fst_zip hValueLen.ge
  have hSnd : rows.map Prod.snd = values := List.map_snd_zip hValueLen.le
  obtain ⟨after,work,hRun,hTable,hFrame,hPos,hCost⟩ :=
    loadPositiveSplitRows_runs (host := host) (bits := bits) (pos := pos) (table := table) rows hWord
      (by simpa only [hRows] using hTapeFit) (by simpa only [hRows,← hValueLen] using hAmountFit) hSeparate
      (by simpa only [hRows] using hFit) (hFst.symm ▸ splitRows_on_request_tape q hTape)
      (hSnd.symm ▸ hAmounts) hEmpty
  exact ⟨after,work,by simpa only [hRows] using hRun,hTable,by simpa only [hRows] using hFrame,
    hPos,by simpa only [hRows] using hCost⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
