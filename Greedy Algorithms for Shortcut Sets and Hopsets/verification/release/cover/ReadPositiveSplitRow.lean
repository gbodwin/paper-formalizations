import PositiveSplitRows

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

/-- A non-null pointer is the first positive row belonging to this tail.
This statement retains the excluded prefix for the iteration proof. -/
theorem positiveSplitHead_cases {n : ℕ} (tail : Fin n) (off : ℕ) (rows : List (SplitAmountRow n)) :
    (positiveSplitHead tail off rows = 0 ∧ ∀ row ∈ rows, row.2 = 0 ∨ row.1.arc.tail ≠ tail) ∨
    ∃ before row after, rows = before++row::after ∧ row.2 ≠ 0 ∧ row.1.arc.tail = tail ∧
      positiveSplitHead tail off rows = off+before.length+1 ∧
      ∀ skipped ∈ before, skipped.2 = 0 ∨ skipped.1.arc.tail ≠ tail := by
  induction rows generalizing off with
  | nil => exact Or.inl ⟨rfl,by simp⟩
  | cons row rest ih =>
    by_cases h : row.2 ≠ 0 ∧ row.1.arc.tail = tail
    · exact Or.inr ⟨[],row,rest,rfl,h.1,h.2,by simp [positiveSplitHead,h],by simp⟩
    · have hSkip : row.2 = 0 ∨ row.1.arc.tail ≠ tail := by
        rcases not_and_or.mp h with hn | hn
        · exact Or.inl (not_not.mp hn)
        · exact Or.inr hn
      rcases ih (off+1) with ⟨hz,hRest⟩ | ⟨before,edge,after,he,hPos,hTail,hPtr,hExcluded⟩
      · exact Or.inl ⟨by simpa [positiveSplitHead,h] using hz,
          fun e he => (List.mem_cons.mp he).elim (fun ht => ht ▸ hSkip) (hRest e)⟩
      · refine Or.inr ⟨row::before,edge,after,by simp [he],hPos,hTail,?_,?_⟩
        · simp only [positiveSplitHead,ite_eq_right h,hPtr,List.length_cons]
          omega
        · exact fun e he' => (List.mem_cons.mp he').elim (fun ht => ht ▸ hSkip) (hExcluded e)

private def positiveRowIndex : Expr := .bin .sub (.reg 0) (.const 1)

private def splitHeadAddress : Expr :=
  .bin .add (.bin .add (.reg 1) (.bin .mul (.const 15) (.reg 6))) (.const 4)

/-- Read a row named by the current one-based pointer. Return its head and
amount in registers four and five, and advance register zero to the next pointer. -/
def readPositiveSplitRow : Stmt :=
  .assign 6 positiveRowIndex ;;
  .assign 4 (.load splitHeadAddress) ;;
  .assign 5 (.load (.bin .add (.reg 2) (.reg 6))) ;;
  .assign 0 (.load (.bin .add (.reg 3) (.reg 6)))

theorem readPositiveSplitRow_runs {n w src flow links i : ℕ} {host : Program} {bits : ℕ → Bool}
    {st : State} (row : SplitAmountRow n) (next : ℕ)
    (h0 : st.regs 0 = i+1) (h1 : st.regs 1 = src) (h2 : st.regs 2 = flow) (h3 : st.regs 3 = links)
    (hWord : 16 ≤ 2^w) (hRows : src+15*(i+1) ≤ 2^w) (hFlow : flow+i < 2^w) (hLinks : links+i < 2^w)
    (hTape : ListAt st.mem (src+15*i) (fieldsInput (splitRowFields row.1)))
    (hAmount : st.mem (flow+i) = row.2) (hNext : st.mem (links+i) = next) :
    ∃ after, Runs w host bits readPositiveSplitRow st .normal after 26 ∧
      after.regs 0 = next ∧ after.regs 1 = src ∧ after.regs 2 = flow ∧ after.regs 3 = links ∧
      after.regs 4 = row.1.arc.head.val ∧ after.regs 5 = row.2 ∧ after.mem = st.mem ∧ after.pos = st.pos ∧
      (∀ r, 6 < r → after.regs r = st.regs r) := by
  have hField : st.mem (src+15*i+4) = row.1.arc.head.val := by
    have h := hTape 4 (by simp [fieldsInput,splitRowFields,PackedField.inputWords])
    simpa [fieldsInput,splitRowFields,PackedField.inputWords] using h
  have hOne : 1 < 2^w := by omega
  have hFour : 4 < 2^w := by omega
  have hFifteen : 15 < 2^w := by omega
  have hIndex : i < 2^w := by omega
  have hProduct : 15*i < 2^w := by omega
  have hOffset : src+15*i < 2^w := by omega
  have hHead : src+15*i+4 < 2^w := by omega
  let regs := Function.update (Function.update (Function.update st.regs 6 i) 4 row.1.arc.head.val) 5 row.2
  let after := {st with regs := Function.update regs 0 next}
  refine ⟨after,⟨5,?_⟩,?_,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simp [readPositiveSplitRow,positiveRowIndex,splitHeadAddress,exec,Expr.eval,Expr.size,BinOp.eval,
      after,regs,h0,h1,h2,h3,hOne,hFour,hFifteen,hIndex,hProduct,hOffset,hHead,hFlow,hLinks,hField,hAmount,hNext]
  all_goals try (solve | simp [after,regs,h1,h2,h3])
  intro r hr
  have h0' : r ≠ 0 := by omega
  have h4' : r ≠ 4 := by omega
  have h5' : r ≠ 5 := by omega
  have h6' : r ≠ 6 := by omega
  simp [after,regs,Function.update_of_ne,h0',h4',h5',h6']

/-- The linked-list traversal reads the record and the exact next
positive index on the original tape, leaving both tables unchanged. -/
theorem readLinkedPositiveSplitRow_runs {n w src flow : ℕ} {host : Program} {bits : ℕ → Bool}
    {st : State} {table : SplitRowTable} (before : List (SplitAmountRow n))
    (row : SplitAmountRow n) (afterRows : List (SplitAmountRow n)) (hPositive : row.2 ≠ 0)
    (hTable : table.Holds st.mem 0 (before++row::afterRows))
    (h0 : st.regs 0 = before.length+1) (h1 : st.regs 1 = src) (h2 : st.regs 2 = flow)
    (h3 : st.regs 3 = table.links) (hWord : 16 ≤ 2^w) (hRows : src+15*(before.length+1) ≤ 2^w)
    (hFlow : flow+before.length < 2^w) (hLinks : table.links+before.length < 2^w)
    (hTape : ListAt st.mem src (splitRowTape ((before++row::afterRows).map Prod.fst)))
    (hAmounts : ListAt st.mem flow ((before++row::afterRows).map Prod.snd)) :
    ∃ after, Runs w host bits readPositiveSplitRow st .normal after 26 ∧
      after.regs 0 = positiveSplitHead row.1.arc.tail (before.length+1) afterRows ∧
      after.regs 1 = src ∧ after.regs 2 = flow ∧ after.regs 3 = table.links ∧
      after.regs 4 = row.1.arc.head.val ∧ after.regs 5 = row.2 ∧ after.mem = st.mem ∧ after.pos = st.pos ∧
      (∀ r, 6 < r → after.regs r = st.regs r) := by
  have hTapeSplit : splitRowTape ((before++row::afterRows).map Prod.fst) =
      splitRowTape (before.map Prod.fst)++
        (fieldsInput (splitRowFields row.1)++splitRowTape (afterRows.map Prod.fst)) := by simp [splitRowTape]
  rw [hTapeSplit] at hTape
  have hRow := (listAt_append.mp (listAt_append.mp hTape).2).1
  rw [splitRowTape_length,List.length_map] at hRow
  rw [List.map_append] at hAmounts
  have hValue := (listAt_append.mp hAmounts).2
  rw [List.length_map] at hValue
  have hAmount : st.mem (flow+before.length) = row.2 := (listAt_cons.mp hValue).1
  have hNext := hTable.link before row afterRows rfl hPositive
  simp only [Nat.add_zero,Nat.zero_add] at hNext
  exact readPositiveSplitRow_runs row _ h0 h1 h2 h3 hWord hRows hFlow hLinks hRow hAmount hNext

end GreedyShortcuts.ChainCoverFlow.SparseInput
