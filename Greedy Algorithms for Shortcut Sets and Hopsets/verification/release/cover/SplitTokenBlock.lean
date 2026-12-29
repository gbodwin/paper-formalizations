import PeelTokenBlock

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

/-- Split a complete token tree into two directories by following one
branch. At most one child continues to the next level. -/
def splitTokenBlock : Stmt := .loop (.reg 4) peelTokenBlock

private def OutsideDirectories (a left right levels : ℕ) : Prop :=
  (a < left ∨ left+levels ≤ a) ∧ (a < right ∨ right+levels ≤ a)

private theorem contents_replicate_none {k : ℕ} (h : ℕ) :
    tokenSlotContents (k := k) (List.replicate h none) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simpa only [List.replicate_succ,tokenSlotContents] using ih

private theorem extendDirectory {k addr d base past : ℕ} {mem : ℕ → ℕ}
    {lo : List (Option (TokenBlockRef k))} {hi : Option (TokenBlockRef k)}
    (hLo : TokenSlotsAt mem base past addr 0 lo) (hLength : lo.length = d)
    (hHi : TokenSlotsAt mem base past (addr+d) d [hi]) :
    TokenSlotsAt mem base past addr 0 (lo++[hi]) := by
  apply hLo.append
  rw [hLength,Nat.zero_add]
  exact hHi

set_option maxHeartbeats 1200000 in
private theorem splitTokenBlock_run {w k base past leftSlots rightSlots h root q : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} {tokens : List (Fin k)}
    (hBlock : TokenBlockAt k st.mem base past h root tokens)
    (hLeft : leftSlots+h ≤ rightSlots) (hRight : rightSlots+h ≤ base)
    (hPast : past ≤ 2^w) (hCap : 2^h < 2^w) (hq : 0 < q) (hProper : q < 2^h)
    (h0 : st.regs 0 = leftSlots) (h1 : st.regs 1 = rightSlots)
    (h2 : st.regs 2 = root) (h3 : st.regs 3 = h) (h4 : st.regs 4 = q)
    (hZerosL : ∀ a, leftSlots ≤ a → a < leftSlots+h → st.mem a = 0)
    (hZerosR : ∀ a, rightSlots ≤ a → a < rightSlots+h → st.mem a = 0) :
    ∃ (after : State) (work : ℕ) (take left : List (Option (TokenBlockRef k))),
      Runs w host bits splitTokenBlock st .normal after work ∧
      TokenSlotsAt after.mem base past leftSlots 0 take ∧ take.length = h ∧
      TokenSlotsAt after.mem base past rightSlots 0 left ∧ left.length = h ∧
      (tokenSlotContents take).card = q ∧
      tokenSlotContents take + tokenSlotContents left = (tokens : Multiset (Fin k)) ∧
      (∀ a, OutsideDirectories a leftSlots rightSlots h → after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ 38*h+2 := by
  induction h generalizing st root tokens q with
  | zero => simp at hProper; omega
  | succ d ih =>
    cases hBlock with
    | @join _ root l r xs ys hRoot hBase hRoom hMemL hMemR hl hr =>
      obtain ⟨mid,c,hStep,hMem,hMid0,hMid1,hMid3,hMid2,hMid4,hPos,hCost⟩ :=
        peelTokenBlock_runs (host := host) (bits := bits) h0 h1 h2 h3 h4 hMemL hMemR
          (by omega) (by omega) (by omega) hCap hProper
      have hSmall : 2^d < 2^w :=
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)).trans hCap
      have hMidFrame (a : ℕ) (haL : a ≠ leftSlots+d) (haR : a ≠ rightSlots+d) : mid.mem a = st.mem a := by
        rw [hMem]
        split
        · exact Function.update_of_ne haR _ _
        · split
          · rw [Function.update_of_ne haR,Function.update_of_ne haL]
          · exact Function.update_of_ne haL _ _
      have hMidTree (a : ℕ) (ha : base ≤ a) (_ : a < past) : mid.mem a = st.mem a :=
        hMidFrame a (by omega) (by omega)
      have hMidZeroL (a : ℕ) (ha : leftSlots ≤ a) (hb : a < leftSlots+d) : mid.mem a = 0 :=
        (hMidFrame a (by omega) (by omega)).trans (hZerosL a ha (by omega))
      have hMidZeroR (a : ℕ) (ha : rightSlots ≤ a) (hb : a < rightSlots+d) : mid.mem a = 0 :=
        (hMidFrame a (by omega) (by omega)).trans (hZerosR a ha (by omega))
      have hFullFrame (a : ℕ) (ha : OutsideDirectories a leftSlots rightSlots (d+1)) :
          OutsideDirectories a leftSlots rightSlots d ∧ mid.mem a = st.mem a := by
        obtain ⟨hL,hR⟩ := ha
        exact ⟨⟨by omega,by omega⟩,hMidFrame a (by omega) (by omega)⟩
      have hHighL : OutsideDirectories (leftSlots+d) leftSlots rightSlots d :=
        ⟨Or.inr le_rfl,Or.inl (by omega)⟩
      have hHighR : OutsideDirectories (rightSlots+d) leftSlots rightSlots d :=
        ⟨Or.inr (by omega),Or.inr le_rfl⟩
      have hContinue {after work} (hRun : Runs w host bits splitTokenBlock mid .normal after work) :
          Runs w host bits splitTokenBlock st .normal after (c+work+2) := by
        exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨q,mid,c,work,by simp [Expr.eval,h4],
          by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
      let lRef : TokenBlockRef k := ⟨l,xs⟩
      let rRef : TokenBlockRef k := ⟨r,ys⟩
      by_cases hLess : q < 2^d
      · have hWrite : mid.mem = Function.update st.mem (rightSlots+d) r := by
          simpa only [ite_eq_left hLess] using hMem
        obtain ⟨after,work,take,left,hRun,hTake,hTakeLength,hLeftDir,hLeftLength,hTaken,hUnion,hFrame,hEnd,hWork⟩ :=
          ih (hl.frame le_rfl hMidTree) (by omega) (by omega) hSmall hq hLess hMid0 hMid1
            (by simpa only [ite_eq_left hLess] using hMid2) hMid3
            (by simpa only [ite_eq_left hLess] using hMid4) hMidZeroL hMidZeroR
        have hTree (a : ℕ) (ha : base ≤ a) (hb : a < past) : after.mem a = st.mem a :=
          (hFrame a ⟨Or.inr (by omega),Or.inr (by omega)⟩).trans (hMidTree a ha hb)
        refine ⟨after,c+work+2,take++[none],left++[some rRef],hContinue hRun,
          extendDirectory hTake hTakeLength ?_,by simp [hTakeLength],
          extendDirectory hLeftDir hLeftLength ?_,by simp [hLeftLength],?_,?_,?_,
          hEnd.trans hPos,by omega⟩
        · refine ⟨(hFrame _ hHighL).trans ?_,trivial⟩
          rw [hWrite,Function.update_of_ne (show leftSlots+d ≠ rightSlots+d by omega)]
          exact hZerosL _ (by omega) (by omega)
        · exact ⟨(hFrame _ hHighR).trans (by rw [hWrite,Function.update_self]),hr.frame le_rfl hTree,trivial⟩
        · simpa only [tokenSlotContents_append,tokenSlotContents,add_zero] using hTaken
        · simp only [tokenSlotContents_append,tokenSlotContents,add_zero,rRef]
          rw [← add_assoc,hUnion,Multiset.coe_add]
        · intro a ha
          exact (hFrame a (hFullFrame a ha).1).trans (hFullFrame a ha).2
      · by_cases hEqual : q = 2^d
        · have hWrite : mid.mem = Function.update (Function.update st.mem (leftSlots+d) l) (rightSlots+d) r := by
            simpa only [ite_eq_right hLess,ite_eq_left hEqual] using hMem
          have hDone : mid.regs 4 = 0 := by
            rw [hMid4,ite_eq_right hLess,hEqual,Nat.sub_self]
          have hRun : Runs w host bits splitTokenBlock mid .normal mid 2 :=
            runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hDone],rfl,rfl,rfl⟩)
          have hTake := TokenSlotsAt.zeros (k := k) (base := base) (past := past) (h := 0) hMidZeroL
          have hLeftDir := TokenSlotsAt.zeros (k := k) (base := base) (past := past) (h := 0) hMidZeroR
          refine ⟨mid,c+4,List.replicate d none++[some lRef],List.replicate d none++[some rRef],
            hContinue hRun,extendDirectory (d := d) hTake (by simp) ?_,by simp,
            extendDirectory (d := d) hLeftDir (by simp) ?_,by simp,?_,?_,
            fun a ha => (hFullFrame a ha).2,hPos,by omega⟩
          · refine ⟨?_,hl.frame le_rfl hMidTree,trivial⟩
            rw [hWrite,Function.update_of_ne (show leftSlots+d ≠ rightSlots+d by omega),Function.update_self]
          · exact ⟨by rw [hWrite,Function.update_self],hr.frame le_rfl hMidTree,trivial⟩
          · simp [tokenSlotContents_append,contents_replicate_none,tokenSlotContents,lRef,hl.length,hEqual]
          · simp [tokenSlotContents_append,contents_replicate_none,tokenSlotContents,lRef,rRef]
        · have hDelta : 0 < q-2^d := by omega
          have hDeltaSmall : q-2^d < 2^d := by rw [pow_succ] at hProper; omega
          have hWrite : mid.mem = Function.update st.mem (leftSlots+d) l := by
            simpa only [ite_eq_right hLess,ite_eq_right hEqual] using hMem
          obtain ⟨after,work,take,left,hRun,hTake,hTakeLength,hLeftDir,hLeftLength,hTaken,hUnion,hFrame,hEnd,hWork⟩ :=
            ih (hr.frame le_rfl hMidTree) (by omega) (by omega) hSmall hDelta hDeltaSmall hMid0 hMid1
              (by simpa only [ite_eq_right hLess,ite_eq_right hEqual] using hMid2) hMid3
              (by simpa only [ite_eq_right hLess] using hMid4) hMidZeroL hMidZeroR
          have hTree (a : ℕ) (ha : base ≤ a) (hb : a < past) : after.mem a = st.mem a :=
            (hFrame a ⟨Or.inr (by omega),Or.inr (by omega)⟩).trans (hMidTree a ha hb)
          refine ⟨after,c+work+2,take++[some lRef],left++[none],hContinue hRun,
            extendDirectory hTake hTakeLength ?_,by simp [hTakeLength],
            extendDirectory hLeftDir hLeftLength ?_,by simp [hLeftLength],?_,?_,?_,
            hEnd.trans hPos,by omega⟩
          · exact ⟨(hFrame _ hHighL).trans (by rw [hWrite,Function.update_self]),hl.frame le_rfl hTree,trivial⟩
          · refine ⟨(hFrame _ hHighR).trans ?_,trivial⟩
            rw [hWrite,Function.update_of_ne (show rightSlots+d ≠ leftSlots+d by omega)]
            exact hZerosR _ (by omega) (by omega)
          · simp only [tokenSlotContents_append,tokenSlotContents,add_zero,Multiset.card_add,Multiset.coe_card,
              lRef,hTaken,hl.length]
            omega
          · simp only [tokenSlotContents_append,tokenSlotContents,add_zero,lRef]
            rw [add_comm (tokenSlotContents take),add_assoc,hUnion,Multiset.coe_add]
          · intro a ha
            exact (hFrame a (hFullFrame a ha).1).trans (hFullFrame a ha).2

theorem splitTokenBlock_runs {w k base past leftSlots rightSlots h root q pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} {tokens : List (Fin k)}
    (hBlock : TokenBlockAt k mem base past h root tokens)
    (hLeft : leftSlots+h ≤ rightSlots) (hRight : rightSlots+h ≤ base)
    (hPast : past ≤ 2^w) (hCap : 2^h < 2^w) (hq : 0 < q) (hProper : q < 2^h)
    (hZerosL : ∀ a, leftSlots ≤ a → a < leftSlots+h → mem a = 0)
    (hZerosR : ∀ a, rightSlots ≤ a → a < rightSlots+h → mem a = 0) :
    ∃ (after : State) (work : ℕ) (take left : List (Option (TokenBlockRef k))),
      Runs w host bits splitTokenBlock (startState [leftSlots,rightSlots,root,h,q] mem pos)
        .normal after work ∧
      TokenSlotsAt after.mem base past leftSlots 0 take ∧ take.length = h ∧
      TokenSlotsAt after.mem base past rightSlots 0 left ∧ left.length = h ∧
      (tokenSlotContents take).card = q ∧
      tokenSlotContents take + tokenSlotContents left = (tokens : Multiset (Fin k)) ∧
      (∀ a, (a < leftSlots ∨ leftSlots+h ≤ a) → (a < rightSlots ∨ rightSlots+h ≤ a) →
        after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 38*h+2 := by
  obtain ⟨after,work,take,left,hRun,hTake,hTL,hLeftDir,hLL,hTaken,hBag,hFrame,hPos,hWork⟩ :=
    splitTokenBlock_run (host := host) (bits := bits) (st := startState [leftSlots,rightSlots,root,h,q] mem pos)
      hBlock hLeft hRight hPast hCap hq hProper rfl rfl rfl rfl rfl hZerosL hZerosR
  exact ⟨after,work,take,left,hRun,hTake,hTL,hLeftDir,hLL,hTaken,hBag,fun a hl hr => hFrame a ⟨hl,hr⟩,
    hPos,hWork⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
