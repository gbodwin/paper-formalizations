import WriteRankedSplitArc

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.Spanner

def rankedSplitArcFields {n : ℕ} (k : ℕ) (rank : Fin n → Fin n) (rows : List (Fin n × Fin n)) :
    List PackedField := rows.flatMap (fun e => splitRowFields (splitBetweenRow k (rank e.1,rank e.2)))

/-- Write the between-vertex part of the first split-flow request by scanning
the compact edge tape and translating its endpoints through the rank table. -/
def writeRankedSplitArcs (arcProc : ℕ) : Stmt := .loop (.reg 3) (writeRankedSplitArc arcProc)

theorem writeRankedSplitArcs_runs {w n arcProc blockProc fieldProc cursor table mags tape k : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : WordRAM.State}
    (rows : List (Fin n × Fin n)) (rank : Fin n → Fin n)
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hCap : 16 ≤ 2^w) (hNodes : 4*n+2 < 2^w)
    (hCursor : cursor+2*rows.length ≤ table) (hTable : table+n ≤ mags)
    (hBelow : mags+5*rows.length ≤ tape) (hTapeFit : tape+15*rows.length < 2^w)
    (h0 : st.regs 0 = tape) (h1 : st.regs 1 = mags) (h2 : st.regs 2 = cursor)
    (h3 : st.regs 3 = rows.length) (h4 : st.regs 4 = table) (h5 : st.regs 5 = k)
    (hTape : ListAt st.mem cursor (endpointWords (topologicalPairs rows)))
    (hRanks : ∀ x : Fin n, st.mem (table+x.val) = (rank x).val) :
    let fields := rankedSplitArcFields k rank rows
    ∃ after, Runs w host bits (writeRankedSplitArcs arcProc) st .normal after (224*rows.length+2) ∧
      ListAt after.mem tape (fieldsInput fields) ∧ ListAt after.mem mags (fields.map PackedField.magnitude) ∧
      after.regs 0 = tape+15*rows.length ∧ after.regs 1 = mags+5*rows.length ∧
      after.regs 2 = cursor+2*rows.length ∧ after.regs 3 = 0 ∧
      (∀ i, (i < tape ∨ tape+15*rows.length ≤ i) → (i < mags ∨ mags+5*rows.length ≤ i) →
        after.mem i = st.mem i) ∧
      (∀ i, i=4 ∨ i=5 ∨ 9 ≤ i → after.regs i = st.regs i) ∧ after.pos = st.pos := by
  induction rows generalizing st cursor tape mags with
  | nil =>
    refine ⟨st,?_,listAt_nil _ _,listAt_nil _ _,by simpa using h0,by simpa using h1,by simpa using h2,
      h3,fun _ _ _ => rfl,fun _ _ => rfl,rfl⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,h3],rfl,rfl,rfl⟩)
  | cons e rest ih =>
    obtain ⟨u,v⟩ := e
    change ListAt st.mem cursor (u.val::v.val::endpointWords (topologicalPairs rest)) at hTape
    obtain ⟨hU,hRest⟩ := listAt_cons.mp hTape
    obtain ⟨hV,hRest⟩ := listAt_cons.mp hRest
    simp only [List.length_cons] at hCursor hBelow hTapeFit h3
    obtain ⟨mid,hFirst,hFields,hMags,hMid0,hMid1,hMid2,hMid3,hMidFrame,hMidKeep,hMidPos⟩ :=
      writeRankedSplitArc_runs (host := host) (bits := bits) u v rank hArc hBlock hField hCap hNodes
        (by omega) (by omega) hTable (by omega) (by omega) h0 h1 h2 h3 h4 h5 hU hV hRanks
    have hMidTape : ListAt mid.mem (cursor+2) (endpointWords (topologicalPairs rest)) := by
      intro i hi
      have hI : i < 2*rest.length := by simpa [topologicalPairs] using hi
      exact (hMidFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans
        (by simpa [Nat.add_assoc] using hRest i hi)
    have hMidRanks (x : Fin n) : mid.mem (table+x.val) = (rank x).val := by
      have hx := x.isLt
      exact (hMidFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hRanks x)
    obtain ⟨after,hAfter,hTailFields,hTailMags,hAfter0,hAfter1,hAfter2,hAfter3,hAfterFrame,hAfterKeep,
      hAfterPos⟩ := ih (st := mid) (cursor := cursor+2) (mags := mags+5) (tape := tape+15)
        (by omega) (by omega) (by omega) (by omega) hMid0 hMid1 hMid2 hMid3
        ((hMidKeep 4 (by simp)).trans h4) ((hMidKeep 5 (by simp)).trans h5) hMidTape hMidRanks
    let front := splitRowFields (splitBetweenRow k (rank u,rank v))
    let tail := rankedSplitArcFields k rank rest
    have hFrontLen : front.length = 5 := rfl
    have hTapeLen : (fieldsInput front).length = 15 := by simp [hFrontLen]
    have hMagLen : (front.map PackedField.magnitude).length = 5 := by simp [hFrontLen]
    change ListAt mid.mem tape (fieldsInput front) at hFields
    change ListAt mid.mem mags (front.map PackedField.magnitude) at hMags
    refine ⟨after,?_,?_,?_,?_,?_,?_,hAfter3,?_,?_,hAfterPos.trans hMidPos⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨rest.length+1,mid,222,224*rest.length+2,
        by simp [Expr.eval,h3],by simp,hFirst,hAfter,by simp [Expr.size]; omega⟩))
    · change ListAt after.mem tape (fieldsInput (front++tail))
      simp only [fieldsInput,List.flatMap_append]
      apply listAt_append.mpr
      constructor
      · intro i hi
        change i < (fieldsInput front).length at hi
        have hBound : i < 15 := by simpa only [hTapeLen] using hi
        exact (hAfterFrame _ (Or.inl (by omega)) (Or.inr (by omega))).trans (hFields i hi)
      · change ListAt after.mem (tape+(fieldsInput front).length) (fieldsInput tail)
        rw [hTapeLen]
        exact hTailFields
    · change ListAt after.mem mags ((front++tail).map PackedField.magnitude)
      rw [List.map_append]
      apply listAt_append.mpr
      refine ⟨?_,by simpa only [hMagLen] using hTailMags⟩
      intro i hi
      have hBound : i < 5 := by simpa only [hMagLen] using hi
      exact (hAfterFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hMags i hi)
    · simpa [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hAfter0
    · simpa [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hAfter1
    · simpa [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hAfter2
    · intro i hTape' hMags'
      simp only [List.length_cons] at hTape' hMags'
      exact (hAfterFrame i (by omega) (by omega)).trans (hMidFrame i (by omega) (by omega))
    · intro i hi
      exact (hAfterKeep i hi).trans (hMidKeep i hi)

end GreedyShortcuts.ChainCoverFlow.SparseInput
