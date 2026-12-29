import LoadTopologicalEdges
import MinCostFlow.DynSpanner.Program.DynSpannerZeroRange

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.DynSpanner.Program MinCostFlow.Spanner

private def topoClearArgs (baseReg : ℕ) : List Expr := [.reg baseReg,.const 0,.reg 10]

private def clearTopoRange (zeroBase baseReg : ℕ) : Stmt :=
  .call 11 (zeroBase+zeroRangeIdx) (topoClearArgs baseReg)

private theorem clearTopoRange_runs {w zeroBase baseReg start n : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State}
    (hZero : host.HasAt zeroBase zeroRangeProcs) (hCap : 16 ≤ 2^w)
    (hStart : st.regs baseReg = start) (hSize : st.regs 10 = n) (hRoom : start+n < 2^w) :
    ∃ after work, Runs w host bits (clearTopoRange zeroBase baseReg) st .normal after work ∧
      (∀ i < n, after.mem (start+i) = 0) ∧
      (∀ addr, addr < start ∨ start+n ≤ addr → after.mem addr = st.mem addr) ∧
      (∀ i, i ≠ 11 → after.regs i = st.regs i) ∧ work ≤ 15*n+16 := by
  have hPos : 0 < 2^w := by omega
  have hArgs : evalArgs w st (topoClearArgs baseReg) = some [start,0,n] := by
    simp [topoClearArgs,evalArgs,Expr.eval,hStart,hSize,hPos]
  have hWords : ∀ v ∈ [start,0,n], v < 2^w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro v hv
    rcases hv with rfl | rfl | rfl <;> omega
  have hPre : (dsZeroRangeContract w start 0 n).pre [start,0,n] st.mem :=
    ⟨rfl,Nat.zero_le _,hRoom,by omega⟩
  obtain ⟨after,work,_,hRun,hPost,_,hRegs,hWork⟩ :=
    runs_call_of_meetsContract (r := 11) (dsZeroRange_meetsContract hZero) hArgs hWords hPre bits
  have hBound : work ≤ 15*n+16 := by
    simp [topoClearArgs,argsSize,Expr.size,dsZeroRangeContract] at hWork
    omega
  refine ⟨after,work,hRun,?_,?_,hRegs,hBound⟩
  · intro i hi
    exact hPost.1 i (Nat.zero_le _) hi
  · intro addr ha
    exact hPost.2 addr (by simpa using ha)

/-- Zero the head and degree arrays, then build the successor links. The
link slots are written once by the loader and need no separate zero pass. -/
def prepareTopologicalEdges (zeroBase : ℕ) : Stmt :=
  clearTopoRange zeroBase 3 ;; clearTopoRange zeroBase 4 ;; loadTopologicalEdges

theorem prepareTopologicalEdges_runs {w n cursor zeroBase : ℕ} {space : TopoArrays}
    {host : Program} {bits : ℕ → Bool} {st : State} (rows : List (ℕ × ℕ))
    (hZero : host.HasAt zeroBase zeroRangeProcs)
    (hCap : 16 ≤ 2^w) (hSize : st.regs 10 = n)
    (hArgs : space.LoaderRegs st cursor rows.length 0) (hFit : space.Fits w n rows.length)
    (hSource : cursor+2*rows.length ≤ space.heads) (hTape : ListAt st.mem cursor (endpointWords rows))
    (hRows : ∀ e ∈ rows, e.1 < n ∧ e.2 < n) :
    ∃ after work, Runs w host bits (prepareTopologicalEdges zeroBase) st .normal after work ∧
      space.Holds after.mem n rows.reverse ∧
      space.LoaderRegs after (cursor+2*rows.length) 0 rows.length ∧
      (∀ i, 10 ≤ i → i ≠ 11 → after.regs i = st.regs i) ∧
      (∀ addr, addr < space.heads ∨ space.links+rows.length ≤ addr → after.mem addr = st.mem addr) ∧
      work ≤ 30*n+56*rows.length+36 := by
  have ⟨hHead,hDegree,hLink⟩ := hFit
  obtain ⟨heads,headWork,hRunHead,hHeads,hHeadFrame,hHeadRegs,hHeadWork⟩ :=
    clearTopoRange_runs (bits := bits) hZero hCap hArgs.headBase hSize (by omega)
  obtain ⟨cleared,degWork,hRunDegree,hDegrees,hDegreeFrame,hDegreeRegs,hDegWork⟩ :=
    clearTopoRange_runs (bits := bits) hZero hCap ((hHeadRegs 4 (by decide)).trans hArgs.degreeBase)
      ((hHeadRegs 10 (by decide)).trans hSize) (by omega)
  have hRegs (i : ℕ) (hi : i ≠ 11) : cleared.regs i = st.regs i :=
    (hDegreeRegs i hi).trans (hHeadRegs i hi)
  have hCleared : space.Holds cleared.mem n [] := by
    constructor
    · intro u hu
      exact (hDegreeFrame _ (Or.inl (by omega))).trans (hHeads u hu)
    · exact hDegrees
    · intro newer e older he
      cases newer <;> cases he
  have hClearArgs : space.LoaderRegs cleared cursor rows.length 0 :=
    ⟨(hRegs 0 (by decide)).trans hArgs.source,(hRegs 1 (by decide)).trans hArgs.count,
      (hRegs 2 (by decide)).trans hArgs.index,(hRegs 3 (by decide)).trans hArgs.headBase,
      (hRegs 4 (by decide)).trans hArgs.degreeBase,(hRegs 5 (by decide)).trans hArgs.linkBase⟩
  have hClearFrame (addr : ℕ) (ha : addr < space.heads ∨ space.links+rows.length ≤ addr) :
      cleared.mem addr = st.mem addr :=
    (hDegreeFrame addr (by omega)).trans (hHeadFrame addr (by omega))
  have hClearTape : ListAt cleared.mem cursor (endpointWords rows) := by
    intro i hi
    rw [endpointWords_length] at hi
    exact (hClearFrame _ (Or.inl (by omega))).trans (hTape i (by simpa using hi))
  obtain ⟨after,hRunLoad,hHolds,hAfterArgs,hAfterFrame,_,hAfterRegs⟩ :=
    loadTopologicalEdges_runs [] rows hCap hClearArgs (by simpa using hFit) hSource hClearTape hCleared hRows
  have hTail : Runs w host bits (clearTopoRange zeroBase 4 ;; loadTopologicalEdges) heads .normal after
      (degWork+(56*rows.length+2)+1) :=
    runs_seq_iff.mpr (Or.inr ⟨cleared,_,_,hRunDegree,hRunLoad,rfl⟩)
  refine ⟨after,headWork+(degWork+(56*rows.length+2)+1)+1,
    runs_seq_iff.mpr (Or.inr ⟨heads,_,_,hRunHead,hTail,rfl⟩),by simpa using hHolds,by simpa using hAfterArgs,
    fun i hi hn => (hAfterRegs i hi).trans (hRegs i hn),?_,by omega⟩
  intro addr ha
  exact (hAfterFrame addr (by simpa using ha)).trans (hClearFrame addr ha)

end GreedyShortcuts.ChainCoverFlow.SparseInput
