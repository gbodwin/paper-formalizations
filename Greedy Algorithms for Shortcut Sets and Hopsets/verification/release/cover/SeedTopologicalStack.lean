import PrepareTopologicalEdges

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.Spanner MinCostFlow.DynSpanner.Program

/-- Words in increasing stack addresses. Popping the last word starts with
the smallest index of zero indegree. -/
def initialReadyWords (degree : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).reverse.filter (fun i => degree i == 0)

theorem mem_initialReadyWords {degree : ℕ → ℕ} {n v : ℕ} :
    v ∈ initialReadyWords degree n ↔ v < n ∧ degree v = 0 := by
  simp [initialReadyWords]

theorem initialReadyWords_nodup (degree : ℕ → ℕ) (n : ℕ) :
    (initialReadyWords degree n).Nodup :=
  List.Nodup.filter _ (List.nodup_reverse.mpr List.nodup_range)

private def readyWord (degree i : ℕ) : List ℕ := if degree = 0 then [i] else []

private theorem initialReadyWords_succ (degree : ℕ → ℕ) (n : ℕ) :
    initialReadyWords degree (n+1) = readyWord (degree n) n ++ initialReadyWords degree n := by
  unfold initialReadyWords
  rw [List.range_succ,List.reverse_append]
  change List.filter (fun i => degree i == 0) (n::(List.range n).reverse) = _
  by_cases h : degree n = 0 <;> simp [readyWord,h]

private theorem readyWord_length_le (d i : ℕ) : (readyWord d i).length ≤ 1 := by
  simp only [readyWord]
  split <;> simp

private theorem initialReadyWords_length_le (degree : ℕ → ℕ) (n : ℕ) :
    (initialReadyWords degree n).length ≤ n := by
  simpa [initialReadyWords] using List.length_filter_le (fun i => degree i == 0) (List.range n).reverse

private def inspectReady : Stmt :=
  .assign 0 (.bin .sub (.reg 0) (.const 1)) ;;
  .assign 6 (.load (.bin .add (.reg 4) (.reg 0)))

private def pushReady : Stmt :=
  .store (.reg 13) (.reg 0) ;;
  .assign 13 (.bin .add (.reg 13) (.const 1))

private def readyBranch : Stmt := .cond (.bin .eq (.reg 6) (.const 0)) pushReady .nop

private def scanReadyVertex : Stmt := inspectReady ;; readyBranch

private def scanReadyStack : Stmt := .loop (.reg 0) scanReadyVertex

private theorem scanReadyVertex_runs {w last degreeBase writePtr degree : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State}
    (hCap : 16 ≤ 2^w) (h0 : st.regs 0 = last+1) (h4 : st.regs 4 = degreeBase)
    (h13 : st.regs 13 = writePtr) (hRead : st.mem (degreeBase+last) = degree)
    (hBelow : degreeBase+last+1 ≤ writePtr) (hFit : writePtr+1 < 2^w) :
    let emitted := readyWord degree last
    ∃ after work, Runs w host bits scanReadyVertex st .normal after work ∧ work ≤ 23 ∧
      ListAt after.mem writePtr emitted ∧ after.regs 0 = last ∧
      after.regs 13 = writePtr+emitted.length ∧
      (∀ addr, addr < writePtr ∨ writePtr+emitted.length ≤ addr → after.mem addr = st.mem addr) ∧
      (∀ i, i ≠ 0 → i ≠ 6 → i ≠ 13 → after.regs i = st.regs i) := by
  let read := {st with regs := Function.update (Function.update st.regs 0 last) 6 degree}
  have hOne : 1 < 2^w := by omega
  have hZeroWord : 0 < 2^w := by omega
  have hLast : last < 2^w := by omega
  have hAddr : degreeBase+last < 2^w := by omega
  have hInspect : Runs w host bits inspectReady st .normal read 10 := by
    refine ⟨2,?_⟩
    simp [inspectReady,exec,Expr.eval,Expr.size,BinOp.eval,read,h0,h4,hOne,hLast,hAddr,hRead]
  by_cases hz : degree = 0
  · let updated := Function.update read.mem writePtr last
    let after := {read with mem := updated, regs := Function.update read.regs 13 (writePtr+1)}
    have hBranch : Runs w host bits readyBranch read .normal after 12 := by
      refine ⟨3,?_⟩
      simp [readyBranch,pushReady,exec,Expr.eval,Expr.size,BinOp.eval,after,read,updated,h13,hz,hZeroWord,hOne,hFit]
    have hRun : Runs w host bits scanReadyVertex st .normal after 23 :=
      runs_seq_iff.mpr (Or.inr ⟨read,10,12,hInspect,hBranch,rfl⟩)
    refine ⟨after,23,hRun,le_rfl,?_,by simp [after,read],by simp [after,readyWord,hz],?_,?_⟩
    · simp [readyWord,hz,after,updated,listAt_cons,listAt_nil]
    · intro addr ha
      simp only [readyWord,hz,ite_true,List.length_singleton] at ha
      change Function.update st.mem writePtr last addr = st.mem addr
      rw [Function.update_of_ne (show addr ≠ writePtr by omega)]
    · intro i h0' h6' h13'
      simp [after,read,h0',h6',h13']
  · have hBranch : Runs w host bits readyBranch read .normal read 5 := by
      refine ⟨2,?_⟩
      simp [readyBranch,exec,Expr.eval,Expr.size,BinOp.eval,read,hz,hZeroWord]
    have hRun : Runs w host bits scanReadyVertex st .normal read 16 :=
      runs_seq_iff.mpr (Or.inr ⟨read,10,5,hInspect,hBranch,rfl⟩)
    refine ⟨read,16,hRun,by omega,by simp [readyWord,hz,listAt_nil],by simp [read],
      by simp [read,readyWord,hz,h13],fun _ _ => rfl,?_⟩
    intro i h0' h6' _
    simp [read,h0',h6']

private theorem scanReadyStack_runs {w degreeBase writePtr : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (degree : ℕ → ℕ) (remaining : ℕ)
    (hCap : 16 ≤ 2^w) (h0 : st.regs 0 = remaining) (h4 : st.regs 4 = degreeBase)
    (h13 : st.regs 13 = writePtr) (hRead : ∀ i < remaining, st.mem (degreeBase+i) = degree i)
    (hBelow : degreeBase+remaining ≤ writePtr) (hFit : writePtr+remaining < 2^w) :
    let emitted := initialReadyWords degree remaining
    ∃ after work, Runs w host bits scanReadyStack st .normal after work ∧
      ListAt after.mem writePtr emitted ∧ after.regs 0 = 0 ∧
      after.regs 13 = writePtr+emitted.length ∧
      (∀ addr, addr < writePtr ∨ writePtr+emitted.length ≤ addr → after.mem addr = st.mem addr) ∧
      (∀ i, i ≠ 0 → i ≠ 6 → i ≠ 13 → after.regs i = st.regs i) ∧ work ≤ 25*remaining+2 := by
  induction remaining generalizing st writePtr with
  | zero =>
    refine ⟨st,2,?_,listAt_nil _ _,h0,by simpa [initialReadyWords] using h13,fun _ _ => rfl,
      fun _ _ _ _ => rfl,by omega⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,h0],rfl,rfl,rfl⟩)
  | succ last ih =>
    let here := readyWord (degree last) last
    have hHere : here.length ≤ 1 := readyWord_length_le _ _
    obtain ⟨mid,firstWork,hFirst,hFirstWork,hHereAt,hNextCount,hNextPtr,hFirstFrame,hFirstRegs⟩ :=
      scanReadyVertex_runs (host := host) (bits := bits) hCap h0 h4 h13 (hRead last (by omega)) hBelow (by omega)
    change ListAt mid.mem writePtr here at hHereAt
    change mid.regs 13 = writePtr+here.length at hNextPtr
    change ∀ addr, addr < writePtr ∨ writePtr+here.length ≤ addr → mid.mem addr = st.mem addr at hFirstFrame
    have hMidRead (i : ℕ) (hi : i < last) : mid.mem (degreeBase+i) = degree i :=
      (hFirstFrame _ (Or.inl (by omega))).trans (hRead i (by omega))
    obtain ⟨after,tailWork,hTail,hTailAt,hEndCount,hEndPtr,hTailFrame,hTailRegs,hTailWork⟩ :=
      ih (st := mid) (writePtr := writePtr+here.length) hNextCount
        ((hFirstRegs 4 (by decide) (by decide) (by decide)).trans h4) hNextPtr
        hMidRead (by omega) (by omega)
    dsimp only
    rw [initialReadyWords_succ]
    refine ⟨after,firstWork+tailWork+2,?_,?_,hEndCount,?_,?_,?_,by omega⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨last+1,mid,firstWork,tailWork,
        by simp [Expr.eval,h0],by simp,hFirst,hTail,by simp [Expr.size]; omega⟩))
    · apply listAt_append.mpr
      refine ⟨?_,hTailAt⟩
      intro i hi
      change i < here.length at hi
      exact (hTailFrame _ (Or.inl (by omega))).trans (hHereAt i hi)
    · simpa [List.length_append,Nat.add_assoc] using hEndPtr
    · intro addr ha
      rw [List.length_append] at ha
      change addr < writePtr ∨ writePtr+(here.length+(initialReadyWords degree last).length) ≤ addr at ha
      exact (hTailFrame addr (by omega)).trans (hFirstFrame addr (by omega))
    · intro i hi₀ hi₆ hi₁₃
      exact (hTailRegs i hi₀ hi₆ hi₁₃).trans (hFirstRegs i hi₀ hi₆ hi₁₃)

private def setupReadyStack : Stmt := .assign 0 (.reg 10) ;; .assign 13 (.reg 12)

/-- Scan initialized indegrees once and push exactly the zero-indegree vertices. -/
def seedTopologicalStack : Stmt := setupReadyStack ;; scanReadyStack

theorem seedTopologicalStack_runs {w n degreeBase stackBase : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (degree : ℕ → ℕ)
    (hCap : 16 ≤ 2^w) (hSize : st.regs 10 = n) (hDegrees : st.regs 4 = degreeBase)
    (hStack : st.regs 12 = stackBase) (hRead : ∀ i < n, st.mem (degreeBase+i) = degree i)
    (hBelow : degreeBase+n ≤ stackBase) (hFit : stackBase+n < 2^w) :
    let emitted := initialReadyWords degree n
    ∃ after work, Runs w host bits seedTopologicalStack st .normal after work ∧
      ListAt after.mem stackBase emitted ∧ after.regs 13 = stackBase+emitted.length ∧
      (∀ addr, addr < stackBase ∨ stackBase+n ≤ addr → after.mem addr = st.mem addr) ∧
      (∀ i, i ≠ 0 → i ≠ 6 → i ≠ 13 → after.regs i = st.regs i) ∧ work ≤ 25*n+8 := by
  let started := {st with regs := Function.update (Function.update st.regs 0 n) 13 stackBase}
  have hStart : Runs w host bits setupReadyStack st .normal started 5 := by
    refine ⟨2,?_⟩
    simp [setupReadyStack,exec,Expr.eval,Expr.size,started,hSize,hStack]
  obtain ⟨after,scanWork,hRun,hOutput,_,hEndPtr,hFrame,hRegs,hWork⟩ :=
    scanReadyStack_runs (host := host) (bits := bits) (st := started) degree n hCap (by simp [started])
      (by simp [started,hDegrees]) (by simp [started]) hRead hBelow hFit
  refine ⟨after,5+scanWork+1,runs_seq_iff.mpr (Or.inr ⟨started,5,scanWork,hStart,hRun,rfl⟩),
    hOutput,hEndPtr,?_,?_,by omega⟩
  · intro addr ha
    have hLen := initialReadyWords_length_le degree n
    exact hFrame addr (by omega)
  · intro i h0 h6 h13
    exact (hRegs i h0 h6 h13).trans (by simp [started,h0,h13])

/-- Initialize graph arrays and the ready stack in one native statement. -/
def prepareTopologicalWorklist (zeroBase : ℕ) : Stmt :=
  prepareTopologicalEdges zeroBase ;; seedTopologicalStack

theorem prepareTopologicalWorklist_runs {w n cursor zeroBase stackBase : ℕ} {space : TopoArrays}
    {host : Program} {bits : ℕ → Bool} {st : State} (rows : List (ℕ × ℕ))
    (hZero : host.HasAt zeroBase zeroRangeProcs)
    (hCap : 16 ≤ 2^w) (hSize : st.regs 10 = n) (hStack : st.regs 12 = stackBase)
    (hArgs : space.LoaderRegs st cursor rows.length 0) (hFit : space.Fits w n rows.length)
    (hSource : cursor+2*rows.length ≤ space.heads) (hTape : ListAt st.mem cursor (endpointWords rows))
    (hRows : ∀ e ∈ rows, e.1 < n ∧ e.2 < n)
    (hStackBelow : space.links+rows.length ≤ stackBase) (hStackFit : stackBase+n < 2^w) :
    let ready := initialReadyWords (fun v => topoDegree v rows.reverse) n
    ∃ after work, Runs w host bits (prepareTopologicalWorklist zeroBase) st .normal after work ∧
      space.Holds after.mem n rows.reverse ∧ ListAt after.mem stackBase ready ∧
      after.regs 13 = stackBase+ready.length ∧
      after.regs 3 = space.heads ∧ after.regs 4 = space.degrees ∧ after.regs 5 = space.links ∧
      (∀ i, 10 ≤ i → i ≠ 11 → i ≠ 13 → after.regs i = st.regs i) ∧
      (∀ addr, addr < space.heads ∨ stackBase+n ≤ addr → after.mem addr = st.mem addr) ∧
      work ≤ 55*n+56*rows.length+45 := by
  have ⟨hHead,hDegree,_⟩ := hFit
  obtain ⟨loaded,loadWork,hLoad,hHolds,hLoadRegs,hLoadKeep,hLoadFrame,hLoadWork⟩ :=
    prepareTopologicalEdges_runs rows hZero hCap hSize hArgs hFit hSource hTape hRows
  obtain ⟨after,seedWork,hSeed,hReady,hStackPtr,hSeedFrame,hSeedKeep,hSeedWork⟩ :=
    seedTopologicalStack_runs (bits := bits) (host := host) (st := loaded)
      (fun v => topoDegree v rows.reverse) hCap
      ((hLoadKeep 10 le_rfl (by decide)).trans hSize) hLoadRegs.degreeBase
      ((hLoadKeep 12 (by decide) (by decide)).trans hStack) hHolds.degree (by omega) hStackFit
  refine ⟨after,loadWork+seedWork+1,runs_seq_iff.mpr (Or.inr ⟨loaded,_,_,hLoad,hSeed,rfl⟩),
    ?_,hReady,hStackPtr,?_,?_,?_,?_,?_,by omega⟩
  · constructor
    · intro u hu
      exact (hSeedFrame _ (Or.inl (by omega))).trans (hHolds.head u hu)
    · intro v hv
      exact (hSeedFrame _ (Or.inl (by omega))).trans (hHolds.degree v hv)
    · intro newer e older he
      have hLength := congrArg List.length he
      simp only [List.length_reverse,List.length_append,List.length_cons] at hLength
      exact (hSeedFrame _ (Or.inl (by omega))).trans (hHolds.link newer e older he)
  · exact (hSeedKeep 3 (by decide) (by decide) (by decide)).trans hLoadRegs.headBase
  · exact (hSeedKeep 4 (by decide) (by decide) (by decide)).trans hLoadRegs.degreeBase
  · exact (hSeedKeep 5 (by decide) (by decide) (by decide)).trans hLoadRegs.linkBase
  · intro i hi h11 h13
    exact (hSeedKeep i (by omega) (by omega) h13).trans (hLoadKeep i hi h11)
  · intro addr ha
    exact (hSeedFrame addr (by omega)).trans (hLoadFrame addr (by omega))

end GreedyShortcuts.ChainCoverFlow.SparseInput
