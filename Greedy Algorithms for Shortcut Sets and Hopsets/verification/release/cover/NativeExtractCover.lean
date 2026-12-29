import NativeExtractionSetup
import FinishOwnerOutput

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput Transport

def sweepReturningHeap (p : CoverSweepProcedures) : Stmt := sweepFlowOwners p ;; .ret (.reg 7)

structure NativeExtractionProcedures where
  log : ℕ
  group : ℕ
  seed : ℕ
  sweep : ℕ
  finish : ℕ
  sweepBodies : CoverSweepProcedures
  outputBodies : CoverOutputProcedures

structure NativeExtractionProcedures.Provided (p : NativeExtractionProcedures) (host : Program) : Prop where
  log : host.procs[p.log]? = some log2Word
  group : host.procs[p.group]? = some loadPositiveSplitRows
  seed : host.procs[p.seed]? = some (seedTokenDirectory p.sweepBodies.quota.insert)
  sweep : host.procs[p.sweep]? = some (sweepReturningHeap p.sweepBodies)
  finish : host.procs[p.finish]? = some (finishOwnerOutput p.outputBodies)
  sweepBodies : p.sweepBodies.Provided host
  outputBodies : p.outputBodies.Provided host

private def groupExtractionRows : List Expr := [.reg 2,.reg 3,.reg 4,.reg 5,.reg 10]
private def seedExtractionBuckets : List Expr := [.reg 11,.reg 1,.reg 15]
private def sweepExtractionBuckets : List Expr :=
  [.const 0,.reg 9,.reg 8,.reg 11,.reg 12,.reg 13,.reg 14,.reg 16,.reg 3,.reg 4,.reg 5,.reg 10]
private def finishExtractionLists : List Expr := [.reg 0,.reg 1,.reg 12,.reg 16,.reg 6,.reg 7]

/-- Starting at the decoded optimum, allocate the common plan's arrays,
sweep it, and return the serialized cover at address zero. -/
def nativeExtractCover (p : NativeExtractionProcedures) : Stmt :=
  setupNativeExtraction p.log ;;
  .call 16 p.group groupExtractionRows ;;
  .call 16 p.seed seedExtractionBuckets ;;
  .call 16 p.sweep sweepExtractionBuckets ;;
  .call 16 p.finish finishExtractionLists ;;
  .ret (.reg 16)

def nativeExtractLimit (arena n k rows : ℕ) : ℕ :=
  let L := k.log2+1
  let tree := (nativeTransportLayout arena (4*n+2) rows L).trees
  tree+2*L*k+4*L^2*rows+3*k+2*n+1

def nativeExtractWork (n k rows : ℕ) : ℕ :=
  let L := k.log2+1
  scatterSplitRowWork L*rows+sweepSplitVertexWork L*(4*n+2)+(36*L+20)*k+
    39*rows+93*n+55*k+13*k.log2+250

private theorem exactAmountCount {n : ℕ} {q : Request n} {values : List ℕ}
    (hOpt : q.ReturnedOptimum values) : values.length = q.arcs.length := by
  obtain ⟨_,rfl,_⟩ := hOpt
  simp [Request.serialize]

set_option maxHeartbeats 2600000 in
theorem nativeExtractCover_runs {total ell w tape flow arena pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} {procs : NativeExtractionProcedures}
    {labels : CoverLabelTape} {p : Prepared} {records : List (ℕ × ℕ)} (values : List ℕ)
    (hp : p.Matches records) (hRange : ∀ e ∈ records, e.1 < total ∧ e.2 < total)
    (hEll : 0<ell) (hTotal : ell≤total) (hProcs : procs.Provided host)
    (hOpt : (preparedSplitRequest p ell).ReturnedOptimum values)
    (hRawTape : ListAt mem tape (fieldsInput (requestFields (preparedSplitRequest p ell).externalInstance)))
    (hValues : ListAt mem flow values) (hLabel : labels.Holds mem arena p.label)
    (hTapeFit : tape+6+15*(preparedSplitRequest p ell).arcs.length ≤ arena)
    (hAmountsFit : flow+values.length ≤ arena) (hZero : ∀ a, arena≤a → mem a=0)
    (hSpace : nativeExtractLimit arena p.labels.size (min ell p.labels.size)
      (preparedSplitRequest p ell).arcs.length < 2^w)
    (hWord : 16 ≤ 2^w) (hHeight : 2^((min ell p.labels.size).log2+1) < 2^w) :
    let n := p.labels.size
    let k := min ell n
    let m := (preparedSplitRequest p ell).arcs.length
    ∃ (after : WordRAM.State) (work : ℕ) (out : DecodedCover),
      Runs w host bits (nativeExtractCover procs)
        (startState (nativeExtractionArgs n k m (tape+6) flow arena labels.order labels.labels) mem pos)
        (.returned (decodedCoverWords out).length) after work ∧
      ListAt after.mem 0 (decodedCoverWords out) ∧ out.Realizes records total ell ∧ out.slots = k ∧
      work ≤ nativeExtractWork n k m := by
  let n := p.labels.size
  let k := min ell n
  let q := preparedSplitRequest p ell
  let m := q.arcs.length
  let L := k.log2+1
  let N := 4*n+2
  let r := q.arcs.zip values
  let layout := nativeTransportLayout arena N m L
  let tapes := nativeFlowTapes (tape+6) flow arena N
  let start := startState (nativeExtractionArgs n k m (tape+6) flow arena labels.order labels.labels) mem pos
  have hLen := exactAmountCount hOpt
  have hRows : r.length = m := by simp [r,m,q,hLen]
  have hParts : r.map Prod.fst = q.arcs ∧ r.map Prod.snd = values :=
    ⟨List.map_fst_zip hLen.ge,List.map_snd_zip hLen.le⟩
  have hArena : layout.trees+2*L*k+4*L^2*m+3*k+2*n+1 < 2^w := hSpace
  have hTree : layout.trees < 2^w := by omega
  have hBudget : arena+N+m ≤ layout.trees := by simp [layout,nativeTransportLayout]; omega
  have hBase : tape+6+15*m ≤ arena := hTapeFit
  have hValuesFit : flow+m ≤ arena := by simpa only [hLen] using hAmountsFit
  have hCap : k < 2^(k.log2+1) := Nat.lt_log2_self
  have hk : k < 2^w := hCap.trans hHeight
  obtain ⟨ready,hSetup,hRegs,hReadyMem,hReadyPos⟩ := setupNativeExtraction_runs
    (n := n) (k := k) (rows := m) (fields := tape+6) (amounts := flow) (arena := arena)
    (order := labels.order) (labels := labels.labels) (bits := bits) (mem := mem) (pos := pos)
    hProcs.log hWord hk hTree
  obtain ⟨grouped,cGroup,hGroup,hTable,hGroupFrame,hGroupPos,hGroupWork⟩ :=
    loadPreparedPositiveSplitRows_runs p ell values (host := host) (bits := bits) (pos := pos)
      (table := tapes.table) hWord hRawTape hValues hOpt hTapeFit hAmountsFit le_rfl
      (by change arena+N+m < 2^w; omega)
      (fun v => hZero _ (by change arena≤arena+v.val; omega))
  let loaded := {grouped with regs := Function.update ready.regs 16 0}
  have hGroupCall : Runs w host bits (.call 16 procs.group groupExtractionRows) ready .normal loaded (cGroup+6) := by
    refine runs_call_iff.mpr ⟨[m,tape+6,flow,arena,arena+N],_,.normal,grouped,cGroup,?_,hProcs.group,
      ?_,rfl,rfl,by simp [groupExtractionRows,argsSize,Expr.size]; omega⟩
    · simp [groupExtractionRows,evalArgs,Expr.eval,hRegs.rows_eq,hRegs.fields,hRegs.amounts,hRegs.heads,hRegs.links,
        nativeFlowTapes,N]
    · rw [hReadyMem,hReadyPos]
      exact hGroup
  have hTapes : tapes.Fits N r.length layout.buckets := by
    rw [hRows]
    exact nativeFlowTapes_fits hBase hValuesFit
  have hLayout : layout.Fits N L := nativeTransportLayout_fits _ _ _ _
  have hBefore (a : ℕ) (ha : a<arena) : grouped.mem a = mem a :=
    hGroupFrame a (Or.inl ha) (Or.inl (by change a<arena+N; omega))
  have hFuture (a : ℕ) (ha : layout.buckets≤a) : grouped.mem a = 0 := by
    change arena+N+m ≤ a at ha
    exact (hGroupFrame a (Or.inr (by change arena+N≤a; omega)) (Or.inr ha)).trans (hZero a (by omega))
  have hRawRows : ListAt mem tapes.fields (splitRowTape (r.map Prod.fst)) := by
    rw [hParts.1]
    exact splitRows_on_request_tape q hRawTape
  have hRead : tapes.Holds grouped.mem r := by
    refine ⟨?_,?_,hTable⟩
    · intro i hi
      have hI : i < 15*m := by simpa only [hParts.1,splitRowTape_length] using hi
      exact (hBefore _ (by change tape+6+i<arena; omega)).trans (hRawRows i hi)
    · rw [hParts.2]
      intro i hi
      exact (hBefore _ (by change flow+i<arena; omega)).trans (hValues i hi)
  obtain ⟨f,hOptimal,P,hSource,hOutgoing,hProject⟩ := decodedOptimum_extractionPlan hp ell values hOpt
  have hTreePos : 0<layout.trees := by omega
  obtain ⟨seeded,heap,cSeed,hSeed,hSlots,hOwn,hGrow,hSeedBound,hSeedFrame,hSeedZero,hSeedPos,hSeedWork⟩ :=
    seedFlowBuckets_runs (bits := bits) (pos := grouped.pos) (h := k.log2) P.source
      hProcs.sweepBodies.quota.insert hProcs.sweepBodies.quota.join hLayout hFuture hCap hHeight
      hTreePos (by change layout.trees+2*L*k < 2^w; omega)
  change heap ≤ layout.trees+2*L*k at hSeedBound
  let filled := {seeded with regs := Function.update loaded.regs 16 heap}
  have hSeedCall : Runs w host bits (.call 16 procs.seed seedExtractionBuckets) loaded .normal filled (cSeed+4) := by
    refine runs_call_iff.mpr ⟨_,_,.returned heap,seeded,cSeed,?_,hProcs.seed,hSeed,rfl,rfl,
      by simp [seedExtractionBuckets,argsSize,Expr.size]; omega⟩
    simp [seedExtractionBuckets,evalArgs,Expr.eval,loaded,hRegs.buckets,hRegs.tokens,hRegs.trees,
      seedFlowArgs,CoverTransportLayout.bucket,hSource]
    exact ⟨rfl,rfl⟩
  have hMass (u : Fin N) :
      ((Transport.State.initial (k := k) (h := k.log2) P.source).atVertex u).contents.card =
        if u=P.source then k else 0 := by
    by_cases he : u=P.source
    · have hc : (List.finRange k).length < 2^(k.log2+1) := by simpa only [List.length_finRange] using hCap
      simp only [Transport.State.initial_at,he,eq_self,ite_true,Buckets.Slots.ofList_contents _ _ hc,
        Multiset.coe_card,List.length_finRange]
    · simp [he]
  have hStart := P.invariant_start (Transport.State.initial_correct P.edge P.source hCap)
    (fun i => Transport.State.initial_history P.source i) hMass
  obtain ⟨swept,next,cSweep,s,hSweep,hHeapReg,hOwner,hInvariant,hNext,hSweepBound,hSweepFrame,hSweepZero,
      hSweepPos,hSweepWork⟩ :=
    sweepFlowOwners_runs (P := P) (bits := bits) (pos := seeded.pos) r
      hProcs.sweepBodies hLayout hTapes hCap hHeight hWord hOutgoing (hRead.frame hTapes hSeedFrame)
      hSlots hOwn hStart hGrow (hTreePos.trans_le hGrow)
      (by change heap+4*L^2*r.length < 2^w; rw [hRows]; omega)
  let processed := {swept with regs := Function.update filled.regs 16 next}
  have hHeapRet : Runs w host bits (.ret (.reg 7)) swept (.returned next) swept 2 :=
    runs_ret_iff.mpr ⟨next,by simp [Expr.eval,hHeapReg],rfl,rfl,rfl⟩
  have hSweepRun : Runs w host bits (sweepReturningHeap procs.sweepBodies)
      (startState (sweepFlowArgs tapes layout N L heap) seeded.mem seeded.pos) (.returned next) swept (cSweep+3) :=
    runs_seq_iff.mpr (Or.inr ⟨swept,cSweep,2,hSweep,hHeapRet,by omega⟩)
  have hConstZero : 0<2^w := by omega
  have hSweepCall : Runs w host bits (.call 16 procs.sweep sweepExtractionBuckets) filled .normal processed
      (cSweep+16) := by
    refine runs_call_iff.mpr ⟨_,_,.returned next,swept,cSweep+3,?_,hProcs.sweep,hSweepRun,rfl,rfl,
      by simp [sweepExtractionBuckets,argsSize,Expr.size]; omega⟩
    simp [sweepExtractionBuckets,sweepFlowArgs,evalArgs,Expr.eval,filled,loaded,hConstZero,hRegs.packed,
      hRegs.levels,hRegs.buckets,hRegs.owners,hRegs.taken,hRegs.residue,hRegs.fields,hRegs.amounts,
      hRegs.heads,hRegs.links,N,L]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hOwnersBound : layout.owners+N ≤ next := by
    have h1 := hLayout.2.1
    have h2 := hLayout.2.2.1
    have h3 := hLayout.2.2.2
    omega
  have hFutureZero (a : ℕ) (ha : next≤a) : swept.mem a = 0 :=
    (hSweepZero a ha).trans (hSeedZero a (hNext.trans ha))
  have hLabelFrame (a : ℕ) (ha : a<arena) : swept.mem a = mem a := by
    have hB : a<layout.buckets := by change a<arena+N+m; omega
    exact (hSweepFrame a hB).trans ((hSeedFrame a hB).trans (hBefore a ha))
  have hLabelNext : labels.Holds swept.mem next p.label := by
    have h := hLabel.frame hLabelFrame
    exact ⟨fun v => (h.order_fit v).trans_le (by omega),fun v => (h.label_fit v).trans_le (by omega),h.read⟩
  have hFinishFit : nativeOutputTemp next k n+1+k+n < 2^w := by
    change next ≤ heap+4*L^2*r.length at hSweepBound
    rw [hRows] at hSweepBound
    change next+k+k+n+1+k+n < 2^w
    omega
  obtain ⟨written,cOut,hOutRun,hWords,hOutWork⟩ :=
    finishOwnerOutput_runs (bits := bits) (pos := swept.pos) p.label hProcs.outputBodies hOwner hOwnersBound
      hFutureZero hLabelNext (hTreePos.trans_le (hGrow.trans hNext)) hWord hFinishFit
  let out := decodedOwnerCover (k := k) layout.owners swept.mem p.label
  let len := (decodedCoverWords out).length
  let after := {written with regs := Function.update processed.regs 16 len}
  have hOutCall : Runs w host bits (.call 16 procs.finish finishExtractionLists) processed .normal after (cOut+7) := by
    refine runs_call_iff.mpr ⟨_,_,.returned len,written,cOut,?_,hProcs.finish,hOutRun,rfl,rfl,
      by simp [finishExtractionLists,argsSize,Expr.size]; omega⟩
    simp [finishExtractionLists,finishOwnerArgs,evalArgs,Expr.eval,processed,filled,loaded,
      hRegs.compact,hRegs.tokens,hRegs.owners,hRegs.order_eq,hRegs.labels_eq]
    exact ⟨rfl,rfl,rfl⟩
  have hRet : Runs w host bits (.ret (.reg 16)) after (.returned len) after 2 :=
    runs_ret_iff.mpr ⟨len,by simp [Expr.eval,after],rfl,rfl,rfl⟩
  have hCode : Runs w host bits (nativeExtractCover procs) start (.returned len) after
      (13*k.log2+cGroup+cSeed+cSweep+cOut+96) := by
    unfold nativeExtractCover
    refine runs_seq_iff.mpr (Or.inr ⟨ready,13*k.log2+56,cGroup+cSeed+cSweep+cOut+39,hSetup,?_,by omega⟩)
    refine runs_seq_iff.mpr (Or.inr ⟨loaded,cGroup+6,cSeed+cSweep+cOut+32,hGroupCall,?_,by omega⟩)
    refine runs_seq_iff.mpr (Or.inr ⟨filled,cSeed+4,cSweep+cOut+27,hSeedCall,?_,by omega⟩)
    refine runs_seq_iff.mpr (Or.inr ⟨processed,cSweep+16,cOut+10,hSweepCall,?_,by omega⟩)
    exact runs_seq_iff.mpr (Or.inr ⟨after,cOut+7,2,hOutCall,hRet,rfl⟩)
  obtain ⟨X,hExtract⟩ := hProject _ (P.output_of_final_invariant hInvariant)
  have hCover : out.Realizes records total ell :=
    decodedOwnerCover_realizes hp hRange hEll hTotal hOwner hOptimal X (fun i => by simpa only [Vector.getElem_ofFn] using hExtract i)
  have hMarkWord (v : Fin n) : swept.mem (markedOwnerAddress layout.owners v.val) ≤ k := by
    let i : Fin N := ⟨4*v.val+3,by have := v.isLt; dsimp only [N]; omega⟩
    exact hOwner.range i
  have hLenBound : len ≤ 1+k+n := decodedOwnerCover_words_le p.label hMarkWord
  refine ⟨after,_,out,hCode,hWords,hCover,rfl,?_⟩
  change cOut ≤ 53*n+40*len+15*k+65 at hOutWork
  change cGroup ≤ 39*m+2 at hGroupWork
  change cSeed ≤ (36*L+20)*k+5 at hSeedWork
  change cSweep ≤ scatterSplitRowWork L*r.length+sweepSplitVertexWork L*N+4 at hSweepWork
  rw [hRows] at hSweepWork
  change _ ≤ scatterSplitRowWork L*m+sweepSplitVertexWork L*N+(36*L+20)*k+
    39*m+93*n+55*k+13*k.log2+250
  omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
