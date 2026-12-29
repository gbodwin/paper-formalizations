import NativeCoverPublicEntry
import WordRAM.Module

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput MinCostFlow.DynSpanner.Program MinCostFlow.Spanner

private def solverRunner (solver : WordRAMCostedSolver) : List Stmt :=
  runner solver.program solver.wordConstant 2

private def encoderBase (solver : WordRAMCostedSolver) : ℕ := 2+(solverRunner solver).length

private def firstSolverProcedures (base : ℕ) : List Stmt :=
  [encodePackedRequest (base+2) (base+3),solveDecodeBody 2 (base+8),
   requestWidthBody (base+4) (base+5),encodePackedFieldsBody (base+6),
   sumFieldBitsBody (base+5),log2Word,encodePackedField (base+7),encodeIntWord,
   decodeAmountsLoop (base+9),decodeAmount,solveFirstAndExpose base (base+1)]

private def sortBase (solver : WordRAMCostedSolver) : ℕ := encoderBase solver+11
private def translateBase (solver : WordRAMCostedSolver) : ℕ :=
  sortBase solver+(sortProcs (sortBase solver)).length
private def relabelProc (solver : WordRAMCostedSolver) : ℕ :=
  translateBase solver+(gtProcs (sortBase solver) 0).length
private def zeroBase (solver : WordRAMCostedSolver) : ℕ := relabelProc solver+1
private def writerBase (solver : WordRAMCostedSolver) : ℕ := zeroBase solver+zeroRangeProcs.length

private def firstWriterProcedures (base : ℕ) : List Stmt :=
  [buildFirstSplitTapes (base+1) (base+2) (base+3) (base+4) (base+5),
   writeRequestHeader (base+6),writeRequestArc (base+7),writeAllSplitVertexArcs (base+2),
   writeRankedSplitArcs (base+2),writeSplitSupply (base+8),writeRequestBlock (base+8) 2,
   writeRequestBlock (base+8) 5,writeRequestField]

def nativeCoverExtractionBase (solver : WordRAMCostedSolver) : ℕ := writerBase solver+9

def nativeCoverRawStage (solver : WordRAMCostedSolver) : Stmt :=
  rawCoverFirstSolve (translateBase solver) (relabelProc solver) (zeroBase solver)
    (writerBase solver) (encoderBase solver+10)

private def coverFront (solver : WordRAMCostedSolver) (finish : ℕ → Stmt) : List Stmt :=
  [nativeCoverEntry 1,nativeCoverRawStage solver ;; finish (nativeCoverExtractionBase solver)]

/-- Assemble the public entry, relocation of the exact guest and its
codec, the raw compiler, and the caller's extraction bodies. -/
def nativeCoverProgram (solver : WordRAMCostedSolver) (finish : ℕ → Stmt)
    (extraction : ℕ → List Stmt) : Program :=
  ⟨coverFront solver finish ++ solverRunner solver ++ firstSolverProcedures (encoderBase solver) ++
    sortProcs (sortBase solver) ++ gtProcs (sortBase solver) 0 ++ [relabelCompactPair (sortBase solver)] ++
    zeroRangeProcs ++ firstWriterProcedures (writerBase solver) ++ extraction (nativeCoverExtractionBase solver)⟩

private theorem coverSectionAt {host : Program} {base : ℕ} (front body tail : List Stmt)
    (hLen : front.length = base) (h : host.procs = front ++ (body ++ tail)) : host.HasAt base body := by
  subst base
  intro i hi
  rw [h]
  exact Program.hasAt_append_mid front body tail i hi

private theorem coverProcedureAt {host : Program} {base i : ℕ} {bodies : List Stmt} {body : Stmt}
    (h : host.HasAt base bodies) (hi : bodies[i]? = some body) :
    host.procs[base+i]? = some body := by
  have hBound : i < bodies.length := by
    by_contra hMissing
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hMissing)] at hi
    contradiction
  exact (h i hBound).trans ((List.getElem?_eq_getElem hBound).symm.trans hi)

private theorem nativeEncoderAt (solver : WordRAMCostedSolver) (finish : ℕ → Stmt)
    (extraction : ℕ → List Stmt) :
    (nativeCoverProgram solver finish extraction).HasAt (encoderBase solver)
      (firstSolverProcedures (encoderBase solver)) := by
  let front := coverFront solver finish ++ solverRunner solver
  have hLen : front.length = encoderBase solver := by simp [front,coverFront,encoderBase]; omega
  refine coverSectionAt front _ (sortProcs (sortBase solver) ++ gtProcs (sortBase solver) 0 ++
    [relabelCompactPair (sortBase solver)] ++ zeroRangeProcs ++ firstWriterProcedures (writerBase solver) ++
    extraction (nativeCoverExtractionBase solver)) hLen ?_
  simp only [nativeCoverProgram,front,List.append_assoc]

def nativeCoverProgram_solver (solver : WordRAMCostedSolver) (finish : ℕ → Stmt)
    (extraction : ℕ → List Stmt) : NativeFirstSolverLayout solver (nativeCoverProgram solver finish extraction) := by
  let base := encoderBase solver
  have h := nativeEncoderAt solver finish extraction
  refine {
    encodeProc := base
    solveProc := base+1
    widthProc := base+2
    fieldsProc := base+3
    scanProc := base+4
    logProc := base+5
    inputFieldProc := base+6
    intProc := base+7
    runnerProc := 2
    decodeLoopProc := base+8
    decodeWordProc := base+9
    encodeAt := coverProcedureAt (i := 0) h rfl
    solveAt := coverProcedureAt (i := 1) h rfl
    widthAt := coverProcedureAt (i := 2) h rfl
    fieldsAt := coverProcedureAt (i := 3) h rfl
    scanAt := coverProcedureAt (i := 4) h rfl
    logAt := coverProcedureAt (i := 5) h rfl
    inputFieldAt := coverProcedureAt (i := 6) h rfl
    intAt := coverProcedureAt (i := 7) h rfl
    runnerAt := ?_
    decodeLoopAt := coverProcedureAt (i := 8) h rfl
    decodeWordAt := coverProcedureAt (i := 9) h rfl }
  exact coverSectionAt (coverFront solver finish) (solverRunner solver)
    (firstSolverProcedures base ++ sortProcs (sortBase solver) ++ gtProcs (sortBase solver) 0 ++
      [relabelCompactPair (sortBase solver)] ++ zeroRangeProcs ++ firstWriterProcedures (writerBase solver) ++
      extraction (nativeCoverExtractionBase solver)) rfl (by
    simp only [nativeCoverProgram,base,List.append_assoc])

private def beforeSort (solver : WordRAMCostedSolver) (finish : ℕ → Stmt) : List Stmt :=
  coverFront solver finish ++ solverRunner solver ++ firstSolverProcedures (encoderBase solver)

private theorem beforeSort_length (solver : WordRAMCostedSolver) (finish : ℕ → Stmt) :
    (beforeSort solver finish).length = sortBase solver := by
  simp [beforeSort,coverFront,sortBase,encoderBase,firstSolverProcedures,Nat.add_assoc]
  omega

private def beforeWriter (solver : WordRAMCostedSolver) (finish : ℕ → Stmt) : List Stmt :=
  beforeSort solver finish ++ sortProcs (sortBase solver) ++ gtProcs (sortBase solver) 0 ++
    [relabelCompactPair (sortBase solver)] ++ zeroRangeProcs

private theorem beforeWriter_length (solver : WordRAMCostedSolver) (finish : ℕ → Stmt) :
    (beforeWriter solver finish).length = writerBase solver := by
  simp [beforeWriter,beforeSort_length,writerBase,zeroBase,relabelProc,translateBase,Nat.add_assoc]
  omega

private theorem nativeWriterAt (solver : WordRAMCostedSolver) (finish : ℕ → Stmt)
    (extraction : ℕ → List Stmt) :
    (nativeCoverProgram solver finish extraction).HasAt (writerBase solver)
      (firstWriterProcedures (writerBase solver)) := by
  refine coverSectionAt (beforeWriter solver finish) _ (extraction (nativeCoverExtractionBase solver))
    (beforeWriter_length solver finish) ?_
  simp only [nativeCoverProgram,beforeWriter,beforeSort,List.append_assoc]

def nativeCoverProgram_compiler (solver : WordRAMCostedSolver) (finish : ℕ → Stmt)
    (extraction : ℕ → List Stmt) : NativeSplitCompiler (nativeCoverProgram solver finish extraction) := by
  let host := nativeCoverProgram solver finish extraction
  let sort := sortBase solver
  let trans := translateBase solver
  let row := relabelProc solver
  let zeros := zeroBase solver
  let writer := writerBase solver
  let beforeTrans := beforeSort solver finish ++ sortProcs sort
  let beforeRow := beforeTrans ++ gtProcs sort 0
  let beforeZero := beforeRow ++ [relabelCompactPair sort]
  have hTrans : beforeTrans.length = trans := by simp [beforeTrans,beforeSort_length,trans,translateBase,sort]
  have hRow : beforeRow.length = row := by simp [beforeRow,hTrans,row,relabelProc,trans,sort]
  have hZero : beforeZero.length = zeros := by simp [beforeZero,hRow,zeros,zeroBase,row]
  have h := nativeWriterAt solver finish extraction
  let later := firstWriterProcedures writer ++ extraction (nativeCoverExtractionBase solver)
  refine {
    sortBase := sort
    translateBase := trans
    opsBase := 0
    rowProc := row
    zeroBase := zeros
    builderProc := writer
    headerProc := writer+1
    arcProc := writer+2
    localProc := writer+3
    rankedProc := writer+4
    supplyProc := writer+5
    headerBlock := writer+6
    arcBlock := writer+7
    fieldProc := writer+8
    sortAt := ?_
    translateAt := ?_
    rowAt := ?_
    zeroAt := ?_
    builderAt := coverProcedureAt (i := 0) h rfl
    headerAt := coverProcedureAt (i := 1) h rfl
    arcAt := coverProcedureAt (i := 2) h rfl
    localAt := coverProcedureAt (i := 3) h rfl
    rankedAt := coverProcedureAt (i := 4) h rfl
    supplyAt := coverProcedureAt (i := 5) h rfl
    headerBlockAt := coverProcedureAt (i := 6) h rfl
    arcBlockAt := coverProcedureAt (i := 7) h rfl
    fieldAt := coverProcedureAt (i := 8) h rfl }
  · change host.HasAt (sortBase solver) (sortProcs sort)
    refine coverSectionAt (beforeSort solver finish) _
      (gtProcs sort 0 ++ [relabelCompactPair sort] ++ zeroRangeProcs ++ later)
      (beforeSort_length solver finish) ?_
    simp only [host,nativeCoverProgram,beforeSort,sort,later,writer,List.append_assoc]
  · change host.HasAt trans (gtProcs sort 0)
    refine coverSectionAt beforeTrans _ ([relabelCompactPair sort] ++ zeroRangeProcs ++ later) hTrans ?_
    simp only [host,nativeCoverProgram,beforeTrans,beforeSort,sort,later,writer,List.append_assoc]
  · have hAt : host.HasAt row [relabelCompactPair sort] := by
      refine coverSectionAt beforeRow _ (zeroRangeProcs ++ later) hRow ?_
      simp only [host,nativeCoverProgram,beforeRow,beforeTrans,beforeSort,sort,later,writer,List.append_assoc]
    exact coverProcedureAt (i := 0) hAt rfl
  · change host.HasAt zeros zeroRangeProcs
    refine coverSectionAt beforeZero _ later hZero ?_
    simp only [host,nativeCoverProgram,beforeZero,beforeRow,beforeTrans,beforeSort,sort,later,writer,List.append_assoc]

theorem nativeCoverProgram_solverProc (solver : WordRAMCostedSolver) (finish : ℕ → Stmt)
    (extraction : ℕ → List Stmt) :
    (nativeCoverProgram solver finish extraction).procs[encoderBase solver+10]? =
      some (solveFirstAndExpose (nativeCoverProgram_solver solver finish extraction).encodeProc
        (nativeCoverProgram_solver solver finish extraction).solveProc) :=
  coverProcedureAt (i := 10) (nativeEncoderAt solver finish extraction) rfl

theorem nativeCoverRawStage_eq (solver : WordRAMCostedSolver) (finish : ℕ → Stmt)
    (extraction : ℕ → List Stmt) :
    nativeCoverRawStage solver =
      (nativeCoverProgram_compiler solver finish extraction).solveFirst (encoderBase solver+10) := rfl

theorem nativeCoverProgram_extractionAt (solver : WordRAMCostedSolver) (finish : ℕ → Stmt)
    (extraction : ℕ → List Stmt) : (nativeCoverProgram solver finish extraction).HasAt
      (nativeCoverExtractionBase solver) (extraction (nativeCoverExtractionBase solver)) := by
  let front := beforeWriter solver finish ++ firstWriterProcedures (writerBase solver)
  have hLen : front.length = nativeCoverExtractionBase solver := by
    simp [front,beforeWriter_length,nativeCoverExtractionBase,firstWriterProcedures]
  refine coverSectionAt front _ [] hLen ?_
  simp only [nativeCoverProgram,front,beforeWriter,beforeSort,List.append_assoc,List.append_nil]

/-- The concrete procedure table supports standard input and output once a
verified extraction continuation is appended. -/
theorem nativeCoverProgram_runsTo {w n ell work extractWork : ℕ} (solver : WordRAMCostedSolver)
    (finish : ℕ → Stmt) (extraction : ℕ → List Stmt) (records : List (ℕ × ℕ)) (out : List ℕ)
    {mid after : State} (hFit : nativeCoverSolverStart records.length < 2^w)
    (hRaw : Runs w (nativeCoverProgram solver finish extraction) (fun _ => false) (nativeCoverRawStage solver)
      (startState (nativeCoverRawArgs n records.length) (initMem (nativeCoverInput n ell records)) 0)
      .normal mid work)
    (hExtract : Runs w (nativeCoverProgram solver finish extraction) (fun _ => false)
      (finish (nativeCoverExtractionBase solver)) mid (.returned out.length) after extractWork)
    (hOut : ListAt after.mem 0 out) :
    RunsTo w (nativeCoverProgram solver finish extraction) (nativeCoverInput n ell records)
      (fun _ => false) out (work+extractWork+50) := by
  have hRun : Runs w (nativeCoverProgram solver finish extraction) (fun _ => false)
      (nativeCoverRawStage solver ;; finish (nativeCoverExtractionBase solver))
      (startState (nativeCoverRawArgs n records.length) (initMem (nativeCoverInput n ell records)) 0)
      (.returned out.length) after (work+extractWork+1) :=
    runs_seq_iff.mpr (Or.inr ⟨mid,work,extractWork,hRaw,hExtract,rfl⟩)
  simpa only [Nat.add_assoc] using
    (nativeCoverEntry_runsTo (pipeline := 1) records out rfl rfl hFit hRun hOut)

end GreedyShortcuts.ChainCoverFlow.SparseInput
