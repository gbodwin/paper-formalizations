import PreparedCoverHost

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec

private def helperBase (guest : Program) (constant : ℕ) : ℕ :=
  1+(runner guest constant 1).length

private def helperTable (base : ℕ) : List Stmt :=
  [encodePackedRequest (base+3) (base+4),
   solveDecodeBody 1 (base+9),
   encodeSolveBody base (base+1),
   requestWidthBody (base+5) (base+6),
   encodePackedFieldsBody (base+7),sumFieldBitsBody (base+6),log2Word,
   encodePackedField (base+8),encodeIntWord,decodeAmountsLoop (base+10),decodeAmount,
   emitResidualRows (base+12),emitResidualRow (base+13),emitResidualArc,
   buildAuxiliaryTapes (base+15) (base+16) (base+17) (base+18),
   writeRequestHeader (base+19),writeAuxiliaryRows (base+20) 1,writeAuxiliaryRows (base+21) 4,
   writeAuxiliarySupply (base+24),writeRequestBlock (base+24) 2,
   writeAuxiliaryStartRow (base+22),writeAuxiliaryResidualRow (base+22),
   writeRequestArc (base+23),writeRequestBlock (base+24) 5,writeRequestField]

private def coverEntry (base : ℕ) : Stmt :=
  .seq (encodeSolvePrefix base (base+1))
    (.seq (residualFromHostReply (base+11))
      (.seq (auxiliaryFromResidual (base+14))
        (.seq (.call 13 (base+2) [.reg 6,.reg 10,.reg 9,.reg 11]) (.ret (.reg 13)))))

/-- Put the entry first, then relocate the actual guest, then install
the two request builders and both codecs at consecutive indices. -/
def preparedCoverProgram (guest : Program) (constant : ℕ) : Program :=
  let base := helperBase guest constant
  ⟨([coverEntry base]++runner guest constant 1)++helperTable base⟩

private theorem helperAt (guest : Program) (constant i : ℕ) :
    (preparedCoverProgram guest constant).procs[helperBase guest constant+i]? =
      (helperTable (helperBase guest constant))[i]? := by
  let base := helperBase guest constant
  let front := [coverEntry base]++runner guest constant 1
  have hLen : front.length = base := by simp [front,base,helperBase,Nat.add_comm]
  change (front++helperTable base)[base+i]? = (helperTable base)[i]?
  rw [List.getElem?_append_right (by rw [hLen]; omega),hLen]
  rw [show base+i-base = i by omega]

private theorem runnerAt (guest : Program) (constant : ℕ) :
    (preparedCoverProgram guest constant).HasAt 1 (runner guest constant 1) := by
  intro i hi
  let base := helperBase guest constant
  let guestCode := runner guest constant 1
  have hInside : 1+i < ([coverEntry base]++guestCode).length := by
    simp only [List.singleton_append,List.length_cons]
    have hIndex : i < guestCode.length := hi
    omega
  change (([coverEntry base]++guestCode)++helperTable base)[1+i]? = some guestCode[i]
  rw [List.getElem?_append_left hInside,Nat.add_comm 1 i]
  change guestCode[i]? = some guestCode[i]
  exact List.getElem?_eq_getElem hi

/-- The table facts for the constructed program follow from its actual
procedure list. No supplied linking hypothesis is required. -/
def preparedCoverLayout (solver : WordRAMCostedSolver) :
    PreparedCoverLayout solver (preparedCoverProgram solver.program solver.wordConstant) := by
  let base := helperBase solver.program solver.wordConstant
  refine {
    encodeProc := base
    solveProc := base+1
    roundProc := base+2
    widthProc := base+3
    fieldsProc := base+4
    scanProc := base+5
    logProc := base+6
    inputFieldProc := base+7
    intProc := base+8
    runnerProc := 1
    decodeLoopProc := base+9
    decodeWordProc := base+10
    residualLoopProc := base+11
    residualRowProc := base+12
    residualArcProc := base+13
    builderProc := base+14
    headerProc := base+15
    startLoopProc := base+16
    auxLoopProc := base+17
    supplyProc := base+18
    headerBlockProc := base+19
    startRowProc := base+20
    auxRowProc := base+21
    arcProc := base+22
    arcBlockProc := base+23
    writeFieldProc := base+24
    encodeAt := (helperAt _ _ 0).trans rfl
    solveAt := (helperAt _ _ 1).trans rfl
    roundAt := (helperAt _ _ 2).trans rfl
    widthAt := (helperAt _ _ 3).trans rfl
    fieldsAt := (helperAt _ _ 4).trans rfl
    scanAt := (helperAt _ _ 5).trans rfl
    logAt := (helperAt _ _ 6).trans rfl
    inputFieldAt := (helperAt _ _ 7).trans rfl
    intAt := (helperAt _ _ 8).trans rfl
    runnerAt := runnerAt _ _
    decodeLoopAt := (helperAt _ _ 9).trans rfl
    decodeWordAt := (helperAt _ _ 10).trans rfl
    residualLoopAt := (helperAt _ _ 11).trans rfl
    residualRowAt := (helperAt _ _ 12).trans rfl
    residualArcAt := (helperAt _ _ 13).trans rfl
    builderAt := (helperAt _ _ 14).trans rfl
    headerAt := (helperAt _ _ 15).trans rfl
    startLoopAt := (helperAt _ _ 16).trans rfl
    auxLoopAt := (helperAt _ _ 17).trans rfl
    supplyAt := (helperAt _ _ 18).trans rfl
    headerBlockAt := (helperAt _ _ 19).trans rfl
    startRowAt := (helperAt _ _ 20).trans rfl
    auxRowAt := (helperAt _ _ 21).trans rfl
    arcAt := (helperAt _ _ 22).trans rfl
    arcBlockAt := (helperAt _ _ 23).trans rfl
    writeFieldAt := (helperAt _ _ 24).trans rfl }

theorem preparedCoverProgram_entry (solver : WordRAMCostedSolver) :
    (preparedCoverProgram solver.program solver.wordConstant).procs[0]? =
      some (preparedCoverLayout solver).body := rfl

end GreedyShortcuts.ChainCoverFlow.SparseInput
