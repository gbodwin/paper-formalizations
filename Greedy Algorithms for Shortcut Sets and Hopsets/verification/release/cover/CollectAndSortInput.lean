import SortCompactInput

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.DynSpanner.Program

private def saveBases : Stmt :=
  .seq (.assign 11 (.reg 2)) (.seq (.assign 12 (.reg 3)) (.assign 13 (.reg 4)))

private def initSort : Stmt :=
  .assign 6 (.bin .sub (.reg 2) (.reg 11)) ;;
  .assign 0 (.reg 11) ;;
  .assign 1 (.reg 12) ;;
  .assign 2 (.reg 7) ;;
  .assign 3 (.reg 8) ;;
  .assign 4 (.reg 9) ;;
  .assign 5 (.reg 10)

/-- Compact, sort and remove duplicate raw records in one flow of machine
states. The sort count comes from the collector's final cursor. -/
def collectAndSortInput (translateBase : ℕ) : Stmt :=
  .seq saveBases (.seq collectCompactInput (.seq initSort (sortCompactInput translateBase)))

/-- Start with consecutive raw pairs and supplied scratch addresses.
The sorted outputs and their actual lengths are ready for relabeling. -/
theorem collectAndSortInput_runs {w radix sortBase translateBase opsBase src pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (space : CompactSortSpace) (records : List (ℕ × ℕ))
    (hSort : host.HasAt sortBase (sortProcs sortBase))
    (hTranslate : host.HasAt translateBase (gtProcs sortBase opsBase))
    (hBits : 16 ≤ 2^w) (hRadix : radix^2 ≤ 2^w)
    (hLabels : ∀ e ∈ records, e.1 < radix ∧ e.2 < radix)
    (hSpace : space.Fits records.length w) (hSource : src+2*records.length ≤ space.keysSource)
    (hInput : ListAt mem src (endpointWords records)) :
    let args := [src,records.length,space.keysSource,space.labelsSource,radix,0,0,
      space.keysDest,space.labelsDest,space.keysScratch,space.labelsScratch]
    ∃ finish work, Runs w host bits (collectAndSortInput translateBase) (startState args mem pos)
      .normal finish work ∧
      ListAt finish.mem space.keysDest (sortedKeys radix records) ∧
      ListAt finish.mem space.labelsDest (sortedLabels records) ∧
      finish.regs 2 = space.keysDest ∧ finish.regs 3 = space.labelsDest ∧ finish.regs 13 = radix ∧
      finish.regs 5 = space.labelsScratch ∧ finish.regs 6 = (keepStrict records).length ∧
      finish.regs 7 = (sortedKeys radix records).length ∧ finish.regs 8 = (sortedLabels records).length ∧
      (∀ j, j < space.keysSource ∨ space.labelsScratch+2*records.length ≤ j → finish.mem j = mem j) ∧
      work ≤ 53*records.length+750*records.length*(Nat.log 2 (2*records.length+1)+1)+288 := by
  let args := [src,records.length,space.keysSource,space.labelsSource,radix,0,0,
    space.keysDest,space.labelsDest,space.keysScratch,space.labelsScratch]
  let st := startState args mem pos
  let saved := Function.update (Function.update (Function.update st.regs 11 space.keysSource)
    12 space.labelsSource) 13 radix
  let before := {st with regs := saved}
  have hStart : Runs w host bits saveBases st .normal before 8 := by
    refine ⟨3,?_⟩
    simp [saveBases,exec,Expr.eval,Expr.size,st,args,startState,saved,before]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hSpace
  obtain ⟨mid,collectCost,hCollect,hKeys,hVerts,hFrame,hPos,hK,_,hSaved,hCost⟩ :=
    collectCompactInput_runs (w := w) (host := host) (bits := bits) records (st := before)
      (src := src) (keys := space.keysSource) (verts := space.labelsSource) (radix := radix)
      (by simp [before,saved,st,args,startState]) (by simp [before,saved,st,args,startState])
      (by simp [before,saved,st,args,startState]) (by simp [before,saved,st,args,startState])
      (by simp [before,saved,st,args,startState]) hInput hLabels hRadix hSource h1 (by omega)
  let n := (keepStrict records).length
  have hCount := keepStrict_length_le records
  change n ≤ records.length at hCount
  have hAfter7 : mid.regs 7 = space.keysDest := (hSaved 7 (by decide)).trans rfl
  have hAfter8 : mid.regs 8 = space.labelsDest := (hSaved 8 (by decide)).trans rfl
  have hAfter9 : mid.regs 9 = space.keysScratch := (hSaved 9 (by decide)).trans rfl
  have hAfter10 : mid.regs 10 = space.labelsScratch := (hSaved 10 (by decide)).trans rfl
  have hAfter11 : mid.regs 11 = space.keysSource := (hSaved 11 (by decide)).trans rfl
  have hAfter12 : mid.regs 12 = space.labelsSource := (hSaved 12 (by decide)).trans rfl
  have hAfter13 : mid.regs 13 = radix := (hSaved 13 (by decide)).trans rfl
  have hSmall : n < 2^w := by omega
  let count := Function.update mid.regs 6 n
  let inputs := Function.update (Function.update count 0 space.keysSource) 1 space.labelsSource
  let outputs := Function.update (Function.update inputs 2 space.keysDest) 3 space.labelsDest
  let scratch := Function.update (Function.update outputs 4 space.keysScratch) 5 space.labelsScratch
  let sortedStart := {mid with regs := scratch}
  have hInit : Runs w host bits initSort mid .normal sortedStart 22 := by
    have hn : space.keysSource+n-space.keysSource = n := by omega
    change mid.regs 2 = space.keysSource+n at hK
    refine ⟨7,?_⟩
    simp [initSort,exec,Expr.eval,Expr.size,BinOp.eval,hK,hn,hSmall,hAfter7,hAfter8,hAfter9,hAfter10,
      hAfter11,hAfter12,sortedStart,scratch,outputs,inputs,count]
  have hSpace' : space.Fits n w := ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨finish,sortCost,hSorted,hSortedKeys,hSortedLabels,hR7,hR8,hRegs,hSortFrame,hSortCost⟩ :=
    sortCompactInput_runs (w := w) (bits := bits) (st := sortedStart) space records hSort hTranslate hBits
      hRadix hLabels hSpace' (by simp [sortedStart,scratch,outputs,inputs,count])
      (by simp [sortedStart,scratch,outputs,inputs,count]) (by simp [sortedStart,scratch,outputs])
      (by simp [sortedStart,scratch,outputs]) (by simp [sortedStart,scratch]) (by simp [sortedStart,scratch])
      (by simp [sortedStart,scratch,outputs,inputs,count,n]) hKeys hVerts
  have hTail : Runs w host bits (.seq initSort (sortCompactInput translateBase)) mid .normal finish
      (22+sortCost+1) := runs_seq_iff.mpr (Or.inr ⟨sortedStart,22,sortCost,hInit,hSorted,rfl⟩)
  have hMiddle : Runs w host bits (.seq collectCompactInput (.seq initSort (sortCompactInput translateBase)))
      before .normal finish (collectCost+(22+sortCost+1)+1) :=
    runs_seq_iff.mpr (Or.inr ⟨mid,collectCost,_,hCollect,hTail,rfl⟩)
  refine ⟨finish,8+(collectCost+(22+sortCost+1)+1)+1,
    runs_seq_iff.mpr (Or.inr ⟨before,8,_,hStart,hMiddle,rfl⟩),hSortedKeys,hSortedLabels,
    ?_,?_,?_,?_,?_,hR7,hR8,?_,?_⟩
  · exact (hRegs 2 (by decide) (by decide)).trans (by simp [sortedStart,scratch,outputs])
  · exact (hRegs 3 (by decide) (by decide)).trans (by simp [sortedStart,scratch,outputs])
  · exact (hRegs 13 (by decide) (by decide)).trans (by simp [sortedStart,scratch,outputs,inputs,count,hAfter13])
  · exact (hRegs 5 (by decide) (by decide)).trans (by simp [sortedStart,scratch])
  · exact (hRegs 6 (by decide) (by decide)).trans (by simp [sortedStart,scratch,outputs,inputs,count,n])
  · intro i hi
    change ∀ j, j < space.keysSource ∨ space.labelsScratch+2*n ≤ j → finish.mem j = mid.mem j at hSortFrame
    change i < space.keysSource ∨ space.labelsScratch+2*records.length ≤ i at hi
    exact (hSortFrame i (by omega)).trans (hFrame i (by omega) (by omega))
  · change sortCost ≤ 750*n*(Nat.log 2 (2*n+1)+1)+253 at hSortCost
    have hLog := Nat.log_mono_right (b := 2) (show 2*n+1 ≤ 2*records.length+1 by omega)
    have hMain := Nat.mul_le_mul (Nat.mul_le_mul_left 750 hCount) (Nat.add_le_add_right hLog 1)
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
