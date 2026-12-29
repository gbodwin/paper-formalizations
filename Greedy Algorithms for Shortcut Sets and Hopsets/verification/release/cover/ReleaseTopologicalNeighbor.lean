import SeedTopologicalStack

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.Spanner

/-- The preceding link always fits in the already scanned part of the tape. -/
theorem topoHead_le_length (u : ℕ) (rows : List (ℕ × ℕ)) : topoHead u rows ≤ rows.length := by
  induction rows with
  | nil => rfl
  | cons e rest ih =>
    rw [topoHead,List.length_cons]
    split
    · exact le_rfl
    · omega

/-- A reversed-list decomposition identifies the same row in the native
forward edge tape. The older suffix length is the zero-based slot. -/
theorem topological_tape_row {mem : ℕ → ℕ} {cursor : ℕ} {rows newer older : List (ℕ × ℕ)}
    {e : ℕ × ℕ} (hTape : ListAt mem cursor (endpointWords rows))
    (hSplit : rows.reverse = newer++e::older) :
    mem (cursor+2*older.length) = e.1 ∧ mem (cursor+2*older.length+1) = e.2 := by
  have hRows := congrArg List.reverse hSplit
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at hRows
  rw [hRows] at hTape
  have hApp : endpointWords (older.reverse++e::newer.reverse) =
      endpointWords older.reverse++endpointWords (e::newer.reverse) := by
    simp [endpointWords,List.flatMap_append]
  rw [hApp] at hTape
  have hSuffix := (listAt_append.mp hTape).2
  rw [endpointWords_length,List.length_reverse] at hSuffix
  obtain ⟨u,v⟩ := e
  change ListAt mem (cursor+2*older.length) (u::v::endpointWords newer.reverse) at hSuffix
  exact ⟨(listAt_cons.mp hSuffix).1,(listAt_cons.mp (listAt_cons.mp hSuffix).2).1⟩

private def readNeighbor : Stmt :=
  .assign 7 (.bin .sub (.reg 8) (.const 1)) ;;
  .assign 8 (.load (.bin .add (.reg 5) (.reg 7))) ;;
  .assign 9 (.load (.bin .add (.bin .add (.reg 16) (.bin .mul (.const 2) (.reg 7))) (.const 1))) ;;
  .assign 6 (.bin .add (.reg 4) (.reg 9)) ;;
  .assign 0 (.bin .sub (.load (.reg 6)) (.const 1))

private def pushNeighbor : Stmt :=
  .store (.reg 13) (.reg 9) ;;
  .assign 13 (.bin .add (.reg 13) (.const 1))

private def enqueueNeighbor : Stmt := .cond (.bin .eq (.reg 0) (.const 0)) pushNeighbor .nop

private def updateNeighbor : Stmt := .store (.reg 6) (.reg 0) ;; enqueueNeighbor

/-- Follow one link and decrement its head's indegree. A head that reaches
zero is pushed onto the ready stack. -/
def releaseTopologicalNeighbor : Stmt := readNeighbor ;; updateNeighbor

def releasedReadyWord (oldDegree v : ℕ) : List ℕ := if oldDegree-1 = 0 then [v] else []

def releaseNeighborMemory (mem : ℕ → ℕ) (degreeAddr stackAddr oldDegree v : ℕ) : ℕ → ℕ :=
  let degrees := Function.update mem degreeAddr (oldDegree-1)
  if oldDegree-1 = 0 then Function.update degrees stackAddr v else degrees

theorem releaseTopologicalNeighbor_runs {w n m src slot v link oldDegree stack : ℕ}
    {space : TopoArrays} {host : Program} {bits : ℕ → Bool} {st : State}
    (hCap : 16 ≤ 2^w) (hFit : space.Fits w n m) (hSource : src+2*m ≤ space.heads)
    (hSlot : slot < m) (hV : v < n) (hOld : oldDegree < 2^w)
    (hStackFit : stack+1 < 2^w)
    (hSourceReg : st.regs 16 = src) (hLinkReg : st.regs 5 = space.links)
    (hDegreesReg : st.regs 4 = space.degrees) (hPtr : st.regs 8 = slot+1) (hStack : st.regs 13 = stack)
    (hLink : st.mem (space.links+slot) = link) (hReadV : st.mem (src+2*slot+1) = v)
    (hReadDegree : st.mem (space.degrees+v) = oldDegree) :
    let emitted := releasedReadyWord oldDegree v
    ∃ after work, Runs w host bits releaseTopologicalNeighbor st .normal after work ∧
      after.mem = releaseNeighborMemory st.mem (space.degrees+v) stack oldDegree v ∧
      after.regs 8 = link ∧ after.regs 13 = stack+emitted.length ∧ after.pos = st.pos ∧
      (∀ i, i ≠ 0 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 13 → after.regs i = st.regs i) ∧
      work ≤ 48 := by
  obtain ⟨hHead,hDegree,hLinks⟩ := hFit
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hZero : 0 < 2^w := by omega
  have hMul : 2*slot < 2^w := by omega
  have hArcBase : src+2*slot < 2^w := by omega
  have hArc : src+2*slot+1 < 2^w := by omega
  have hSlotFit : slot < 2^w := by omega
  have hLinkAddr : space.links+slot < 2^w := by omega
  have hDec : oldDegree-1 < 2^w := by omega
  have hDegreeAddr : space.degrees+v < 2^w := by omega
  let leading := Function.update (Function.update (Function.update st.regs 7 slot) 8 link) 9 v
  let readRegs := Function.update (Function.update leading 6 (space.degrees+v)) 0 (oldDegree-1)
  let read := {st with regs := readRegs}
  have hRunRead : Runs w host bits readNeighbor st .normal read 31 := by
    refine ⟨5,?_⟩
    simp [readNeighbor,exec,Expr.eval,Expr.size,BinOp.eval,read,readRegs,leading,
      hOne,hTwo,hMul,hArcBase,hArc,hSlotFit,hLinkAddr,hDec,hDegreeAddr,hSourceReg,hLinkReg,
      hDegreesReg,hPtr,hLink,hReadV,hReadDegree]
  let decMem := Function.update st.mem (space.degrees+v) (oldDegree-1)
  let dec := {read with mem := decMem}
  have hRunDec : Runs w host bits (.store (.reg 6) (.reg 0)) read .normal dec 3 := by
    refine ⟨1,?_⟩
    simp [exec,Expr.eval,Expr.size,dec,decMem,read,readRegs]
  by_cases hz : oldDegree-1 = 0
  · let pushed := Function.update decMem stack v
    let after := {dec with mem := pushed, regs := Function.update dec.regs 13 (stack+1)}
    have hBranch : Runs w host bits enqueueNeighbor dec .normal after 12 := by
      refine ⟨3,?_⟩
      simp [enqueueNeighbor,pushNeighbor,exec,Expr.eval,Expr.size,BinOp.eval,after,pushed,dec,decMem,
        read,readRegs,leading,hOne,hZero,hz,hStack,hStackFit]
    have hUpdate : Runs w host bits updateNeighbor read .normal after 16 :=
      runs_seq_iff.mpr (Or.inr ⟨dec,3,12,hRunDec,hBranch,rfl⟩)
    refine ⟨after,48,runs_seq_iff.mpr (Or.inr ⟨read,31,16,hRunRead,hUpdate,rfl⟩),?_,?_,?_,rfl,?_,le_rfl⟩
    · simp [after,pushed,decMem,releaseNeighborMemory,hz]
    · simp [after,dec,read,readRegs,leading]
    · simp [after,releasedReadyWord,hz]
    · intro i hi0 hi6 hi7 hi8 hi9 hi13
      simp [after,dec,read,readRegs,leading,hi0,hi6,hi7,hi8,hi9,hi13]
  · have hBranch : Runs w host bits enqueueNeighbor dec .normal dec 5 := by
      refine ⟨2,?_⟩
      simp [enqueueNeighbor,exec,Expr.eval,Expr.size,BinOp.eval,dec,read,readRegs,hZero,hz]
    have hUpdate : Runs w host bits updateNeighbor read .normal dec 9 :=
      runs_seq_iff.mpr (Or.inr ⟨dec,3,5,hRunDec,hBranch,rfl⟩)
    refine ⟨dec,41,runs_seq_iff.mpr (Or.inr ⟨read,31,9,hRunRead,hUpdate,rfl⟩),?_,?_,?_,rfl,?_,by omega⟩
    · simp [dec,decMem,releaseNeighborMemory,hz]
    · simp [dec,read,readRegs,leading]
    · simp [dec,read,readRegs,leading,releasedReadyWord,hz,hStack]
    · intro i hi0 hi6 hi7 hi8 hi9 _
      simp [dec,read,readRegs,leading,hi0,hi6,hi7,hi8,hi9]

end GreedyShortcuts.ChainCoverFlow.SparseInput
