import CompactTopologicalInput

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM MinCostFlow.Spanner

structure TopoArrays where
  heads : ℕ
  degrees : ℕ
  links : ℕ

def TopoArrays.Fits (space : TopoArrays) (w n m : ℕ) : Prop :=
  space.heads+n ≤ space.degrees ∧ space.degrees+n ≤ space.links ∧ space.links+m < 2^w

/-- In a newest-first prefix, the first matching tail's pointer is its
one-based input position. Zero is the end-of-list sentinel. -/
def topoHead (u : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e::rest => if e.1 = u then rest.length+1 else topoHead u rest

def topoDegree (v : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  rows.countP (fun e => e.2 == v)

/-- The prefix is stored newest-first in the model and by linked input
positions in memory. The link at a record points to an earlier record. -/
structure TopoArrays.Holds (space : TopoArrays) (mem : ℕ → ℕ) (n : ℕ)
    (reversed : List (ℕ × ℕ)) : Prop where
  head : ∀ u < n, mem (space.heads+u) = topoHead u reversed
  degree : ∀ v < n, mem (space.degrees+v) = topoDegree v reversed
  link : ∀ newer e older, reversed = newer++e::older →
    mem (space.links+older.length) = topoHead e.1 older

structure TopoArrays.LoaderRegs (space : TopoArrays) (st : State)
    (cursor remaining added : ℕ) : Prop where
  source : st.regs 0 = cursor
  count : st.regs 1 = remaining
  index : st.regs 2 = added
  headBase : st.regs 3 = space.heads
  degreeBase : st.regs 4 = space.degrees
  linkBase : st.regs 5 = space.links

private def readTopoRow : Stmt :=
  .assign 6 (.load (.reg 0)) ;;
  .assign 7 (.load (.bin .add (.reg 0) (.const 1))) ;;
  .assign 8 (.bin .add (.reg 3) (.reg 6)) ;;
  .assign 9 (.bin .add (.reg 4) (.reg 7))

private def writeTopoRow : Stmt :=
  .store (.bin .add (.reg 5) (.reg 2)) (.load (.reg 8)) ;;
  .store (.reg 8) (.bin .add (.reg 2) (.const 1)) ;;
  .store (.reg 9) (.bin .add (.load (.reg 9)) (.const 1))

private def advanceTopoRow : Stmt :=
  .assign 0 (.bin .add (.reg 0) (.const 2)) ;;
  .assign 1 (.bin .sub (.reg 1) (.const 1)) ;;
  .assign 2 (.bin .add (.reg 2) (.const 1))

private def topoRow : Stmt := readTopoRow ;; writeTopoRow ;; advanceTopoRow

/-- Materialize the successor links and indegrees from the indexed edge tape. -/
def loadTopologicalEdges : Stmt := .loop (.reg 1) topoRow

private def recordTopoEdge (space : TopoArrays) (mem : ℕ → ℕ) (e : ℕ × ℕ)
    (reversed : List (ℕ × ℕ)) : ℕ → ℕ :=
  let linked := Function.update mem (space.links+reversed.length) (topoHead e.1 reversed)
  let headed := Function.update linked (space.heads+e.1) (reversed.length+1)
  Function.update headed (space.degrees+e.2) (topoDegree e.2 reversed+1)

private theorem recordTopoEdge_holds {w n capacity : ℕ} {space : TopoArrays} {mem : ℕ → ℕ}
    {reversed : List (ℕ × ℕ)} {e : ℕ × ℕ} (hFit : space.Fits w n capacity)
    (hOld : space.Holds mem n reversed) (he : e.1 < n ∧ e.2 < n) :
    space.Holds (recordTopoEdge space mem e reversed) n (e::reversed) := by
  obtain ⟨hHead,hDegree,_⟩ := hFit
  constructor
  · intro u hu
    have hd : space.heads+u ≠ space.degrees+e.2 := by omega
    have hl : space.heads+u ≠ space.links+reversed.length := by omega
    by_cases h : e.1 = u
    · subst u
      simp [recordTopoEdge,topoHead,hd]
    · have hn : space.heads+u ≠ space.heads+e.1 := by omega
      unfold recordTopoEdge
      rw [Function.update_of_ne hd,Function.update_of_ne hn,Function.update_of_ne hl]
      simpa [topoHead,h] using hOld.head u hu
  · intro v hv
    have hh : space.degrees+v ≠ space.heads+e.1 := by omega
    have hl : space.degrees+v ≠ space.links+reversed.length := by omega
    by_cases h : e.2 = v
    · subst v
      simp [recordTopoEdge,topoDegree]
    · have hn : space.degrees+v ≠ space.degrees+e.2 := by omega
      unfold recordTopoEdge
      rw [Function.update_of_ne hn,Function.update_of_ne hh,Function.update_of_ne hl]
      simpa [topoDegree,h,beq_iff_eq] using hOld.degree v hv
  · intro newer row older hSplit
    have hd : space.links+older.length ≠ space.degrees+e.2 := by omega
    have hh : space.links+older.length ≠ space.heads+e.1 := by omega
    cases newer with
    | nil =>
      change e::reversed = row::older at hSplit
      obtain ⟨rfl,rfl⟩ := List.cons.inj hSplit
      simp [recordTopoEdge,hd,hh]
    | cons first rest =>
      rw [List.cons_append] at hSplit
      have hRest := (List.cons.inj hSplit).2
      have hLength := congrArg List.length hRest
      simp only [List.length_append,List.length_cons] at hLength
      have hl : space.links+older.length ≠ space.links+reversed.length := by omega
      unfold recordTopoEdge
      rw [Function.update_of_ne hd,Function.update_of_ne hh,Function.update_of_ne hl]
      exact hOld.link rest row older hRest

private theorem topoRow_runs {w n cursor remaining : ℕ} {space : TopoArrays}
    {host : Program} {bits : ℕ → Bool} {st : State} {reversed : List (ℕ × ℕ)}
    (row : ℕ × ℕ) (hCap : 16 ≤ 2^w) (hArgs : space.LoaderRegs st cursor (remaining+1) reversed.length)
    (hFit : space.Fits w n (reversed.length+remaining+1)) (hRoom : cursor+2 ≤ space.heads)
    (hOld : space.Holds st.mem n reversed) (he : row.1 < n ∧ row.2 < n)
    (hU : st.mem cursor = row.1) (hV : st.mem (cursor+1) = row.2) :
    ∃ after, Runs w host bits topoRow st .normal after 54 ∧
      after.mem = recordTopoEdge space st.mem row reversed ∧ after.pos = st.pos ∧
      space.LoaderRegs after (cursor+2) remaining (reversed.length+1) ∧
      (∀ i, 10 ≤ i → after.regs i = st.regs i) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hArgs
  obtain ⟨hHead,hDegree,hLink⟩ := hFit
  let hAddr := space.heads+row.1
  let dAddr := space.degrees+row.2
  let lAddr := space.links+reversed.length
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hCursor : cursor+1 < 2^w := by omega
  have hCursorNext : cursor+2 < 2^w := by omega
  have hRemain : remaining < 2^w := by omega
  have hIndex : reversed.length+1 < 2^w := by omega
  have hAddrFit : hAddr < 2^w := by dsimp [hAddr]; omega
  have dAddrFit : dAddr < 2^w := by dsimp [dAddr]; omega
  have lAddrFit : lAddr < 2^w := by dsimp [lAddr]; omega
  have hDegreeBound : topoDegree row.2 reversed ≤ reversed.length := List.countP_le_length
  have hDegreeFit : topoDegree row.2 reversed+1 < 2^w := by omega
  have hDL : dAddr ≠ lAddr := by dsimp [dAddr,lAddr]; omega
  have hDH : dAddr ≠ hAddr := by dsimp [dAddr,hAddr]; omega
  let loaded := {st with regs := Function.update (Function.update
    (Function.update (Function.update st.regs 6 row.1) 7 row.2) 8 hAddr) 9 dAddr}
  have hRead : Runs w host bits readTopoRow st .normal loaded 19 := by
    refine ⟨4,?_⟩
    simp [readTopoRow,exec,Expr.eval,Expr.size,BinOp.eval,h0,h3,h4,hU,hV,hOne,hCursor,
      loaded,hAddr,dAddr,show space.heads+row.1 < 2^w from hAddrFit,
      show space.degrees+row.2 < 2^w from dAddrFit]
  let written := {loaded with mem := recordTopoEdge space st.mem row reversed}
  have hWrite : Runs w host bits writeTopoRow loaded .normal written 19 := by
    refine ⟨3,?_⟩
    simp [writeTopoRow,exec,Expr.eval,Expr.size,BinOp.eval,h2,h5,loaded,written,hOne,
      hIndex,recordTopoEdge,hAddr,dAddr,
      show space.links+reversed.length < 2^w from lAddrFit,
      show space.degrees+row.2 ≠ space.links+reversed.length from hDL,
      show space.degrees+row.2 ≠ space.heads+row.1 from hDH,
      hOld.head row.1 he.1,hOld.degree row.2 he.2,hDegreeFit]
  let advanced := Function.update (Function.update written.regs 0 (cursor+2)) 1 remaining
  let after := {written with regs := Function.update advanced 2 (reversed.length+1)}
  have hAdvance : Runs w host bits advanceTopoRow written .normal after 14 := by
    refine ⟨3,?_⟩
    simp [advanceTopoRow,exec,Expr.eval,Expr.size,BinOp.eval,after,advanced,written,loaded,h0,h1,h2,
      hOne,hTwo,hCursorNext,hRemain,hIndex]
  have hTail : Runs w host bits (writeTopoRow ;; advanceTopoRow) loaded .normal after 34 :=
    runs_seq_iff.mpr (Or.inr ⟨written,19,14,hWrite,hAdvance,rfl⟩)
  refine ⟨after,runs_seq_iff.mpr (Or.inr ⟨loaded,19,34,hRead,hTail,rfl⟩),rfl,rfl,?_,?_⟩
  · exact ⟨by simp [after,advanced],by simp [after,advanced],by simp [after],
      by simp [after,advanced,written,loaded,h3],by simp [after,advanced,written,loaded,h4],
      by simp [after,advanced,written,loaded,h5]⟩
  · intro i hi
    simp [after,advanced,written,loaded,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
      show i ≠ 6 by omega,show i ≠ 7 by omega,show i ≠ 8 by omega,show i ≠ 9 by omega]

theorem loadTopologicalEdges_runs {w n cursor : ℕ} {space : TopoArrays}
    {host : Program} {bits : ℕ → Bool} {st : State} (reversed todo : List (ℕ × ℕ))
    (hCap : 16 ≤ 2^w) (hArgs : space.LoaderRegs st cursor todo.length reversed.length)
    (hFit : space.Fits w n (reversed.length+todo.length))
    (hSource : cursor+2*todo.length ≤ space.heads) (hTape : ListAt st.mem cursor (endpointWords todo))
    (hOld : space.Holds st.mem n reversed) (hRows : ∀ e ∈ todo, e.1 < n ∧ e.2 < n) :
    ∃ after, Runs w host bits loadTopologicalEdges st .normal after (56*todo.length+2) ∧
      space.Holds after.mem n (todo.reverse++reversed) ∧
      space.LoaderRegs after (cursor+2*todo.length) 0 (reversed.length+todo.length) ∧
      (∀ addr, addr < space.heads ∨ space.links+reversed.length+todo.length ≤ addr →
        after.mem addr = st.mem addr) ∧ after.pos = st.pos ∧
      (∀ i, 10 ≤ i → after.regs i = st.regs i) := by
  induction todo generalizing cursor st reversed with
  | nil =>
    refine ⟨st,?_,by simpa using hOld,by simpa using hArgs,fun _ _ => rfl,rfl,fun _ _ => rfl⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hArgs.count],rfl,rfl,rfl⟩)
  | cons e rest ih =>
    obtain ⟨u,v⟩ := e
    change space.LoaderRegs st cursor (rest.length+1) reversed.length at hArgs
    change space.Fits w n (reversed.length+(rest.length+1)) at hFit
    change cursor+2*(rest.length+1) ≤ space.heads at hSource
    change ListAt st.mem cursor (u::v::endpointWords rest) at hTape
    obtain ⟨hU,tail⟩ := listAt_cons.mp hTape
    obtain ⟨hV,hRest⟩ := listAt_cons.mp tail
    have he := hRows (u,v) List.mem_cons_self
    have hFitRow : space.Fits w n (reversed.length+rest.length+1) := by simpa [Nat.add_assoc] using hFit
    obtain ⟨mid,hStep,hMem,hPos,hMidArgs,hRegs⟩ :=
      topoRow_runs (host := host) (bits := bits) (u,v) hCap hArgs hFitRow
        (by omega) hOld he hU hV
    have ⟨hHead,hDegree,_⟩ := hFit
    have hFrame (addr : ℕ) (h : addr < space.heads ∨ space.links+reversed.length+1 ≤ addr) :
        mid.mem addr = st.mem addr := by
      rw [hMem]
      unfold recordTopoEdge
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    have hMidTape : ListAt mid.mem (cursor+2) (endpointWords rest) := by
      intro i hi
      rw [endpointWords_length] at hi
      exact (hFrame _ (Or.inl (by omega))).trans (by simpa [Nat.add_assoc] using hRest i (by simpa using hi))
    have hMidHolds : space.Holds mid.mem n ((u,v)::reversed) := by
      rw [hMem]
      exact recordTopoEdge_holds hFitRow hOld he
    have hMidFits : space.Fits w n (((u,v)::reversed).length+rest.length) := by
      unfold TopoArrays.Fits at hFit ⊢
      simp only [List.length_cons]
      omega
    obtain ⟨after,hRun,hDone,hAfterArgs,hAfterFrame,hAfterPos,hAfterRegs⟩ := ih ((u,v)::reversed)
      hMidArgs hMidFits (by omega) hMidTape hMidHolds (fun row hr => hRows row (List.mem_cons_of_mem _ hr))
    refine ⟨after,?_,?_,?_,?_,hAfterPos.trans hPos,fun i hi => (hAfterRegs i hi).trans (hRegs i hi)⟩
    · apply runs_loop_iff.mpr
      exact Or.inr (Or.inr ⟨rest.length+1,mid,54,56*rest.length+2,
        by simp [Expr.eval,hArgs.count],by simp,hStep,hRun,by simp [Expr.size]; omega⟩)
    · simpa [List.reverse_cons,List.append_assoc] using hDone
    · simpa [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hAfterArgs
    · intro addr h
      change addr < space.heads ∨ space.links+reversed.length+(rest.length+1) ≤ addr at h
      exact (hAfterFrame addr (by simp only [List.length_cons]; omega)).trans (hFrame addr (by omega))

end GreedyShortcuts.ChainCoverFlow.SparseInput
