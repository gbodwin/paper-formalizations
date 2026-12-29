import EmitCoverChain

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec

/-- Standard output starts with the chain count. Each chain's length
precedes its list of original numeric labels. Empty chains have length zero. -/
def decodedCoverWords (out : DecodedCover) : List ℕ :=
  out.slots :: (List.finRange out.slots).flatMap (fun i => out.chains[i.val].length::out.chains[i.val])

private def coverPayload {n k : ℕ} (nodes : Fin k → List (Fin n)) (label : Fin n → ℕ)
    (slots : List (Fin k)) : List ℕ :=
  slots.flatMap (fun i => (nodes i).length::(nodes i).map label)

private def emitChainCallArgs : List Expr :=
  [.reg 0,.load (.bin .add (.reg 3) (.reg 1)),.load (.bin .add (.reg 4) (.reg 1)),.reg 5,.reg 6,.reg 7]

private def emitChainSlot (chainProc : ℕ) : Stmt :=
  .call 0 chainProc emitChainCallArgs ;;
  .assign 1 (.bin .add (.reg 1) (.const 1)) ;;
  .assign 2 (.bin .sub (.reg 2) (.const 1))

private def emitChainSlots (chainProc : ℕ) : Stmt := .loop (.reg 2) (emitChainSlot chainProc)

private def emitCoverHeader : Stmt :=
  .store (.reg 0) (.reg 2) ;; .assign 0 (.bin .add (.reg 0) (.const 1))

/-- Serialize all chains by token number. The return word is the end
address, so the caller can copy exactly the produced prefix. -/
def emitCoverOutput (chainProc : ℕ) : Stmt :=
  emitCoverHeader ;; emitChainSlots chainProc ;; .ret (.reg 0)

def emitCoverOutputArgs (marks : CoverMarkTapes) (tape : CoverLabelTape) (dest k : ℕ) : List ℕ :=
  [dest,0,k,marks.heads,marks.lengths,marks.links,tape.order,tape.labels]

private structure EmitSlotsRegisters (marks : CoverMarkTapes) (tape : CoverLabelTape)
    (dest current count : ℕ) (st : State) : Prop where
  dest_eq : st.regs 0 = dest
  current_eq : st.regs 1 = current
  count_eq : st.regs 2 = count
  heads_eq : st.regs 3 = marks.heads
  lengths_eq : st.regs 4 = marks.lengths
  links_eq : st.regs 5 = marks.links
  order_eq : st.regs 6 = tape.order
  labels_eq : st.regs 7 = tape.labels

private theorem CoverMarkTapes.Holds.frame {n k limit : ℕ} {marks : CoverMarkTapes}
    {mem mem' : ℕ → ℕ} {nodes : Fin k → List (Fin n)}
    (h : marks.Holds mem nodes) (hh : marks.heads+k ≤ limit) (hl : marks.lengths+k ≤ limit)
    (hLinks : marks.links+n ≤ limit) (hKeep : ∀ a, a < limit → mem' a = mem a) :
    marks.Holds mem' nodes := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact (hKeep _ (by have := i.isLt; omega)).trans (h.heads i)
  · intro i
    exact (hKeep _ (by have := i.isLt; omega)).trans (h.lengths i)
  · intro i
    exact (h.links i).frame (fun v _ => hKeep _ (by have := v.isLt; omega))

set_option maxHeartbeats 1400000 in
private theorem emitChainSlots_runs {n k w limit chainProc : ℕ} {marks : CoverMarkTapes} {tape : CoverLabelTape}
    {host : Program} {bits : ℕ → Bool} (nodes : Fin k → List (Fin n)) (label : Fin n → ℕ)
    (hProc : host.procs[chainProc]? = some emitCoverChain)
    (hHeads : marks.heads+k ≤ limit) (hLengths : marks.lengths+k ≤ limit) (hLinks : marks.links+n ≤ limit)
    (hOne : 1<2^w) (hK : k<2^w) (todo done : List (Fin k)) {dest : ℕ} {st : State}
    (hTotal : List.finRange k = done++todo)
    (hRegs : EmitSlotsRegisters marks tape dest done.length todo.length st)
    (hLists : marks.Holds st.mem nodes) (hLabel : tape.Holds st.mem limit label)
    (hOut : limit ≤ dest) (hFit : dest+(coverPayload nodes label todo).length < 2^w) :
    ∃ after work, Runs w host bits (emitChainSlots chainProc) st .normal after work ∧
      after.regs 0 = dest+(coverPayload nodes label todo).length ∧
      ListAt after.mem dest (coverPayload nodes label todo) ∧
      (∀ a, a < dest ∨ dest+(coverPayload nodes label todo).length ≤ a → after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ 27*(coverPayload nodes label todo).length+15*todo.length+2 := by
  induction todo generalizing done dest st with
  | nil =>
    exact ⟨st,2,runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hRegs.count_eq],rfl,rfl,rfl⟩),
      by simpa [coverPayload] using hRegs.dest_eq,by simp [ListAt,coverPayload],fun _ _ => rfl,rfl,by simp [coverPayload]⟩
  | cons i todo ih =>
    have hIndex : i.val = done.length := by
      have hi : done.length < (List.finRange k).length := by simp [hTotal]
      have he := congrArg Fin.val (List.getElem_of_eq hTotal hi)
      simpa [List.getElem_append_right] using he.symm
    have hs := i.isLt
    have hSize := congrArg List.length hTotal
    simp only [List.length_finRange,List.length_append,List.length_cons] at hSize
    have hHead : marks.heads+i.val < 2^w := by omega
    have hLen : marks.lengths+i.val < 2^w := by omega
    let words := coverPayload nodes label todo
    let first := (nodes i).length::(nodes i).map label
    let next := dest+1+(nodes i).length
    have hFirst : first.length = 1+(nodes i).length := by simp [first,Nat.add_comm]
    have hSplit : coverPayload nodes label (i::todo) = first++words := rfl
    have hRestFit : next+words.length < 2^w := by rw [hSplit,List.length_append,hFirst] at hFit; omega
    obtain ⟨wrote,c,hEmit,hWrote,hWroteFrame,hWrotePos,hCost⟩ :=
      emitCoverChain_runs (bits := bits) (pos := st.pos) label (nodes i) (hLists.links i) hLabel hLinks hOut
        (by omega) hOne
    let called := {wrote with regs := Function.update st.regs 0 next}
    have hEmitArgs : evalArgs w st emitChainCallArgs =
        some (emitCoverChainArgs tape marks.links dest (coverMarkPointer (nodes i)) (nodes i).length) := by
      have hAt : st.regs 1 = i.val := hRegs.current_eq.trans hIndex.symm
      simp [emitChainCallArgs,emitCoverChainArgs,evalArgs,Expr.eval,BinOp.eval,hAt,hHead,hLen,
        hRegs.dest_eq,hRegs.heads_eq,hRegs.lengths_eq,hRegs.links_eq,hRegs.order_eq,hRegs.labels_eq,
        hLists.heads i,hLists.lengths i]
    have hCall : Runs w host bits (.call 0 chainProc emitChainCallArgs) st .normal called (c+13) := by
      refine runs_call_iff.mpr ⟨_,_,.returned next,wrote,c,hEmitArgs,hProc,hEmit,rfl,rfl,?_⟩
      simp [emitChainCallArgs,argsSize,Expr.size]
      omega
    let mid := {called with regs := Function.update (Function.update called.regs 1 (i.val+1)) 2 todo.length}
    have hNextId : i.val+1 < 2^w := by omega
    have hCount : todo.length < 2^w := by omega
    have hBump : Runs w host bits (.assign 1 (.bin .add (.reg 1) (.const 1)) ;;
        .assign 2 (.bin .sub (.reg 2) (.const 1))) called .normal mid 9 :=
      ⟨2,by simp [exec,Expr.eval,Expr.size,BinOp.eval,called,mid,hRegs.current_eq,←hIndex,hRegs.count_eq,
        hOne,hNextId,hCount]⟩
    have hStep : Runs w host bits (emitChainSlot chainProc) st .normal mid (c+23) :=
      runs_seq_iff.mpr (Or.inr ⟨called,c+13,9,hCall,hBump,by omega⟩)
    let used := done++[i]
    have hNext : List.finRange k = used++todo := by simp [used,List.append_assoc,hTotal]
    have hReg : EmitSlotsRegisters marks tape next used.length todo.length mid := by
      refine ⟨rfl,?_,rfl,?_,?_,?_,?_,?_⟩
      · simp [mid,called,used,hIndex]
      all_goals simp [mid,called,hRegs.heads_eq,hRegs.lengths_eq,hRegs.links_eq,hRegs.order_eq,hRegs.labels_eq]
    have hKeep (a : ℕ) (ha : a < limit) : mid.mem a = st.mem a := hWroteFrame a (Or.inl (by omega))
    obtain ⟨after,work,hRun,hEnd,hWords,hFrame,hPos,hWork⟩ :=
      ih used hNext hReg (hLists.frame hHeads hLengths hLinks hKeep) (hLabel.frame hKeep) (by omega) hRestFit
    refine ⟨after,c+work+25,?_,?_,?_,?_,hPos.trans hWrotePos,?_⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨todo.length+1,mid,c+23,work,
        by simp [Expr.eval,hRegs.count_eq],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
    · rw [hSplit,List.length_append,hFirst]
      simpa only [next,words,Nat.add_assoc] using hEnd
    · rw [hSplit]
      refine listAt_append.mpr ⟨?_,?_⟩
      · intro j hj
        rw [hFrame _ (Or.inl (by omega))]
        exact hWrote j hj
      · rw [hFirst]
        simpa only [next,words,Nat.add_assoc] using hWords
    · intro a ha
      rw [hSplit,List.length_append,hFirst] at ha
      exact (hFrame a (by change a<next ∨ next+words.length≤a; omega)).trans
        (hWroteFrame a (by change a<dest ∨ next≤a; omega))
    · rw [hSplit,List.length_append,hFirst,List.length_cons]
      change work ≤ 27*words.length+15*todo.length+2 at hWork
      omega

theorem emitCoverOutput_runs {n k w limit dest pos chainProc : ℕ}
    {marks : CoverMarkTapes} {tape : CoverLabelTape} {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (nodes : Fin k → List (Fin n)) (label : Fin n → ℕ)
    (hProc : host.procs[chainProc]? = some emitCoverChain)
    (hLists : marks.Holds mem nodes) (hLabel : tape.Holds mem limit label)
    (hHeads : marks.heads+k ≤ limit) (hLengths : marks.lengths+k ≤ limit) (hLinks : marks.links+n ≤ limit)
    (hSep : limit ≤ dest) (hOne : 1<2^w) (hK : k<2^w) :
    let out : DecodedCover := ⟨k,Vector.ofFn (fun i => (nodes i).map label)⟩
    let words := decodedCoverWords out
    dest+words.length < 2^w →
    ∃ after work, Runs w host bits (emitCoverOutput chainProc)
      (startState (emitCoverOutputArgs marks tape dest k) mem pos) (.returned (dest+words.length)) after work ∧
      ListAt after.mem dest words ∧
      (∀ a, a < dest ∨ dest+words.length ≤ a → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 27*words.length+15*k+14 := by
  dsimp only
  let st := startState (emitCoverOutputArgs marks tape dest k) mem pos
  let mid := {st with mem := Function.update mem dest k,regs := Function.update st.regs 0 (dest+1)}
  let rest := coverPayload nodes label (List.finRange k)
  have hWords : decodedCoverWords ⟨k,Vector.ofFn (fun i => (nodes i).map label)⟩ = k::rest := by
    simp only [decodedCoverWords,Vector.getElem_ofFn,List.length_map,rest,coverPayload]
  intro hFit
  change dest+(decodedCoverWords ⟨k,Vector.ofFn (fun i => (nodes i).map label)⟩).length < 2^w at hFit
  rw [hWords,List.length_cons] at hFit
  have hNext : dest+1 < 2^w := by omega
  have hStore : Runs w host bits emitCoverHeader st .normal mid 8 :=
    ⟨2,by simp [emitCoverHeader,exec,Expr.eval,BinOp.eval,Expr.size,st,mid,emitCoverOutputArgs,startState,hOne,hNext]⟩
  have hKeep (a : ℕ) (ha : a<limit) : mid.mem a = mem a := by
    have hNe : a≠dest := by omega
    simp [mid,Function.update_of_ne hNe]
  obtain ⟨after,work,hRun,hEnd,hPayload,hFrame,hPos,hWork⟩ :=
    emitChainSlots_runs (bits := bits) nodes label hProc hHeads hLengths hLinks hOne hK
      (List.finRange k) [] (dest := dest+1) (st := mid) rfl
      ⟨by simp [mid],rfl,by simp [mid,st,emitCoverOutputArgs,startState],rfl,rfl,rfl,rfl,rfl⟩
      (hLists.frame hHeads hLengths hLinks hKeep) (hLabel.frame hKeep) (by omega)
      (by change dest+1+rest.length < 2^w; omega)
  change after.regs 0 = dest+1+rest.length at hEnd
  have hRet : Runs w host bits (.ret (.reg 0)) after (.returned (dest+1+rest.length)) after 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hEnd],rfl,rfl,rfl⟩
  have hLoop : Runs w host bits (emitChainSlots chainProc ;; .ret (.reg 0)) mid
      (.returned (dest+1+rest.length)) after (work+3) :=
    runs_seq_iff.mpr (Or.inr ⟨after,work,2,hRun,hRet,by omega⟩)
  change ∃ after work, Runs w host bits _ st (.returned (dest+
      (decodedCoverWords ⟨k,Vector.ofFn (fun i => (nodes i).map label)⟩).length)) after work ∧ _
  simp only [hWords,List.length_cons]
  have hd : dest+rest.length+1 = dest+1+rest.length := by omega
  rw [← Nat.add_assoc dest rest.length 1,hd]
  refine ⟨after,work+12,runs_seq_iff.mpr (Or.inr ⟨mid,8,work+3,hStore,hLoop,by omega⟩),?_,?_,hPos,?_⟩
  · exact listAt_cons.mpr ⟨(hFrame dest (Or.inl (by omega))).trans (by simp [mid]),hPayload⟩
  · intro a ha
    have hNe : a≠dest := by omega
    exact (hFrame a (by change a<dest+1 ∨ dest+1+rest.length≤a; omega)).trans
      (by simp [mid,Function.update_of_ne hNe])
  · rw [List.length_finRange] at hWork
    change work ≤ 27*rest.length+15*k+2 at hWork
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
