import CollectCoverMarks

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec

structure CoverLabelTape where
  order : ℕ
  labels : ℕ

structure CoverLabelTape.Holds {n : ℕ} (tape : CoverLabelTape) (mem : ℕ → ℕ)
    (limit : ℕ) (label : Fin n → ℕ) : Prop where
  order_fit : ∀ v : Fin n, tape.order+v.val < limit
  label_fit : ∀ v : Fin n, tape.labels+mem (tape.order+v.val) < limit
  read : ∀ v : Fin n, mem (tape.labels+mem (tape.order+v.val)) = label v

theorem CoverLabelTape.Holds.frame {n limit : ℕ} {tape : CoverLabelTape}
    {label : Fin n → ℕ} {mem after : ℕ → ℕ} (h : tape.Holds mem limit label)
    (hKeep : ∀ a, a < limit → after a = mem a) : tape.Holds after limit label := by
  refine ⟨h.order_fit,?_,?_⟩
  · intro v
    rw [hKeep _ (h.order_fit v)]
    exact h.label_fit v
  · intro v
    rw [hKeep _ (h.order_fit v),hKeep _ (h.label_fit v)]
    exact h.read v

private def labelAtMark : Expr :=
  .load (.bin .add (.reg 5) (.load (.bin .add (.reg 4) (.reg 6))))

private def emitCoverLabel : Stmt :=
  .assign 6 (.bin .sub (.reg 1) (.const 1)) ;;
  .store (.reg 0) labelAtMark ;;
  .assign 1 (.load (.bin .add (.reg 3) (.reg 6))) ;;
  .assign 0 (.bin .add (.reg 0) (.const 1))

private def emitCoverLabels : Stmt := .loop (.reg 1) emitCoverLabel

private def emitCoverLength : Stmt :=
  .store (.reg 0) (.reg 2) ;; .assign 0 (.bin .add (.reg 0) (.const 1))

/-- Emit the length followed by the original labels in one linked mark
list. It returns the address just after the emitted words. -/
def emitCoverChain : Stmt := emitCoverLength ;; emitCoverLabels ;; .ret (.reg 0)

def emitCoverChainArgs (tape : CoverLabelTape) (links dest pointer count : ℕ) : List ℕ :=
  [dest,pointer,count,links,tape.order,tape.labels]

private structure EmitCoverRegisters (tape : CoverLabelTape) (links dest pointer : ℕ) (st : State) : Prop where
  output : st.regs 0 = dest
  cursor : st.regs 1 = pointer
  links_eq : st.regs 3 = links
  order : st.regs 4 = tape.order
  labels : st.regs 5 = tape.labels

set_option maxHeartbeats 850000 in
private theorem emitCoverLabels_runs {n w links limit dest : ℕ} {tape : CoverLabelTape}
    {host : Program} {bits : ℕ → Bool} {st : State} (label : Fin n → ℕ) (nodes : List (Fin n))
    (hLink : CoverMarkLinksAt st.mem links nodes) (hLabels : tape.Holds st.mem limit label)
    (hLinkFit : links+n ≤ limit) (hSeparate : limit ≤ dest) (hFit : dest+nodes.length < 2^w)
    (hOne : 1<2^w) (hRegs : EmitCoverRegisters tape links dest (coverMarkPointer nodes) st) :
    ∃ (after : State) (work : ℕ),
      Runs w host bits emitCoverLabels st .normal after work ∧
      after.regs 0 = dest+nodes.length ∧ ListAt after.mem dest (nodes.map label) ∧
      (∀ a, a < dest ∨ dest+nodes.length ≤ a → after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ 27*nodes.length+2 := by
  induction nodes generalizing dest st with
  | nil =>
    refine ⟨st,2,?_,by simpa using hRegs.output,by simp [ListAt],fun _ _ => rfl,rfl,by simp⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval,hRegs.cursor,coverMarkPointer],rfl,rfl,rfl⟩)
  | cons v rest ih =>
    obtain ⟨hNext,hRest⟩ := hLink
    have hv := v.isLt
    have hLen : (v::rest).length = rest.length+1 := rfl
    have hV : v.val < 2^w := by omega
    have hDest : dest+1 < 2^w := by omega
    have hOrder : tape.order+v.val < 2^w := by have := hLabels.order_fit v; omega
    have hAddr : tape.labels+st.mem (tape.order+v.val) < 2^w := by have := hLabels.label_fit v; omega
    have hLinkAddr : links+v.val < 2^w := by omega
    have hn : links+v.val ≠ dest := by omega
    let regs := Function.update (Function.update st.regs 6 v.val) 1 (coverMarkPointer rest)
    let mid := {st with mem := Function.update st.mem dest (label v),regs := Function.update regs 0 (dest+1)}
    have hStep : Runs w host bits emitCoverLabel st .normal mid 25 := by
      exact ⟨5,by simp [emitCoverLabel,labelAtMark,exec,Expr.eval,BinOp.eval,Expr.size,
        hRegs.output,hRegs.cursor,hRegs.links_eq,hRegs.order,hRegs.labels,coverMarkPointer,hOne,hDest,
        hV,hOrder,hAddr,hLinkAddr,hn,hNext,hLabels.read,regs,mid]⟩
    have hKeep (a : ℕ) (ha : a≠dest) : mid.mem a = st.mem a := by simp [mid,Function.update_of_ne ha]
    have nextRegs : EmitCoverRegisters tape links (dest+1) (coverMarkPointer rest) mid :=
      ⟨by simp [mid],by simp [mid,regs],by simp [mid,regs,hRegs.links_eq],
        by simp [mid,regs,hRegs.order],by simp [mid,regs,hRegs.labels]⟩
    obtain ⟨after,work,hRun,hEnd,hWords,hFrame,hPos,hCost⟩ :=
      ih (hRest.frame (fun u _ => hKeep _ (by have := u.isLt; omega)))
        (hLabels.frame (fun a ha => hKeep a (by omega))) (by omega) (by omega) nextRegs
    refine ⟨after,work+27,?_,by omega,?_,?_,hPos,by omega⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨v.val+1,mid,25,work,
        by simp [Expr.eval,hRegs.cursor,coverMarkPointer],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
    · apply listAt_cons.mpr
      exact ⟨(hFrame dest (Or.inl (by omega))).trans (by simp [mid]),hWords⟩
    · intro a ha
      exact (hFrame a (by omega)).trans (hKeep a (by omega))

theorem emitCoverChain_runs {n w links limit dest pos : ℕ} {tape : CoverLabelTape}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (label : Fin n → ℕ) (nodes : List (Fin n))
    (hLink : CoverMarkLinksAt mem links nodes) (hLabels : tape.Holds mem limit label)
    (hLinkFit : links+n ≤ limit) (hSeparate : limit ≤ dest) (hFit : dest+1+nodes.length < 2^w)
    (hOne : 1<2^w) :
    ∃ (after : State) (work : ℕ),
      Runs w host bits emitCoverChain
        (startState (emitCoverChainArgs tape links dest (coverMarkPointer nodes) nodes.length) mem pos)
        (.returned (dest+1+nodes.length)) after work ∧
      ListAt after.mem dest (nodes.length::nodes.map label) ∧
      (∀ a, a < dest ∨ dest+1+nodes.length ≤ a → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 27*nodes.length+14 := by
  let st := startState (emitCoverChainArgs tape links dest (coverMarkPointer nodes) nodes.length) mem pos
  let mid := {st with mem := Function.update mem dest nodes.length,regs := Function.update st.regs 0 (dest+1)}
  have hWord : dest+1 < 2^w := by omega
  have hWrite : Runs w host bits emitCoverLength st .normal mid 8 :=
    ⟨2,by simp [emitCoverLength,emitCoverChainArgs,exec,Expr.eval,BinOp.eval,Expr.size,st,startState,mid,hOne,hWord]⟩
  have hKeep (a : ℕ) (ha : a≠dest) : mid.mem a = mem a := by simp [mid,Function.update_of_ne ha]
  have hMidRegs : EmitCoverRegisters tape links (dest+1) (coverMarkPointer nodes) mid :=
    ⟨by simp [mid],rfl,rfl,rfl,rfl⟩
  obtain ⟨after,work,hRun,hEnd,hWords,hFrame,hPos,hCost⟩ :=
    emitCoverLabels_runs (dest := dest+1) label nodes
      (hLink.frame (fun v _ => hKeep _ (by have := v.isLt; omega)))
      (hLabels.frame (fun _ ha => hKeep _ (by omega))) hLinkFit (by omega) hFit hOne hMidRegs
  have hRet : Runs w host bits (.ret (.reg 0)) after (.returned (dest+1+nodes.length)) after 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hEnd],rfl,rfl,rfl⟩
  have hContinue : Runs w host bits (emitCoverLabels ;; .ret (.reg 0)) mid
      (.returned (dest+1+nodes.length)) after (work+3) :=
    runs_seq_iff.mpr (Or.inr ⟨after,work,2,hRun,hRet,by omega⟩)
  refine ⟨after,work+12,runs_seq_iff.mpr (Or.inr ⟨mid,8,work+3,hWrite,hContinue,by omega⟩),?_,?_,hPos,by omega⟩
  · exact listAt_cons.mpr ⟨(hFrame dest (Or.inl (by omega))).trans (by simp [mid]),hWords⟩
  · intro a ha
    exact (hFrame a (by omega)).trans (hKeep a (by omega))

end GreedyShortcuts.ChainCoverFlow.SparseInput
