import CopyCoverWords

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec
open scoped BigOperators

structure CoverOutputProcedures where
  collect : ℕ
  emit : ℕ
  chain : ℕ
  copy : ℕ

structure CoverOutputProcedures.Provided (p : CoverOutputProcedures) (host : Program) : Prop where
  collect : host.procs[p.collect]? = some collectCoverMarks
  emit : host.procs[p.emit]? = some (emitCoverOutput p.chain)
  chain : host.procs[p.chain]? = some emitCoverChain
  copy : host.procs[p.copy]? = some copyCoverWords

def nativeMarkTapes (heap k : ℕ) : CoverMarkTapes := ⟨heap,heap+k,heap+k+k⟩

def nativeOutputTemp (heap k n : ℕ) : ℕ := (nativeMarkTapes heap k).links+n

def finishOwnerArgs (n k owners heap order labels : ℕ) : List ℕ := [n,k,owners,heap,order,labels]

private def outputArrays : Stmt :=
  .assign 6 (.bin .add (.reg 3) (.reg 1)) ;;
  .assign 7 (.bin .add (.reg 6) (.reg 1)) ;;
  .assign 8 (.bin .add (.reg 7) (.reg 0))

private def collectOwnerArgs : List Expr := [.reg 0,.reg 2,.reg 3,.reg 6,.reg 7]

private def emitOwnerArgs : List Expr := [.reg 8,.const 0,.reg 1,.reg 3,.reg 6,.reg 7,.reg 4,.reg 5]

private def outputSpan : Expr := .bin .sub (.reg 9) (.reg 8)

private def copyOwnerArgs : List Expr := [outputSpan,.reg 8,outputSpan]

def finishOwnerOutput (p : CoverOutputProcedures) : Stmt :=
  outputArrays ;;
  .call 9 p.collect collectOwnerArgs ;;
  .call 9 p.emit emitOwnerArgs ;;
  .call 9 p.copy copyOwnerArgs ;;
  .ret (.reg 9)

def decodedOwnerCover {n k : ℕ} (owners : ℕ) (mem : ℕ → ℕ) (label : Fin n → ℕ) : DecodedCover :=
  ⟨k,Vector.ofFn (fun i : Fin k => (ownerMarks owners mem i (List.finRange n)).map label)⟩

private theorem ownerMarks_count_le {n k owners : ℕ} {mem : ℕ → ℕ} (vertices : List (Fin n))
    (hOwner : ∀ v : Fin n, mem (markedOwnerAddress owners v.val) ≤ k) :
    (∑ i : Fin k, (ownerMarks owners mem i vertices).length) ≤ vertices.length := by
  classical
  induction vertices with
  | nil => simp [ownerMarks]
  | cons v vertices ih =>
    let word := mem (markedOwnerAddress owners v.val)
    have hCount (i : Fin k) : (ownerMarks owners mem i (v::vertices)).length =
        (ownerMarks owners mem i vertices).length+(if word=i.val+1 then 1 else 0) := by
      by_cases h : mem (markedOwnerAddress owners v.val)=i.val+1 <;> simp [ownerMarks,word,h]
    simp only [hCount,Finset.sum_add_distrib,List.length_cons]
    by_cases hZero : word=0
    · have hz : (∑ i : Fin k, if word=i.val+1 then 1 else 0) = 0 := by simp [hZero]
      rw [hz,add_zero]
      exact ih.trans (Nat.le_succ _)
    · let token : Fin k := ⟨word-1,by have h : word ≤ k := hOwner v; omega⟩
      have hValue : word = token.val+1 := by dsimp only [token]; omega
      have hChar (i : Fin k) : word=i.val+1 ↔ i=token := by
        rw [hValue]
        exact ⟨fun e => Fin.ext (by omega),fun e => by simp [e]⟩
      simpa only [hChar,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using Nat.add_le_add_right ih 1

theorem decodedOwnerCover_words_le {n k owners : ℕ} {mem : ℕ → ℕ} (label : Fin n → ℕ)
    (hOwner : ∀ v : Fin n, mem (markedOwnerAddress owners v.val) ≤ k) :
    (decodedCoverWords (decodedOwnerCover (k := k) owners mem label)).length ≤ 1+k+n := by
  let amount (i : Fin k) := (ownerMarks owners mem i (List.finRange n)).length
  have hPayload (ids : List (Fin k)) :
      (ids.flatMap (fun i => amount i::(ownerMarks owners mem i (List.finRange n)).map label)).length =
        (ids.map amount).sum+ids.length := by
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_map,List.map_cons,List.sum_cons,ih]
      dsimp only [amount]
      omega
  have hAmount : ((List.finRange k).map amount).sum ≤ n := by
    rw [← List.sum_toFinset amount (List.nodup_finRange k),List.toFinset_finRange]
    simpa only [List.length_finRange] using ownerMarks_count_le (List.finRange n) hOwner
  unfold decodedCoverWords decodedOwnerCover
  simp only [List.length_cons,Vector.getElem_ofFn,List.length_map]
  change (List.flatMap (fun i => amount i::(ownerMarks owners mem i (List.finRange n)).map label)
    (List.finRange k)).length+1 ≤ 1+k+n
  rw [hPayload,List.length_finRange]
  omega

set_option maxHeartbeats 1550000 in
theorem finishOwnerOutput_runs {n k h w heap pos : ℕ} {tape : CoverLabelTape} {layout : CoverTransportLayout}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} {procs : CoverOutputProcedures}
    {s : Transport.State (4*n+2) k h} (label : Fin n → ℕ)
    (hProcs : procs.Provided host) (hOwners : FlowOwnersAt layout mem s)
    (hBelow : layout.owners+(4*n+2) ≤ heap) (hEmpty : ∀ a, heap ≤ a → mem a=0)
    (hLabels : tape.Holds mem heap label)
    (hHeap : 0<heap) (hWord : 16 ≤ 2^w) (hReserve : nativeOutputTemp heap k n+1+k+n < 2^w) :
    let out := decodedOwnerCover (k := k) layout.owners mem label
    let words := decodedCoverWords out
    ∃ after work, Runs w host bits (finishOwnerOutput procs)
      (startState (finishOwnerArgs n k layout.owners heap tape.order tape.labels) mem pos)
      (.returned words.length) after work ∧ ListAt after.mem 0 words ∧
      work ≤ 53*n+40*words.length+15*k+65 := by
  let marks := nativeMarkTapes heap k
  let temp := nativeOutputTemp heap k n
  let nodes (i : Fin k) := ownerMarks layout.owners mem i (List.finRange n)
  let out := decodedOwnerCover (k := k) layout.owners mem label
  let words := decodedCoverWords out
  let st := startState (finishOwnerArgs n k layout.owners heap tape.order tape.labels) mem pos
  let regs := Function.update (Function.update st.regs 6 marks.lengths) 7 marks.links
  let prepared := {st with regs := Function.update regs 8 temp}
  have hTemp : temp < 2^w := by omega
  have hTempEq : temp = heap+k+k+n := rfl
  have hLength : heap+k < 2^w := by omega
  have hLinks : heap+k+k < 2^w := by omega
  have hk : k<2^w := by omega
  have hOne : 1<2^w := by omega
  have hZero : 0<2^w := by omega
  have hLF : marks.links+n ≤ temp := le_rfl
  have hHH : marks.heads+k ≤ temp := by change heap+k ≤ temp; omega
  have hLL : marks.lengths+k ≤ temp := by change heap+k+k ≤ temp; omega
  have hArrange : Runs w host bits outputArrays st .normal prepared 14 :=
    ⟨3,by simp [outputArrays,exec,Expr.eval,BinOp.eval,Expr.size,st,prepared,regs,
      finishOwnerArgs,startState,marks,nativeMarkTapes,hLength,hLinks,temp,nativeOutputTemp,
      show heap+k+k+n<2^w from hTemp]⟩
  have hMarkOwner (v : Fin n) : mem (markedOwnerAddress layout.owners v.val) ≤ k := by
    let i : Fin (4*n+2) := ⟨4*v.val+3,by have := v.isLt; omega⟩
    simpa only [markedOwnerAddress,Nat.add_assoc] using hOwners.range i
  have hSize : words.length ≤ 1+k+n := decodedOwnerCover_words_le label hMarkOwner
  have hFits : marks.Fits layout.owners n k w := ⟨hBelow,le_rfl,le_rfl,hTemp⟩
  obtain ⟨collected,c,hCollect,hTable,hCollectFrame,hCollectPos,hCollectWork⟩ :=
    collectCoverMarks_runs (bits := bits) (pos := pos) hFits hMarkOwner
      (fun _ => hEmpty _ (by change heap ≤ heap+_; omega))
      (fun _ => hEmpty _ (by change heap ≤ heap+k+_; omega))
  let marked := {collected with regs := Function.update prepared.regs 9 0}
  have hCollectCall : Runs w host bits (.call 9 procs.collect collectOwnerArgs) prepared .normal marked (c+6) := by
    refine runs_call_iff.mpr ⟨_,_,.normal,collected,c,?_,hProcs.collect,hCollect,rfl,rfl,?_⟩
    · simp [collectOwnerArgs,collectCoverMarkArgs,evalArgs,Expr.eval,prepared,regs,st,
        finishOwnerArgs,startState,marks,nativeMarkTapes]
    · simp [collectOwnerArgs,argsSize,Expr.size]
      omega
  have hStill : tape.Holds collected.mem heap label :=
    hLabels.frame (fun a ha => hCollectFrame a (Or.inl ha))
  have hView : tape.Holds collected.mem temp label := by
    refine ⟨fun v => (hStill.order_fit v).trans_le (by omega),
      fun v => (hStill.label_fit v).trans_le (by omega),hStill.read⟩
  have hFit : temp+words.length < 2^w := by omega
  obtain ⟨emitted,e,hEmit,hTape,_,hEmitPos,hEmitWork⟩ :=
    emitCoverOutput_runs (bits := bits) (pos := collected.pos) (dest := temp) nodes label hProcs.chain
      hTable hView hHH hLL hLF le_rfl hOne hk hFit
  let buffered := {emitted with regs := Function.update marked.regs 9 (temp+words.length)}
  have hEmitCall : Runs w host bits (.call 9 procs.emit emitOwnerArgs) marked .normal buffered (e+9) := by
    refine runs_call_iff.mpr ⟨_,_,.returned (temp+words.length),emitted,e,?_,hProcs.emit,hEmit,rfl,rfl,?_⟩
    · simp [emitOwnerArgs,emitCoverOutputArgs,evalArgs,Expr.eval,marked,prepared,regs,st,
        finishOwnerArgs,startState,marks,nativeMarkTapes,hZero]
    · simp [emitOwnerArgs,argsSize,Expr.size]
      omega
  have hLengthFit : words.length < 2^w := by omega
  obtain ⟨copied,d,hCopy,hOut,hCopyWork⟩ :=
    copyCoverWords_runs (bits := bits) (pos := emitted.pos) words hTape (by omega) hFit hOne
  let after := {copied with regs := Function.update buffered.regs 9 words.length}
  have hCopyCall : Runs w host bits (.call 9 procs.copy copyOwnerArgs) buffered .normal after (d+8) := by
    refine runs_call_iff.mpr ⟨_,_,.returned words.length,copied,d,?_,hProcs.copy,hCopy,rfl,rfl,?_⟩
    · simp [copyOwnerArgs,outputSpan,evalArgs,Expr.eval,BinOp.eval,buffered,marked,prepared,hLengthFit]
    · simp [copyOwnerArgs,outputSpan,argsSize,Expr.size]
      omega
  have hRet : Runs w host bits (.ret (.reg 9)) after (.returned words.length) after 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,after],rfl,rfl,rfl⟩
  have hLast : Runs w host bits (.call 9 procs.copy copyOwnerArgs ;; .ret (.reg 9)) buffered
      (.returned words.length) after (d+11) :=
    runs_seq_iff.mpr (Or.inr ⟨after,d+8,2,hCopyCall,hRet,by omega⟩)
  have hFinish : Runs w host bits (.call 9 procs.emit emitOwnerArgs ;;
      .call 9 procs.copy copyOwnerArgs ;; .ret (.reg 9)) marked
      (.returned words.length) after (e+d+21) :=
    runs_seq_iff.mpr (Or.inr ⟨buffered,e+9,d+11,hEmitCall,hLast,by omega⟩)
  have hCollectThen : Runs w host bits (.call 9 procs.collect collectOwnerArgs ;;
      .call 9 procs.emit emitOwnerArgs ;; .call 9 procs.copy copyOwnerArgs ;; .ret (.reg 9)) prepared
      (.returned words.length) after (c+e+d+28) :=
    runs_seq_iff.mpr (Or.inr ⟨marked,c+6,e+d+21,hCollectCall,hFinish,by omega⟩)
  refine ⟨after,c+e+d+43,runs_seq_iff.mpr (Or.inr ⟨prepared,14,c+e+d+28,hArrange,hCollectThen,by omega⟩),hOut,?_⟩
  change e ≤ 27*words.length+15*k+14 at hEmitWork
  change c+e+d+43 ≤ 53*n+40*words.length+15*k+65
  omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
