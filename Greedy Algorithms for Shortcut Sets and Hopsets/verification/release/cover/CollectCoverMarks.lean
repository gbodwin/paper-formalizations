import FlowOwnerCover

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

structure CoverMarkTapes where
  heads : ℕ
  lengths : ℕ
  links : ℕ

structure CoverMarkTapes.Fits (tapes : CoverMarkTapes) (owners n k w : ℕ) : Prop where
  owners : owners+(4*n+2) ≤ tapes.heads
  heads : tapes.heads+k ≤ tapes.lengths
  lengths : tapes.lengths+k ≤ tapes.links
  links : tapes.links+n < 2^w

def coverMarkPointer {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | v::_ => v.val+1

def CoverMarkLinksAt {n : ℕ} (mem : ℕ → ℕ) (links : ℕ) : List (Fin n) → Prop
  | [] => True
  | v::rest => mem (links+v.val) = coverMarkPointer rest ∧ CoverMarkLinksAt mem links rest

theorem CoverMarkLinksAt.frame {n links : ℕ} {mem mem' : ℕ → ℕ} {l : List (Fin n)}
    (h : CoverMarkLinksAt mem links l) (hFrame : ∀ v ∈ l, mem' (links+v.val) = mem (links+v.val)) :
    CoverMarkLinksAt mem' links l := by
  induction l with
  | nil => trivial
  | cons v rest ih =>
    exact ⟨(hFrame v List.mem_cons_self).trans h.1,
      ih h.2 (fun x hx => hFrame x (List.mem_cons_of_mem _ hx))⟩

structure CoverMarkTapes.Holds {n k : ℕ} (tapes : CoverMarkTapes) (mem : ℕ → ℕ)
    (nodes : Fin k → List (Fin n)) : Prop where
  heads : ∀ i, mem (tapes.heads+i.val) = coverMarkPointer (nodes i)
  lengths : ∀ i, mem (tapes.lengths+i.val) = (nodes i).length
  links : ∀ i, CoverMarkLinksAt mem tapes.links (nodes i)

private def pushCoverMark (t : CoverMarkTapes) (mem : ℕ → ℕ) (v i : ℕ) : ℕ → ℕ :=
  let moved := Function.update mem (t.links+v) (mem (t.heads+i))
  let placed := Function.update moved (t.heads+i) (v+1)
  Function.update placed (t.lengths+i) (mem (t.lengths+i)+1)

private theorem pushCoverMark_frame (t : CoverMarkTapes) (mem : ℕ → ℕ) (v i a : ℕ)
    (hHead : a≠t.heads+i) (hLength : a≠t.lengths+i) (hLink : a≠t.links+v) :
    pushCoverMark t mem v i a = mem a := by
  simp only [pushCoverMark,Function.update_of_ne hHead,Function.update_of_ne hLength,
    Function.update_of_ne hLink]

private theorem CoverMarkTapes.Holds.push {n k owners w : ℕ} {t : CoverMarkTapes}
    {mem : ℕ → ℕ} {nodes : Fin k → List (Fin n)} (hOld : t.Holds mem nodes)
    (hFit : t.Fits owners n k w) (v : Fin n) (id : Fin k) (hFresh : ∀ i, v∉nodes i) :
    t.Holds (pushCoverMark t mem v.val id.val) (fun i => if i=id then v::nodes i else nodes i) := by
  have hp := hFit.heads
  have hl := hFit.lengths
  have hId := id.isLt
  have hNot (j : Fin k) (hj : j≠id) : j.val≠id.val := fun e => hj (Fin.ext e)
  have hOldLinks (j : Fin k) : CoverMarkLinksAt (pushCoverMark t mem v.val id.val) t.links (nodes j) :=
    (hOld.links j).frame (fun u hu => pushCoverMark_frame t mem v.val id.val _ (by omega) (by omega)
      (fun he => hFresh j ((Fin.ext (by omega) : u=v) ▸ hu)))
  constructor
  · intro j
    have hJ := j.isLt
    by_cases he : j=id
    · subst j
      have hNe : t.heads+id.val ≠ t.lengths+id.val := by omega
      simp [pushCoverMark,Function.update_of_ne hNe,coverMarkPointer]
    · have hn := hNot j he
      rw [ite_eq_right he,pushCoverMark_frame _ _ _ _ _ (by omega) (by omega) (by omega)]
      exact hOld.heads j
  · intro j
    have hJ := j.isLt
    by_cases he : j=id
    · subst j
      simp [pushCoverMark,hOld.lengths]
    · have hn := hNot j he
      rw [ite_eq_right he,pushCoverMark_frame _ _ _ _ _ (by omega) (by omega) (by omega)]
      exact hOld.lengths j
  · intro j
    by_cases he : j=id
    · subst j
      have hHead : t.links+v.val ≠ t.heads+id.val := by omega
      have hLen : t.links+v.val ≠ t.lengths+id.val := by omega
      simp only [eq_self,ite_true]
      exact ⟨by simp [pushCoverMark,Function.update_of_ne hHead,Function.update_of_ne hLen,hOld.heads],
        hOldLinks id⟩
    · rw [ite_eq_right he]
      exact hOldLinks j

private def readMarkOwner : Expr :=
  .load (.bin .add (.bin .add (.reg 1) (.bin .mul (.const 4) (.reg 0))) (.const 3))

private def markHeadSlot : Expr := .bin .add (.reg 2) (.reg 6)
private def markLengthSlot : Expr := .bin .add (.reg 3) (.reg 6)
private def markLinkSlot : Expr := .bin .add (.reg 4) (.reg 0)

private def saveCoverMark : Stmt :=
  .assign 6 (.bin .sub (.reg 5) (.const 1)) ;;
  .store markLinkSlot (.load markHeadSlot) ;;
  .store markHeadSlot (.bin .add (.reg 0) (.const 1)) ;;
  .store markLengthSlot (.bin .add (.load markLengthSlot) (.const 1))

private def collectCoverMark : Stmt :=
  .assign 0 (.bin .sub (.reg 0) (.const 1)) ;;
  .assign 5 readMarkOwner ;;
  .cond (.reg 5) saveCoverMark .nop

/-- Scan packed mark slots in reverse topological order. Each present
mark is prepended once to the list for its path identifier. -/
def collectCoverMarks : Stmt := .loop (.reg 0) collectCoverMark

def collectCoverMarkArgs (tapes : CoverMarkTapes) (n owners : ℕ) : List ℕ :=
  [n,owners,tapes.heads,tapes.lengths,tapes.links]

private structure CoverMarkRegisters (tapes : CoverMarkTapes) (owners count : ℕ) (st : State) : Prop where
  count_eq : st.regs 0 = count
  owners_eq : st.regs 1 = owners
  heads_eq : st.regs 2 = tapes.heads
  lengths_eq : st.regs 3 = tapes.lengths
  links_eq : st.regs 4 = tapes.links

set_option maxHeartbeats 850000 in
private theorem collectCoverMark_runs {n k owners w : ℕ} {tapes : CoverMarkTapes}
    {host : Program} {bits : ℕ → Bool} {st : State}
    (v : Fin n) (hFit : tapes.Fits owners n k w)
    (hRegs : CoverMarkRegisters tapes owners (v.val+1) st)
    (hOwner : st.mem (markedOwnerAddress owners v.val) ≤ k)
    (hLength : ∀ i : Fin k, st.mem (tapes.lengths+i.val) ≤ n) :
    let word := st.mem (markedOwnerAddress owners v.val)
    ∃ after work, Runs w host bits collectCoverMark st .normal after work ∧
      CoverMarkRegisters tapes owners v.val after ∧
      after.mem = (if word=0 then st.mem else pushCoverMark tapes st.mem v.val (word-1)) ∧
      after.pos = st.pos ∧ work ≤ 51 := by
  let addr := markedOwnerAddress owners v.val
  let word := st.mem addr
  let regs := Function.update (Function.update st.regs 0 v.val) 5 word
  have hBoundA := hFit.owners
  have hBoundH := hFit.heads
  have hBoundL := hFit.lengths
  have hBoundN := hFit.links
  have hV := v.isLt
  have hOne : 1 < 2^w := by omega
  have hThree : 3 < 2^w := by omega
  have hFour : 4 < 2^w := by omega
  have hVal : v.val < 2^w := by omega
  have hV1 : v.val+1 < 2^w := by omega
  have hMul : 4*v.val < 2^w := by omega
  have hOffset : owners+4*v.val < 2^w := by omega
  have hAddr : owners+4*v.val+3 < 2^w := by omega
  by_cases hZero : word=0
  · let after := {st with regs := regs}
    refine ⟨after,18,⟨4,?_⟩,?_,?_,rfl,by decide⟩
    · simp [collectCoverMark,readMarkOwner,exec,Expr.eval,Expr.size,BinOp.eval,after,regs,
        hRegs.count_eq,hRegs.owners_eq,hOne,hThree,hFour,hVal,hMul,hOffset,hAddr,word,addr,
        markedOwnerAddress,show st.mem (owners+4*v.val+3)=0 from hZero]
    · exact ⟨by simp [after,regs],by simp [after,regs,hRegs.owners_eq],by simp [after,regs,hRegs.heads_eq],
        by simp [after,regs,hRegs.lengths_eq],by simp [after,regs,hRegs.links_eq]⟩
    · change after.mem = (if word=0 then st.mem else pushCoverMark tapes st.mem v.val (word-1))
      rw [ite_eq_left hZero]
  · let i : Fin k := ⟨word-1,by change word ≤ k at hOwner; omega⟩
    let placed := {st with
      regs := Function.update regs 6 i.val
      mem := pushCoverMark tapes st.mem v.val i.val}
    have hi := i.isLt
    have hId : i.val < 2^w := by omega
    have hHead : tapes.heads+i.val < 2^w := by omega
    have hLen : tapes.lengths+i.val < 2^w := by omega
    have hLink : tapes.links+v.val < 2^w := by omega
    have hCount : st.mem (tapes.lengths+i.val)+1 < 2^w := by have := hLength i; omega
    have hLh : tapes.lengths+i.val ≠ tapes.heads+i.val := by omega
    have hLl : tapes.lengths+i.val ≠ tapes.links+v.val := by omega
    refine ⟨placed,49,⟨7,?_⟩,?_,?_,rfl,by decide⟩
    · simp [collectCoverMark,readMarkOwner,saveCoverMark,markHeadSlot,markLengthSlot,markLinkSlot,
        exec,Expr.eval,Expr.size,BinOp.eval,placed,regs,hRegs.count_eq,hRegs.owners_eq,
        hRegs.heads_eq,hRegs.lengths_eq,hRegs.links_eq,hOne,hThree,hFour,hVal,hMul,hOffset,hAddr,
        hId,hHead,hLen,hLink,hCount,Function.update_of_ne hLh,Function.update_of_ne hLl,pushCoverMark,hV1,
        show st.mem (owners+4*v.val+3) = word from rfl,hZero,show word-1=i.val from rfl]
    · exact ⟨by simp [placed,regs],by simp [placed,regs,hRegs.owners_eq],by simp [placed,regs,hRegs.heads_eq],
        by simp [placed,regs,hRegs.lengths_eq],by simp [placed,regs,hRegs.links_eq]⟩
    · change placed.mem = (if word=0 then st.mem else pushCoverMark tapes st.mem v.val (word-1))
      rw [ite_eq_right hZero]

private theorem ownerMarks_frame {n k owners : ℕ} {mem after : ℕ → ℕ} (i : Fin k)
    (l : List (Fin n)) (h : ∀ v : Fin n, after (markedOwnerAddress owners v.val) = mem (markedOwnerAddress owners v.val)) :
    ownerMarks owners after i l = ownerMarks owners mem i l := by
  simp [ownerMarks,h]

set_option maxHeartbeats 1400000 in
private theorem collectCoverMarks_loop {n k owners w : ℕ} {tapes : CoverMarkTapes}
    {host : Program} {bits : ℕ → Bool} (todo done : List (Fin n)) {st : State}
    (hAll : List.finRange n = todo++done)
    (hFit : tapes.Fits owners n k w) (hRegs : CoverMarkRegisters tapes owners todo.length st)
    (hWords : ∀ v : Fin n, st.mem (markedOwnerAddress owners v.val) ≤ k)
    (hDone : tapes.Holds st.mem (fun i : Fin k => ownerMarks owners st.mem i done)) :
    ∃ (after : State) (work : ℕ), Runs w host bits collectCoverMarks st .normal after work ∧
      tapes.Holds after.mem (fun i : Fin k => ownerMarks owners st.mem i (List.finRange n)) ∧
      (∀ a, a < tapes.heads ∨ tapes.links+n ≤ a → after.mem a = st.mem a) ∧
      after.pos = st.pos ∧ work ≤ 53*todo.length+2 := by
  induction todo using List.reverseRecOn generalizing st done with
  | nil =>
    refine ⟨st,2,?_,?_,fun _ _ => rfl,rfl,by simp⟩
    · exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hRegs.count_eq,rfl,rfl,rfl⟩)
    · simpa only [hAll,List.nil_append] using hDone
  | append_singleton todo v ih =>
    have hFull : List.finRange n = todo++v::done := by simpa only [List.append_assoc,List.singleton_append] using hAll
    have hLen : (todo++[v]).length = todo.length+1 := by simp
    have hAt : todo.length < (List.finRange n).length := by simp [hFull]
    have hV' := List.getElem_of_eq hFull hAt
    have hV : v.val = todo.length := by
      have hEq := congrArg Fin.val hV'
      simpa [List.getElem_append_right] using hEq.symm
    have hCount : CoverMarkRegisters tapes owners (v.val+1) st := by rwa [hV,← hLen]
    have hDoneLen : done.length ≤ n := by
      have hh := congrArg List.length hFull
      simp only [List.length_finRange,List.length_append,List.length_cons] at hh
      omega
    have hTapeLen (i : Fin k) : st.mem (tapes.lengths+i.val) ≤ n := by
      rw [hDone.lengths i]
      exact (List.length_filter_le _ _).trans hDoneLen
    obtain ⟨mid,c,hStep,hMidReg,hMidMem,hMidPos,hCost⟩ :=
      collectCoverMark_runs (host := host) (bits := bits) v hFit hCount (hWords v) hTapeLen
    have hKeep (a : ℕ) (ha : a < tapes.heads ∨ tapes.links+n ≤ a) : mid.mem a = st.mem a := by
      let word := st.mem (markedOwnerAddress owners v.val)
      change mid.mem = (if word=0 then st.mem else pushCoverMark tapes st.mem v.val (word-1)) at hMidMem
      by_cases hz : word=0
      · rw [hMidMem,ite_eq_left hz]
      · have hv := v.isLt
        have hI : word-1<k := by have hh : word ≤ k := hWords v; omega
        have hh := hFit.heads
        have hl := hFit.lengths
        rw [hMidMem,ite_eq_right hz,pushCoverMark_frame _ _ _ _ _ (by omega) (by omega) (by omega)]
    have hKeepOwners (u : Fin n) : mid.mem (markedOwnerAddress owners u.val) =
        st.mem (markedOwnerAddress owners u.val) := by
      apply hKeep _ ∘ Or.inl
      have hu := u.isLt
      have hf := hFit.owners
      unfold markedOwnerAddress
      omega
    have hFresh (i : Fin k) : v∉ownerMarks owners st.mem i done := by
      have hn := (hFull ▸ List.nodup_finRange n).of_append_right
      exact fun hv => (List.nodup_cons.mp hn).1 (List.mem_of_mem_filter hv)
    have hDoneNext : tapes.Holds mid.mem (fun i : Fin k => ownerMarks owners mid.mem i (v::done)) := by
      let word := st.mem (markedOwnerAddress owners v.val)
      change mid.mem = (if word=0 then st.mem else pushCoverMark tapes st.mem v.val (word-1)) at hMidMem
      have hm (i : Fin k) : ownerMarks owners mid.mem i (v::done) = ownerMarks owners st.mem i (v::done) :=
        ownerMarks_frame i _ hKeepOwners
      by_cases hz : word=0
      · have he (i : Fin k) : ownerMarks owners mid.mem i (v::done) = ownerMarks owners st.mem i done := by
          rw [hm i]
          simp [ownerMarks,show st.mem (markedOwnerAddress owners v.val)=0 from hz]
        rw [funext he,hMidMem,ite_eq_left hz]
        exact hDone
      · let id : Fin k := ⟨word-1,by have hh : word ≤ k := hWords v; omega⟩
        have hWord : word = id.val+1 := by dsimp only [id]; omega
        have he (i : Fin k) : ownerMarks owners mid.mem i (v::done) =
            if i=id then v::ownerMarks owners st.mem i done else ownerMarks owners st.mem i done := by
          rw [hm i]
          by_cases hId : i=id
          · subst i
            simp [ownerMarks,show st.mem (markedOwnerAddress owners v.val)=id.val+1 from hWord]
          · have hne : id.val≠i.val := fun e => hId (Fin.ext e.symm)
            simp [ownerMarks,hId,show st.mem (markedOwnerAddress owners v.val)=id.val+1 from hWord,hne]
        rw [funext he,hMidMem,ite_eq_right hz]
        exact hDone.push hFit v id hFresh
    obtain ⟨after,work,hRun,hLists,hAfterFrame,hPos,hWork⟩ :=
      ih (v::done) hFull (by rwa [←hV]) (fun u => (hKeepOwners u).symm ▸ hWords u) hDoneNext
    refine ⟨after,c+work+2,?_,?_,fun a ha => (hAfterFrame a ha).trans (hKeep a ha),hPos.trans hMidPos,by omega⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨v.val+1,mid,c,work,
        by simp [Expr.eval,hCount.count_eq],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
    · simpa only [ownerMarks_frame _ _ hKeepOwners] using hLists

theorem collectCoverMarks_runs {n k owners w pos : ℕ} {tapes : CoverMarkTapes}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (hFit : tapes.Fits owners n k w)
    (hWords : ∀ v : Fin n, mem (markedOwnerAddress owners v.val) ≤ k)
    (hHeads : ∀ i : Fin k, mem (tapes.heads+i.val)=0)
    (hLengths : ∀ i : Fin k, mem (tapes.lengths+i.val)=0) :
    ∃ (after : State) (work : ℕ),
      Runs w host bits collectCoverMarks (startState (collectCoverMarkArgs tapes n owners) mem pos)
        .normal after work ∧
      tapes.Holds after.mem (fun i : Fin k => ownerMarks owners mem i (List.finRange n)) ∧
      (∀ a, a < tapes.heads ∨ tapes.links+n ≤ a → after.mem a = mem a) ∧
      after.pos = pos ∧ work ≤ 53*n+2 := by
  have hEmpty : tapes.Holds mem (fun i : Fin k => ownerMarks owners mem i ([] : List (Fin n))) :=
    ⟨hHeads,hLengths,fun _ => trivial⟩
  have hReg : CoverMarkRegisters tapes owners (List.finRange n).length
      (startState (collectCoverMarkArgs tapes n owners) mem pos) := by
    rw [List.length_finRange]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  simpa only [List.length_finRange,startState] using collectCoverMarks_loop (bits := bits) (host := host)
    (List.finRange n) [] (by simp) hFit hReg hWords hEmpty

end GreedyShortcuts.ChainCoverFlow.SparseInput
