import WriteRequestHeader
import WriteAuxiliaryRows

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM PriceInput

theorem auxiliarySupply_values (n : ℕ) :
    (auxiliarySupply n).toList = List.replicate n (-1 : ℤ)++[(n : ℤ)] := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < n+1 := by simpa using hi
  by_cases h : i < n
  · have hne : (⟨i,hi'⟩ : Fin (n+1)) ≠ Fin.last n := by
      intro eq
      have he := congrArg Fin.val eq
      change i = n at he
      omega
    rw [List.getElem_append_left (by simpa using h),Vector.getElem_toList]
    simp [auxiliarySupply,hne]
  · have he : i = n := by omega
    subst i
    rw [List.getElem_append_right (by simp),Vector.getElem_toList]
    simp [auxiliarySupply]
    exact Fin.ext rfl

def auxiliarySupplyFields (n : ℕ) : List PackedField :=
  List.replicate n (.signed (-1))++[.signed n]

theorem auxiliarySupplyFields_eq (n : ℕ) :
    (auxiliarySupply n).toList.map PackedField.signed = auxiliarySupplyFields n := by
  rw [auxiliarySupply_values]
  simp [auxiliarySupplyFields]

private def negativeArgs : List Expr := [.reg 0,.reg 1,.const 1,.const 1,.const 1]
private def lastArgs : List Expr := [.reg 0,.reg 1,.const 1,.reg 3,.const 0]

private def emitNegativeStep (proc : ℕ) : Stmt :=
  .seq (.call 4 proc negativeArgs)
    (.seq (.assign 0 (.bin .add (.reg 0) (.const 3)))
      (.seq (.assign 1 (.bin .add (.reg 1) (.const 1)))
        (.assign 2 (.bin .sub (.reg 2) (.const 1)))))

private def negativeLoop (proc : ℕ) : Stmt := .loop (.reg 2) (emitNegativeStep proc)

/-- Write one unit of demand per residual vertex and their sum at the
artificial origin. Registers are the two destinations, n and n again. -/
def writeAuxiliarySupply (proc : ℕ) : Stmt :=
  .seq (negativeLoop proc) (.call 4 proc lastArgs)

private theorem negativeLoop_runs {w proc : ℕ} {host : Program} {bits : ℕ → Bool}
    (hProc : host.procs[proc]? = some writeRequestField) (len : ℕ)
    {st : State} {tape mags : ℕ}
    (hTape : st.regs 0 = tape) (hMags : st.regs 1 = mags) (hCount : st.regs 2 = len)
    (hFit : tape+3*len < 2^w) (hBelow : mags+len ≤ tape) :
    let fields := List.replicate len (PackedField.signed (-1))
    ∃ finish, Runs w host bits (negativeLoop proc) st .normal finish (42*len+2) ∧
      ListAt finish.mem tape (fieldsInput fields) ∧
      ListAt finish.mem mags (fields.map PackedField.magnitude) ∧
      (∀ i, (i < tape ∨ tape+3*len ≤ i) → (i < mags ∨ mags+len ≤ i) → finish.mem i = st.mem i) ∧
      finish.regs 0 = tape+3*len ∧ finish.regs 1 = mags+len ∧
      finish.regs 3 = st.regs 3 ∧ finish.pos = st.pos := by
  induction len generalizing st tape mags with
  | zero =>
    refine ⟨st,?_,listAt_nil _ _,listAt_nil _ _,fun _ _ _ => rfl,
      by simpa using hTape,by simpa using hMags,rfl,rfl⟩
    exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hCount,rfl,rfl,rfl⟩)
  | succ len ih =>
    have hTape' : tape+3 < 2^w := by omega
    have hMags' : mags+1 < 2^w := by omega
    have hOne : 1 < 2^w := by omega
    have hThree : 3 < 2^w := by omega
    have hLen : len < 2^w := by omega
    obtain ⟨packed,hPack,hField,hMag,hFrame,hPos⟩ := writeRequestField_runs (w := w)
      (host := host) (bits := bits) (tape := tape) (mags := mags) (tag := 1) (magnitude := 1) (sign := 1)
      (mem := st.mem) (pos := st.pos) hTape'.le (Or.inl (by omega))
    let called := {packed with regs := Function.update st.regs 4 0}
    have hCall : Runs w host bits (.call 4 proc negativeArgs) st .normal called 25 :=
      runs_call_iff.mpr ⟨[tape,mags,1,1,1],_,.normal,packed,19,
        by simp [negativeArgs,Expr.eval,evalArgs,hTape,hMags,hOne],hProc,hPack,rfl,rfl,rfl⟩
    let moved := Function.update (Function.update called.regs 0 (tape+3)) 1 (mags+1)
    let mid := {called with regs := Function.update moved 2 len}
    have hMove : Runs w host bits
        (.seq (.assign 0 (.bin .add (.reg 0) (.const 3)))
          (.seq (.assign 1 (.bin .add (.reg 1) (.const 1))) (.assign 2 (.bin .sub (.reg 2) (.const 1)))))
        called .normal mid 14 := by
      exact ⟨4,by simp [exec,Expr.eval,Expr.size,BinOp.eval,called,moved,mid,hTape,hMags,hCount,
        hTape',hMags',hOne,hThree,hLen]⟩
    have hStep : Runs w host bits (emitNegativeStep proc) st .normal mid 40 :=
      runs_seq_iff.mpr (Or.inr ⟨called,25,14,hCall,hMove,rfl⟩)
    obtain ⟨finish,hRun,hTailTape,hTailMags,hTailFrame,hFinalTape,hFinalMags,h3,hRestPos⟩ :=
      ih (st := mid) (tape := tape+3) (mags := mags+1) (by simp [mid,moved])
        (by simp [mid,moved]) (by simp [mid]) (by omega) (by omega)
    have hOut : fieldsInput (List.replicate (len+1) (.signed (-1))) =
        [1,1,1]++fieldsInput (List.replicate len (.signed (-1))) := rfl
    have hMs : (List.replicate (len+1) (.signed (-1) : PackedField)).map PackedField.magnitude =
        1::(List.replicate len (.signed (-1))).map PackedField.magnitude := rfl
    refine ⟨finish,?_,?_,?_,?_,by omega,by omega,?_,hRestPos.trans hPos⟩
    · exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨len+1,mid,40,42*len+2,
        by simp [Expr.eval,hCount],by omega,hStep,hRun,by simp [Expr.size]; omega⟩))
    · rw [hOut,listAt_append]
      refine ⟨?_,hTailTape⟩
      intro i hi
      have hIndex : i < 3 := hi
      exact (hTailFrame _ (Or.inl (by omega)) (Or.inr (by omega))).trans (hField i hi)
    · rw [hMs,listAt_cons]
      exact ⟨(hTailFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans hMag,hTailMags⟩
    · intro i ht hm
      exact (hTailFrame _ (by omega) (by omega)).trans (hFrame _ (by omega) (by omega))
    · exact h3.trans (by simp [mid,moved,called])

/-- Pack the exact signed demands into both data buffers in linear work. -/
theorem writeAuxiliarySupply_runs {w proc tape mags n pos : ℕ} {host : Program} {bits : ℕ → Bool}
    {mem : ℕ → ℕ} (hProc : host.procs[proc]? = some writeRequestField)
    (hFit : tape+3*(n+1) < 2^w) (hBelow : mags+n+1 ≤ tape) :
    let fields := auxiliarySupplyFields n
    ∃ finish, Runs w host bits (writeAuxiliarySupply proc) (startState [tape,mags,n,n] mem pos)
        .normal finish (42*n+28) ∧
      ListAt finish.mem tape (fieldsInput fields) ∧ ListAt finish.mem mags (fields.map PackedField.magnitude) ∧
      (∀ i, (i < tape ∨ tape+3*(n+1) ≤ i) → (i < mags ∨ mags+n+1 ≤ i) → finish.mem i = mem i) ∧
      finish.pos = pos := by
  let initial := startState [tape,mags,n,n] mem pos
  obtain ⟨mid,hLoop,hTape,hMags,hFrame,hEndT,hEndM,h3,hPos⟩ := negativeLoop_runs
    (w := w) (bits := bits) hProc n (st := initial) (tape := tape) (mags := mags)
    (by simp [initial,startState]) (by simp [initial,startState]) (by simp [initial,startState])
    (by omega) (by omega)
  obtain ⟨stored,hPack,hTail,hLast,hTailFrame,hTailPos⟩ := writeRequestField_runs (w := w)
    (host := host) (bits := bits) (tape := tape+3*n) (mags := mags+n) (tag := 1) (magnitude := n) (sign := 0)
    (mem := mid.mem) (pos := mid.pos) (by omega) (Or.inl (by omega))
  let finish := {stored with regs := Function.update mid.regs 4 0}
  have hOne : 1 < 2^w := by omega
  have hZero : 0 < 2^w := by omega
  have hN : mid.regs 3 = n := h3.trans (by simp [initial,startState])
  have hCall : Runs w host bits (.call 4 proc lastArgs) mid .normal finish 25 :=
    runs_call_iff.mpr ⟨[tape+3*n,mags+n,1,n,0],_,.normal,stored,19,
      by simp [lastArgs,Expr.eval,evalArgs,hEndT,hEndM,hN,hOne,hZero],hProc,hPack,rfl,rfl,rfl⟩
  refine ⟨finish,runs_seq_iff.mpr (Or.inr ⟨mid,42*n+2,25,hLoop,hCall,by omega⟩),?_,?_,?_,hTailPos.trans hPos⟩
  · rw [auxiliarySupplyFields,fieldsInput,List.flatMap_append,listAt_append]
    have hFirstLen : (fieldsInput (List.replicate n (.signed (-1)))).length = 3*n := by simp
    refine ⟨?_,?_⟩
    · intro i hi
      have hLt : i < 3*n := by simpa [fieldsInput] using (hFirstLen ▸ hi)
      exact (hTailFrame (tape+i) (Or.inl (by omega)) (by omega)).trans (hTape i hi)
    · change ListAt stored.mem (tape+(fieldsInput (List.replicate n (.signed (-1)))).length) [1,n,0]
      rw [hFirstLen]
      exact hTail
  · rw [auxiliarySupplyFields,List.map_append,listAt_append,List.length_map,List.length_replicate]
    refine ⟨?_,listAt_singleton.mpr hLast⟩
    intro i hi
    have hIndex : i < n := by simpa using hi
    exact (hTailFrame (mags+i) (Or.inl (by omega)) (by omega)).trans (hMags i hi)
  · intro i ht hm
    exact (hTailFrame i (by omega) (by omega)).trans (hFrame i (by omega) (by omega))

end GreedyShortcuts.ChainCoverFlow.WordCodec
