import WriteRequestField

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM

private def tag (field : PackedField) : ℕ := match field with
  | .unsigned _ => 0
  | .signed _ => 1

private def sign (field : PackedField) : ℕ := match field with
  | .unsigned _ => 0
  | .signed z => if z < 0 then 1 else 0

private theorem fieldWords (field : PackedField) :
    field.inputWords = [tag field,field.magnitude,sign field] := by cases field <;> rfl

private def offsetAt (r k : ℕ) : Expr := .bin .add (.reg r) (.const k)

private def writeArgs (k : ℕ) : List Expr :=
  [offsetAt 0 (3*k),offsetAt 1 k,.reg (3+3*k),.reg (3+3*k+1),.reg (3+3*k+2)]

private def writeBlockAt (fieldProc : ℕ) : ℕ → ℕ → Stmt
  | _, 0 => .nop
  | offset, len+1 => .seq (.call 2 fieldProc (writeArgs offset)) (writeBlockAt fieldProc (offset+1) len)

/-- Registers 0 and 1 hold the two destinations. Each successive
triple from register 3 holds the tag, magnitude and sign of one field. -/
def writeRequestBlock (fieldProc count : ℕ) : Stmt := writeBlockAt fieldProc 0 count

private theorem writeBlockAt_runs {w fieldProc : ℕ} {host : Program} {bits : ℕ → Bool}
    (hProc : host.procs[fieldProc]? = some writeRequestField)
    (fields : List PackedField) {offset tape mags : ℕ} {st : State}
    (hTape : st.regs 0 = tape) (hMags : st.regs 1 = mags)
    (hData : ListAt st.regs (3+3*offset) (fieldsInput fields))
    (hRoom : tape+3*(offset+fields.length) ≤ 2^w) (hBelow : mags+offset+fields.length ≤ tape) :
    ∃ finish, Runs w host bits (writeBlockAt fieldProc offset fields.length) st
        .normal finish (30*fields.length+1) ∧
      ListAt finish.mem (tape+3*offset) (fieldsInput fields) ∧
      ListAt finish.mem (mags+offset) (fields.map PackedField.magnitude) ∧
      (∀ i, (i < tape+3*offset ∨ tape+3*(offset+fields.length) ≤ i) →
        (i < mags+offset ∨ mags+offset+fields.length ≤ i) → finish.mem i = st.mem i) ∧
      (∀ i, i ≠ 2 → finish.regs i = st.regs i) ∧ finish.pos = st.pos := by
  induction fields generalizing offset st with
  | nil =>
    exact ⟨st,runs_nop_iff.mpr ⟨rfl,rfl,rfl⟩,listAt_nil _ _,listAt_nil _ _,
      fun _ _ _ => rfl,fun _ _ => rfl,rfl⟩
  | cons field rest ih =>
    let t := tape+3*offset
    let m := mags+offset
    have hLen : (field::rest).length = rest.length+1 := rfl
    rw [hLen] at hRoom hBelow
    have hSeparate : m < t := by dsimp [t,m]; omega
    have hCell₁ : t < 2^w := by dsimp [t]; omega
    have hCell₂ : m < 2^w := hSeparate.trans hCell₁
    have hOffset₁ : 3*offset < 2^w := by dsimp [t] at hCell₁; omega
    have hOffset₂ : offset < 2^w := by dsimp [m] at hCell₂; omega
    obtain ⟨hHead,hTail⟩ := listAt_append.mp (show ListAt st.regs (3+3*offset)
      (field.inputWords++fieldsInput rest) from hData)
    rw [fieldWords] at hHead
    have hTag : st.regs (3+3*offset) = tag field := (listAt_cons.mp hHead).1
    have hVal : st.regs (3+3*offset+1) = field.magnitude := (listAt_cons.mp (listAt_cons.mp hHead).2).1
    have hSign : st.regs (3+3*offset+2) = sign field := by
      have h := (listAt_cons.mp (listAt_cons.mp (listAt_cons.mp hHead).2).2).1
      rw [show 3+3*offset+1+1 = 3+3*offset+2 by omega] at h
      exact h
    obtain ⟨written,hRun,hWords,hMagnitude,hFrame,hPos⟩ := writeRequestField_runs
      (w := w) (host := host) (bits := bits) (mem := st.mem) (pos := st.pos) (tag := tag field)
      (magnitude := field.magnitude) (sign := sign field) (tape := t) (mags := m)
      (by dsimp [t]; omega) (Or.inl hSeparate)
    let mid := {written with regs := Function.update st.regs 2 0}
    have hCall : Runs w host bits (.call 2 fieldProc (writeArgs offset)) st .normal mid 29 := by
      refine runs_call_iff.mpr ⟨[t,m,tag field,field.magnitude,sign field],_,.normal,written,19,
        ?_,hProc,hRun,rfl,rfl,rfl⟩
      simp [writeArgs,offsetAt,evalArgs,Expr.eval,BinOp.eval,hTape,hMags,hTag,hVal,hSign,
        hOffset₁,hOffset₂,← show t = tape+3*offset from rfl,← show m = mags+offset from rfl,hCell₁,hCell₂]
    have hStartTape : tape+3*(offset+1) = t+3 := by dsimp [t]; omega
    have hStartMag : mags+(offset+1) = m+1 := by dsimp [m]; omega
    have hRegTail : ListAt mid.regs (3+3*(offset+1)) (fieldsInput rest) := by
      rw [PackedField.input_length,show 3+3*offset+3 = 3+3*(offset+1) by omega] at hTail
      intro i hi
      exact (Function.update_of_ne (by omega : 3+3*(offset+1)+i ≠ 2) _ _).trans (hTail i hi)
    obtain ⟨finish,hRestRun,hRestTape,hRestMags,hRestFrame,hRegs,hRestPos⟩ :=
      ih (offset := offset+1) (st := mid) (by simp [mid,hTape]) (by simp [mid,hMags]) hRegTail
        (by rw [show offset+1+rest.length = offset+(rest.length+1) by omega]; exact hRoom)
        (by omega)
    refine ⟨finish,?_,?_,?_,?_,?_,hRestPos.trans hPos⟩
    · rw [hLen]
      exact runs_seq_iff.mpr (Or.inr ⟨mid,29,30*rest.length+1,hCall,hRestRun,by omega⟩)
    · change ListAt finish.mem t (field.inputWords++fieldsInput rest)
      rw [listAt_append,PackedField.input_length,← hStartTape]
      refine ⟨?_,hRestTape⟩
      have hOldField : ListAt mid.mem t field.inputWords := by
        rw [fieldWords]
        exact hWords
      intro i hi
      rw [PackedField.input_length] at hi
      have ht : t+i < tape+3*(offset+1) := by omega
      have hm : mags+(offset+1)+rest.length ≤ t+i := by dsimp [t]; omega
      exact (hRestFrame _ (Or.inl ht) (Or.inr hm)).trans
        (hOldField i (by simpa using hi))
    · change ListAt finish.mem m (field.magnitude::rest.map PackedField.magnitude)
      rw [listAt_cons,← hStartMag]
      refine ⟨?_,hRestMags⟩
      exact (hRestFrame _ (Or.inl (by omega)) (Or.inl (by omega))).trans hMagnitude
    · intro i ht hm
      rw [hLen] at ht hm
      have hLimT : tape+3*(offset+1+rest.length) = tape+3*(offset+(rest.length+1)) := by omega
      have hLimM : mags+(offset+1)+rest.length = mags+offset+(rest.length+1) := by omega
      rw [hLimT,hLimM] at hRestFrame
      change i < t ∨ tape+3*(offset+(rest.length+1)) ≤ i at ht
      change i < m ∨ mags+offset+(rest.length+1) ≤ i at hm
      exact (hRestFrame i (by omega) (by omega)).trans (hFrame i (by dsimp [t]; omega) (by dsimp [m]; omega))
    · intro i hi
      exact (hRegs i hi).trans (Function.update_of_ne hi _ _)

/-- Pack one bounded block of fields using only actual calls and stores. -/
theorem writeRequestBlock_runs {w fieldProc tape mags pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ} (fields : List PackedField)
    (hProc : host.procs[fieldProc]? = some writeRequestField)
    (hRoom : tape+3*fields.length ≤ 2^w) (hBelow : mags+fields.length ≤ tape) :
    ∃ finish, Runs w host bits (writeRequestBlock fieldProc fields.length)
        (startState ([tape,mags,0]++fieldsInput fields) mem pos) .normal finish (30*fields.length+1) ∧
      ListAt finish.mem tape (fieldsInput fields) ∧
      ListAt finish.mem mags (fields.map PackedField.magnitude) ∧
      (∀ i, (i < tape ∨ tape+3*fields.length ≤ i) →
        (i < mags ∨ mags+fields.length ≤ i) → finish.mem i = mem i) ∧ finish.pos = pos := by
  let st := startState ([tape,mags,0]++fieldsInput fields) mem pos
  have hInputs : ListAt st.regs 3 (fieldsInput fields) := by
    intro i hi
    change (tape::mags::0::fieldsInput fields)[3+i]?.getD 0 = _
    rw [Nat.add_comm 3 i]
    change (fieldsInput fields)[i]?.getD 0 = _
    exact congrArg (fun x : Option ℕ => x.getD 0) (List.getElem?_eq_getElem hi)
  obtain ⟨finish,hRun,hTape,hMags,hFrame,_,hPos⟩ :=
    writeBlockAt_runs (offset := 0) (st := st) (bits := bits) (tape := tape) (mags := mags) hProc fields
      (by simp [st,startState]) (by simp [st,startState]) (by simpa using hInputs)
      (by simpa using hRoom) (by simpa using hBelow)
  exact ⟨finish,hRun,by simpa using hTape,by simpa using hMags,by simpa [st,startState] using hFrame,hPos⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
