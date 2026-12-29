import EncodePackedField

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM

def fieldsInput (fields : List PackedField) : List ℕ := fields.flatMap PackedField.inputWords

def fieldsOutput (width : ℕ) (fields : List PackedField) : List ℕ :=
  fields.flatMap (PackedField.outputWords width)

@[simp] theorem PackedField.input_length (field : PackedField) : field.inputWords.length = 3 := by
  cases field <;> rfl

@[simp] theorem fieldsInput_length (fields : List PackedField) : (fieldsInput fields).length = 3*fields.length := by
  induction fields with
  | nil => rfl
  | cons head tail ih =>
    change (head.inputWords++fieldsInput tail).length = 3*(head::tail).length
    rw [List.length_append,PackedField.input_length,ih,List.length_cons]
    omega

private def nextPackedField (fieldProc : ℕ) : Stmt :=
  .seq (.call 1 fieldProc [.reg 0,.reg 1])
    (.seq (.assign 0 (.bin .add (.reg 0) (.const 3)))
      (.assign 2 (.bin .sub (.reg 2) (.const 1))))

/-- The first registers are the input pointer, output pointer and count. -/
def encodePackedFields (fieldProc : ℕ) : Stmt := .loop (.reg 2) (nextPackedField fieldProc)

private theorem nextPackedField_runs {w width fieldProc integerProc src dest count : ℕ}
    {host : Program} {bits : ℕ → Bool} {st : State} (field : PackedField)
    (hField : host.procs[fieldProc]? = some (encodePackedField integerProc))
    (hInt : host.procs[integerProc]? = some encodeIntWord)
    (hSrc : st.regs 0 = src) (hDest : st.regs 1 = dest) (hCount : st.regs 2 = count)
    (hInput : ListAt st.mem src field.inputWords) (hSrcFit : src+3 < 2^w)
    (hDestFit : dest+(field.outputWords width).length < 2^w) (hCountFit : count < 2^w)
    (hWord : field.magnitude < 2^w) (hLimb : field.magnitude < 2^width) :
    ∃ finish cost, Runs w host bits (nextPackedField fieldProc) st .normal finish cost ∧
      ListAt finish.mem dest (field.outputWords width) ∧
      (∀ a, a < dest ∨ dest+(field.outputWords width).length ≤ a → finish.mem a = st.mem a) ∧
      finish.regs 0 = src+3 ∧ finish.regs 1 = dest+(field.outputWords width).length ∧
      finish.regs 2 = count-1 ∧ finish.pos = st.pos ∧
      (∀ a ∈ (field.outputWords width), a < 2^w) ∧ cost ≤ 51 := by
  let entered := startState [src,dest] st.mem st.pos
  obtain ⟨after,cost,hRun,hStored,hFrame,hPos,hWords,hCost⟩ := encodePackedField_runs
    (host := host) (bits := bits) (st := entered) field hInt (by simp [entered,startState])
    (by simp [entered,startState]) hInput hSrcFit.le hDestFit hWord hLimb
  let written := {after with regs := Function.update st.regs 1 (dest+(field.outputWords width).length)}
  have hCall : Runs w host bits (.call 1 fieldProc [.reg 0,.reg 1]) st .normal written (cost+3) :=
    runs_call_iff.mpr ⟨[src,dest],encodePackedField integerProc,_,after,cost,
      by simp [evalArgs,Expr.eval,hSrc,hDest],hField,hRun,rfl,rfl,by simp [argsSize,Expr.size]; omega⟩
  let moved := {written with regs := Function.update written.regs 0 (src+3)}
  let finish := {moved with regs := Function.update moved.regs 2 (count-1)}
  have hThree : 3 < 2^w := by omega
  have hOne : 1 < 2^w := by omega
  have hRemaining : count-1 < 2^w := by omega
  have hMove : Runs w host bits (.assign 0 (.bin .add (.reg 0) (.const 3))) written .normal moved 4 :=
    runs_assign_iff.mpr ⟨src+3,by simp [written,Expr.eval,BinOp.eval,hSrc,hThree,hSrcFit],rfl,rfl,rfl⟩
  have hDec : Runs w host bits (.assign 2 (.bin .sub (.reg 2) (.const 1))) moved .normal finish 4 :=
    runs_assign_iff.mpr ⟨count-1,by simp [moved,written,Expr.eval,BinOp.eval,hCount,hOne,hRemaining],rfl,rfl,rfl⟩
  have hStep : Runs w host bits (nextPackedField fieldProc) st .normal finish (cost+13) :=
    runs_seq_iff.mpr (Or.inr ⟨written,_,9,hCall,
      runs_seq_iff.mpr (Or.inr ⟨moved,4,4,hMove,hDec,rfl⟩),by omega⟩)
  exact ⟨finish,cost+13,hStep,hStored,hFrame,by simp [finish,moved],
    by simp [finish,moved,written],by simp [finish],hPos,hWords,by omega⟩

/-- Emit a complete list of fields and keep all old memory outside
the output. The proof uses the exact lengths of the literal encodings. -/
theorem encodePackedFields_runs {w width fieldProc integerProc : ℕ} {host : Program}
    {bits : ℕ → Bool} (fields : List PackedField)
    (hField : host.procs[fieldProc]? = some (encodePackedField integerProc))
    (hInt : host.procs[integerProc]? = some encodeIntWord) {st : State} {src dest : ℕ}
    (hSrc : st.regs 0 = src) (hDest : st.regs 1 = dest) (hCount : st.regs 2 = fields.length)
    (hInput : ListAt st.mem src (fieldsInput fields)) (hSeparate : src+3*fields.length ≤ dest)
    (hFit : dest+(fieldsOutput width fields).length < 2^w)
    (hWords : ∀ f ∈ fields, f.magnitude < 2^w ∧ f.magnitude < 2^width) :
    ∃ finish cost, Runs w host bits (encodePackedFields fieldProc) st .normal finish cost ∧
      ListAt finish.mem dest (fieldsOutput width fields) ∧
      (∀ a, a < dest ∨ dest+(fieldsOutput width fields).length ≤ a → finish.mem a = st.mem a) ∧
      finish.regs 0 = src+3*fields.length ∧ finish.regs 1 = dest+(fieldsOutput width fields).length ∧
      finish.regs 2 = 0 ∧ finish.pos = st.pos ∧
      (∀ a ∈ (fieldsOutput width fields), a < 2^w) ∧ cost ≤ 53*fields.length+2 := by
  induction fields generalizing st src dest with
  | nil =>
    refine ⟨st,2,?_,listAt_nil _ _,fun _ _ => rfl,?_,?_,hCount,rfl,?_,by omega⟩
    · exact runs_loop_iff.mpr (Or.inl ⟨by simpa [Expr.eval] using hCount,rfl,rfl,rfl⟩)
    · simpa using hSrc
    · simpa [fieldsOutput] using hDest
    · simp [fieldsOutput]
  | cons f rest ih =>
    let first := f.outputWords width
    let tail := fieldsOutput width rest
    have hConsCount : (f::rest).length = rest.length+1 := rfl
    have hOutput : fieldsOutput width (f::rest) = first++tail := rfl
    obtain ⟨hFirst,hRest⟩ := listAt_append.mp
      (show ListAt st.mem src (f.inputWords++fieldsInput rest) from hInput)
    rw [PackedField.input_length] at hRest
    rw [hOutput,List.length_append] at hFit
    have hSmall : src+3 < 2^w := by omega
    obtain ⟨mid,firstCost,hRun,hStored,hFrame,h0,h1,h2,hPos,hStoredWords,hCost⟩ :=
      nextPackedField_runs (width := width) f hField hInt hSrc hDest hCount hFirst hSmall
        (by change dest+first.length < 2^w; omega) (by omega)
        (hWords f List.mem_cons_self).1 (hWords f List.mem_cons_self).2
    have hTail : ListAt mid.mem (src+3) (fieldsInput rest) := by
      intro i hi
      have hBelow : src+3+i < dest := by rw [fieldsInput_length] at hi; omega
      exact (hFrame (src+3+i) (Or.inl hBelow)).trans (hRest i hi)
    have hRoom : src+3+3*rest.length ≤ dest+first.length := by omega
    have hNext : dest+first.length+tail.length < 2^w := by omega
    obtain ⟨finish,lastCost,hNextRun,hNextWords,hNextFrame,hFinal0,hFinal1,hFinal2,hFinalPos,hWordFit,hLastCost⟩ :=
      ih (st := mid) (src := src+3) (dest := dest+first.length) h0 h1 (by rw [h2,hConsCount]; omega)
        hTail hRoom hNext (fun a ha => hWords a (List.mem_cons_of_mem _ ha))
    refine ⟨finish,firstCost+lastCost+2,?_,?_,?_,?_,?_,hFinal2,hFinalPos.trans hPos,?_,by omega⟩
    · apply runs_loop_iff.mpr
      exact Or.inr (Or.inr ⟨(f::rest).length,mid,firstCost,lastCost,by simp [Expr.eval,hCount],
        by simp,hRun,hNextRun,by simp [Expr.size]; omega⟩)
    · rw [hOutput,listAt_append]
      refine ⟨?_,hNextWords⟩
      intro i hi
      exact (hNextFrame (dest+i) (Or.inl (by omega))).trans (hStored i hi)
    · intro i hi
      rw [hOutput,List.length_append] at hi
      change i < dest ∨ dest+(first.length+tail.length) ≤ i at hi
      change ∀ a, a < dest ∨ dest+first.length ≤ a → mid.mem a = st.mem a at hFrame
      change ∀ a, a < dest+first.length ∨ dest+first.length+tail.length ≤ a →
        finish.mem a = mid.mem a at hNextFrame
      exact (hNextFrame i (by omega)).trans (hFrame i (by omega))
    · omega
    · rw [hOutput,List.length_append]
      change finish.regs 1 = dest+first.length+tail.length at hFinal1
      omega
    · intro a ha
      rw [hOutput,List.mem_append] at ha
      exact ha.elim (hStoredWords a) (hWordFit a)

/-- Return the pointer after all the emitted fields to the caller. -/
def encodePackedFieldsBody (fieldProc : ℕ) : Stmt :=
  .seq (encodePackedFields fieldProc) (.ret (.reg 1))

theorem encodePackedFieldsBody_runs {w width fieldProc integerProc : ℕ} {host : Program}
    {bits : ℕ → Bool} (fields : List PackedField)
    (hField : host.procs[fieldProc]? = some (encodePackedField integerProc))
    (hInt : host.procs[integerProc]? = some encodeIntWord) {st : State} {src dest : ℕ}
    (hSrc : st.regs 0 = src) (hDest : st.regs 1 = dest) (hCount : st.regs 2 = fields.length)
    (hInput : ListAt st.mem src (fieldsInput fields)) (hSeparate : src+3*fields.length ≤ dest)
    (hFit : dest+(fieldsOutput width fields).length < 2^w)
    (hWords : ∀ f ∈ fields, f.magnitude < 2^w ∧ f.magnitude < 2^width) :
    ∃ finish cost, Runs w host bits (encodePackedFieldsBody fieldProc) st
        (.returned (dest+(fieldsOutput width fields).length)) finish cost ∧
      ListAt finish.mem dest (fieldsOutput width fields) ∧
      (∀ a, a < dest ∨ dest+(fieldsOutput width fields).length ≤ a → finish.mem a = st.mem a) ∧
      finish.pos = st.pos ∧ (∀ a ∈ fieldsOutput width fields, a < 2^w) ∧ cost ≤ 53*fields.length+5 := by
  obtain ⟨finish,cost,hRun,hOutput,hFrame,_,hFinal,_,hPos,hWordFit,hCost⟩ :=
    encodePackedFields_runs fields hField hInt hSrc hDest hCount hInput hSeparate hFit hWords
  refine ⟨finish,cost+3,?_,hOutput,hFrame,hPos,hWordFit,by omega⟩
  have hReturn : Runs w host bits (.ret (.reg 1)) finish
      (.returned (dest+(fieldsOutput width fields).length)) finish 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,hFinal],rfl,rfl,rfl⟩
  exact runs_seq_iff.mpr (Or.inr ⟨finish,cost,2,hRun,hReturn,by omega⟩)

end GreedyShortcuts.ChainCoverFlow.WordCodec
