import EncodeWordStep

/-! Convert one fixed-width field record into the variable-width
external format. The header dimensions and arc indices are unsigned. -/
namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM MinCostFlow

inductive PackedField
  | unsigned (value : ℕ)
  | signed (value : ℤ)
  deriving Repr

def PackedField.magnitude : PackedField → ℕ
  | .unsigned a => a
  | .signed z => z.natAbs

def PackedField.inputWords : PackedField → List ℕ
  | .unsigned a => [0,a,0]
  | .signed z => [1,z.natAbs,if z < 0 then 1 else 0]

def PackedField.outputWords (width : ℕ) : PackedField → List ℕ
  | .unsigned a => [a]
  | .signed z => encodeInt width z

private def sourceAt (offset : ℕ) : Expr := .bin .add (.reg 0) (.const offset)

private def signedFieldArgs : List Expr := [.reg 1,.load (sourceAt 1),.load (sourceAt 2)]

/-- Register zero addresses the three input words. Register one
addresses the output. Return the next output pointer. -/
def encodePackedField (integerProc : ℕ) : Stmt :=
  .cond (.load (.reg 0))
    (.seq (.call 2 integerProc signedFieldArgs) (.ret (.reg 2)))
    (.seq (.store (.reg 1) (.load (sourceAt 1))) (.ret (.bin .add (.reg 1) (.const 1))))

/-- An actual call to the signed emitter or a single unsigned store
produces the canonical words within 38 host steps. -/
theorem encodePackedField_runs {w width integerProc src dest : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} (field : PackedField)
    (hProc : host.procs[integerProc]? = some encodeIntWord)
    (hSrc : st.regs 0 = src) (hDest : st.regs 1 = dest)
    (hInput : ListAt st.mem src field.inputWords) (hSrcFit : src+3 ≤ 2^w)
    (hDestFit : dest+(field.outputWords width).length < 2^w)
    (hWord : field.magnitude < 2^w) (hLimb : field.magnitude < 2^width) :
    ∃ finish cost, Runs w host bits (encodePackedField integerProc) st
      (.returned (dest+(field.outputWords width).length)) finish cost ∧
    ListAt finish.mem dest (field.outputWords width) ∧
    (∀ a, a < dest ∨ dest+(field.outputWords width).length ≤ a → finish.mem a = st.mem a) ∧
    finish.pos = st.pos ∧ (∀ a ∈ (field.outputWords width), a < 2^w) ∧ cost ≤ 38 := by
  have hOne : 1 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hSrcOne : src+1 < 2^w := by omega
  have hSrcTwo : src+2 < 2^w := by omega
  cases field with
  | unsigned a =>
    have hTag : st.mem src = 0 := by
      have h := hInput 0 (by simp [PackedField.inputWords])
      change st.mem (src+0) = 0 at h
      simpa only [Nat.add_zero] using h
    have hPayload : st.mem (src+1) = a := hInput 1 (by simp [PackedField.inputWords])
    change dest+1 < 2^w at hDestFit
    let finish := {st with mem := Function.update st.mem dest a}
    refine ⟨finish,14,⟨5,?_⟩,?_,?_,rfl,?_,by decide⟩
    · simp [encodePackedField,sourceAt,exec,Expr.eval,Expr.size,BinOp.eval,hSrc,hDest,hTag,hPayload,
        hOne,hSrcOne,hDestFit,PackedField.outputWords,finish]
    · intro i hi
      have : i = 0 := by
        change i < 1 at hi
        omega
      subst i
      simp [finish,PackedField.outputWords]
    · intro i hi
      change i < dest ∨ dest+1 ≤ i at hi
      exact Function.update_of_ne (by omega : i ≠ dest) _ _
    · simpa only [PackedField.outputWords,PackedField.magnitude,List.mem_singleton,forall_eq] using hWord
  | signed z =>
    let sign : ℕ := if z < 0 then 1 else 0
    have hTag : st.mem src = 1 := by
      have h := hInput 0 (by simp [PackedField.inputWords])
      change st.mem (src+0) = 1 at h
      simpa only [Nat.add_zero] using h
    have hPayload : st.mem (src+1) = z.natAbs := hInput 1 (by simp [PackedField.inputWords])
    have hSign : st.mem (src+2) = sign := hInput 2 (by simp [PackedField.inputWords])
    let entered := startState [dest,z.natAbs,sign] st.mem st.pos
    obtain ⟨written,cost,hNative,hStored,hFrame,hPos,hWords,hCost⟩ :=
      encodeIntWord_runs (host := host) (bits := bits) (start := entered) z
        (by simp [entered,startState]) (by simp [entered,startState])
        (by simp [entered,startState,sign]) hWord hLimb hDestFit
    have hArgs : evalArgs w st signedFieldArgs = some [dest,z.natAbs,sign] := by
      simp [signedFieldArgs,sourceAt,evalArgs,Expr.eval,BinOp.eval,hSrc,hDest,hOne,hTwo,
        hSrcOne,hSrcTwo,hPayload,hSign]
    let next := dest+(encodeInt width z).length
    let finish := {written with regs := Function.update st.regs 2 next}
    have hCall : Runs w host bits (.call 2 integerProc signedFieldArgs) st .normal finish (cost+10) :=
      runs_call_iff.mpr ⟨[dest,z.natAbs,sign],encodeIntWord,.returned next,written,cost,hArgs,hProc,hNative,
        rfl,rfl,by simp [signedFieldArgs,sourceAt,argsSize,Expr.size]; omega⟩
    have hRet : Runs w host bits (.ret (.reg 2)) finish (.returned next) finish 2 :=
      runs_ret_iff.mpr ⟨next,by simp [finish,Expr.eval],rfl,rfl,rfl⟩
    have hBranch : Runs w host bits (.seq (.call 2 integerProc signedFieldArgs) (.ret (.reg 2))) st
        (.returned next) finish (cost+13) :=
      runs_seq_iff.mpr (Or.inr ⟨finish,_,_,hCall,hRet,by omega⟩)
    refine ⟨finish,cost+16,?_,hStored,hFrame,hPos,hWords,?_⟩
    · unfold encodePackedField
      exact runs_cond_iff.mpr ⟨1,cost+13,by simp [Expr.eval,hSrc,hTag],
        by simpa [PackedField.outputWords,next] using hBranch,
        by simp [Expr.size]; omega⟩
    · split at hCost <;> omega

end GreedyShortcuts.ChainCoverFlow.WordCodec
