import WriteRequestArc
import PreparedResidualTape

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM PriceInput FlowPriceTransport SparseInput

def artificialRow {n : ℕ} (j : Fin n) : BoundedArc (n+1) := ⟨⟨Fin.last n,j.castSucc,0⟩,n⟩

def auxiliaryResidualRow {n : ℕ} (r : Sweep.Arc n) : BoundedArc (n+1) :=
  ⟨⟨r.tail.castSucc,r.head.castSucc,r.cost⟩,n⟩

theorem auxiliaryArcs_eq_rows {n : ℕ} (rows : List (Sweep.Arc n)) :
    auxiliaryArcs rows = (List.finRange n).map artificialRow++rows.map auxiliaryResidualRow := rfl

private def artificialArgs : List Expr := [.reg 0,.reg 1,.reg 3,.reg 2,.reg 3,.const 0,.const 0]

private def residualLoad (k : ℕ) : Expr := .load (.bin .add (.reg 2) (.const k))

private def residualArgs : List Expr :=
  [.reg 0,.reg 1,.load (.reg 2),residualLoad 1,.reg 3,residualLoad 2,residualLoad 3]

/-- Read the artificial target from register two, with the capacity
and artificial origin in register three. -/
def writeAuxiliaryStartRow (arcProc : ℕ) : Stmt := .call 4 arcProc artificialArgs

/-- Read the next residual quadruple from the address in register two. -/
def writeAuxiliaryResidualRow (arcProc : ℕ) : Stmt := .call 4 arcProc residualArgs

theorem writeAuxiliaryStartRow_runs {n w arcProc blockProc fieldProc tape mags pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (j : Fin n)
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hFit : tape+15 ≤ 2^w) (hBelow : mags+5 ≤ tape) :
    let fields := splitRowFields (artificialRow j)
    ∃ finish, Runs w host bits (writeAuxiliaryStartRow arcProc)
        (startState [tape,mags,j.val,n] mem pos) .normal finish 178 ∧
      ListAt finish.mem tape (fieldsInput fields) ∧ ListAt finish.mem mags (fields.map PackedField.magnitude) ∧
      (∀ i, (i < tape ∨ tape+15 ≤ i) → (i < mags ∨ mags+5 ≤ i) → finish.mem i = mem i) ∧
      finish.pos = pos := by
  let initial := startState [tape,mags,j.val,n] mem pos
  obtain ⟨packed,hRun,hTape,hMags,hFrame,hPos⟩ := writeRequestArc_runs (w := w) (bits := bits)
    (pos := pos) (mem := mem) (tape := tape) (mags := mags) (artificialRow j) hBlock hField hFit hBelow
  let finish := {packed with regs := Function.update initial.regs 4 0}
  have h₀ : 0 < 2^w := by omega
  have hArgs : evalArgs w initial artificialArgs = some [tape,mags,n,j.val,n,0,0] := by
    simp [artificialArgs,initial,startState,Expr.eval,evalArgs,h₀]
  have hWrite : Runs w host bits (writeRequestArc blockProc) (startState [tape,mags,n,j.val,n,0,0] mem pos)
      .normal packed 170 := by
    simpa [artificialRow] using hRun
  exact ⟨finish,runs_call_iff.mpr ⟨_,writeRequestArc blockProc,.normal,packed,170,hArgs,hArc,hWrite,rfl,rfl,rfl⟩,
    hTape,hMags,hFrame,hPos⟩

theorem writeAuxiliaryResidualRow_runs {n w arcProc blockProc fieldProc tape mags cursor pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (a : Sweep.Arc n)
    (hArc : host.procs[arcProc]? = some (writeRequestArc blockProc))
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hFit : tape+15 ≤ 2^w) (hBelow : mags+5 ≤ tape)
    (hInput : ListAt mem cursor (residualRecord a)) (hCursor : cursor+4 ≤ 2^w) :
    let fields := splitRowFields (auxiliaryResidualRow a)
    ∃ finish, Runs w host bits (writeAuxiliaryResidualRow arcProc)
        (startState [tape,mags,cursor,n] mem pos) .normal finish 188 ∧
      ListAt finish.mem tape (fieldsInput fields) ∧ ListAt finish.mem mags (fields.map PackedField.magnitude) ∧
      (∀ i, (i < tape ∨ tape+15 ≤ i) → (i < mags ∨ mags+5 ≤ i) → finish.mem i = mem i) ∧
      finish.pos = pos := by
  let sign : ℕ := if a.cost < 0 then 1 else 0
  let initial := startState [tape,mags,cursor,n] mem pos
  obtain ⟨packed,hRun,hTape,hMags,hFrame,hPos⟩ := writeRequestArc_runs (w := w) (bits := bits)
    (pos := pos) (mem := mem) (tape := tape) (mags := mags) (auxiliaryResidualRow a) hBlock hField hFit hBelow
  let finish := {packed with regs := Function.update initial.regs 4 0}
  have h₁ : 1 < 2^w := by omega
  have h₂ : 2 < 2^w := by omega
  have h₃ : 3 < 2^w := by omega
  have hc₁ : cursor+1 < 2^w := by omega
  have hc₂ : cursor+2 < 2^w := by omega
  have hc₃ : cursor+3 < 2^w := by omega
  have ht := listAt_cons.mp (show ListAt mem cursor (a.tail.val::a.head.val::a.cost.natAbs::[sign]) from hInput)
  obtain ⟨hTail,hRest⟩ := ht
  have hHead : mem (cursor+1) = a.head.val := (listAt_cons.mp hRest).1
  have hCost : mem (cursor+2) = a.cost.natAbs := (listAt_cons.mp (listAt_cons.mp hRest).2).1
  have hSign : mem (cursor+3) = sign := listAt_singleton.mp (listAt_cons.mp (listAt_cons.mp hRest).2).2
  have hArgs : evalArgs w initial residualArgs =
      some [tape,mags,a.tail.val,a.head.val,n,a.cost.natAbs,sign] := by
    simp [residualArgs,residualLoad,initial,startState,Expr.eval,evalArgs,BinOp.eval,
      h₁,h₂,h₃,hc₁,hc₂,hc₃,hTail,hHead,hCost,hSign]
  have hWrite : Runs w host bits (writeRequestArc blockProc)
      (startState [tape,mags,a.tail.val,a.head.val,n,a.cost.natAbs,sign] mem pos) .normal packed 170 := hRun
  exact ⟨finish,runs_call_iff.mpr ⟨_,writeRequestArc blockProc,.normal,packed,170,hArgs,hArc,hWrite,rfl,rfl,rfl⟩,
    hTape,hMags,hFrame,hPos⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
