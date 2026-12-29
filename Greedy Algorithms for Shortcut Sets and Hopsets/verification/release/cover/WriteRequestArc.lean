import WriteRequestBlock
import EmitResidualRow

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM PriceInput

private def arcFieldArgs : List Expr :=
  [.reg 0,.reg 1,.const 0,
   .const 0,.reg 2,.const 0,
   .const 0,.reg 3,.const 0,
   .const 1,.const 0,.const 0,
   .const 1,.reg 4,.const 0,
   .const 1,.reg 5,.reg 6]

/-- The inputs are the tape and magnitude destinations, tail, head,
capacity, cost magnitude and cost sign. Lower capacity is zero. -/
def writeRequestArc (blockProc : ℕ) : Stmt := .call 7 blockProc arcFieldArgs

/-- Pack one zero-lower-capacity row for the generated solver request. -/
theorem writeRequestArc_runs {n w fieldProc blockProc tape mags pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ} (a : BoundedArc n)
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 5))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hFit : tape+15 ≤ 2^w) (hBelow : mags+5 ≤ tape) :
    let fields := splitRowFields a
    let sign : ℕ := if a.arc.cost < 0 then 1 else 0
    ∃ finish, Runs w host bits (writeRequestArc blockProc)
        (startState [tape,mags,a.arc.tail.val,a.arc.head.val,a.limit,a.arc.cost.natAbs,sign] mem pos)
        .normal finish 170 ∧
      ListAt finish.mem tape (fieldsInput fields) ∧
      ListAt finish.mem mags (fields.map PackedField.magnitude) ∧
      (∀ i, (i < tape ∨ tape+15 ≤ i) → (i < mags ∨ mags+5 ≤ i) → finish.mem i = mem i) ∧
      finish.pos = pos := by
  let fields := splitRowFields a
  let sign : ℕ := if a.arc.cost < 0 then 1 else 0
  let initial := startState [tape,mags,a.arc.tail.val,a.arc.head.val,a.limit,a.arc.cost.natAbs,sign] mem pos
  have hArgList : [tape,mags,0]++fieldsInput fields =
      [tape,mags,0,0,a.arc.tail.val,0,0,a.arc.head.val,0,1,0,0,1,a.limit,0,1,a.arc.cost.natAbs,sign] := by
    simp [fields,fieldsInput,splitRowFields,PackedField.inputWords,sign]
  obtain ⟨packed,hRun,hTape,hMags,hFrame,hPos⟩ := writeRequestBlock_runs (w := w)
    (bits := bits) (tape := tape) (mags := mags) (pos := pos) (mem := mem) fields hField hFit hBelow
  let finish := {packed with regs := Function.update initial.regs 7 0}
  have h₀ : 0 < 2^w := by omega
  have h₁ : 1 < 2^w := by omega
  have hArgs : evalArgs w initial arcFieldArgs = some ([tape,mags,0]++fieldsInput fields) := by
    rw [hArgList]
    simp [arcFieldArgs,evalArgs,Expr.eval,initial,startState,h₀,h₁]
  have hCall : Runs w host bits (writeRequestArc blockProc) initial .normal finish 170 :=
    runs_call_iff.mpr ⟨_,writeRequestBlock fieldProc 5,.normal,packed,151,hArgs,hBlock,hRun,rfl,rfl,rfl⟩
  exact ⟨finish,hCall,hTape,hMags,hFrame,hPos⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
