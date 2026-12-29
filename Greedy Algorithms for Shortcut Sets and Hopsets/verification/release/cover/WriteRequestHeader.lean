import WriteRequestBlock

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM

private def headerArgs : List Expr :=
  [.reg 0,.reg 1,.const 0,.const 0,.reg 2,.const 0,.const 0,.reg 3,.const 0]

/-- Pack the two dimensions. The limb width is computed later from
the full magnitude tape. -/
def writeRequestHeader (blockProc : ℕ) : Stmt := .call 4 blockProc headerArgs

theorem writeRequestHeader_runs {w fieldProc blockProc tape mags n m pos : ℕ}
    {host : Program} {bits : ℕ → Bool} {mem : ℕ → ℕ}
    (hBlock : host.procs[blockProc]? = some (writeRequestBlock fieldProc 2))
    (hField : host.procs[fieldProc]? = some writeRequestField)
    (hFit : tape+6 ≤ 2^w) (hBelow : mags+2 ≤ tape) :
    ∃ finish, Runs w host bits (writeRequestHeader blockProc) (startState [tape,mags,n,m] mem pos)
        .normal finish 71 ∧
      ListAt finish.mem tape [0,n,0,0,m,0] ∧ ListAt finish.mem mags [n,m] ∧
      (∀ i, (i < tape ∨ tape+6 ≤ i) → (i < mags ∨ mags+2 ≤ i) → finish.mem i = mem i) ∧
      finish.pos = pos := by
  let fields : List PackedField := [.unsigned n,.unsigned m]
  let initial := startState [tape,mags,n,m] mem pos
  have h₀ : 0 < 2^w := by omega
  obtain ⟨stored,hRun,hTape,hMags,hFrame,hPos⟩ := writeRequestBlock_runs (w := w)
    (bits := bits) (tape := tape) (mags := mags) (pos := pos) (mem := mem) fields hField hFit hBelow
  let finish := {stored with regs := Function.update initial.regs 4 0}
  have hArgs : evalArgs w initial headerArgs = some ([tape,mags,0]++fieldsInput fields) := by
    simp [headerArgs,initial,startState,evalArgs,Expr.eval,fields,fieldsInput,PackedField.inputWords,h₀]
  exact ⟨finish,runs_call_iff.mpr ⟨_,writeRequestBlock fieldProc 2,.normal,stored,61,hArgs,hBlock,hRun,rfl,rfl,rfl⟩,
    hTape,hMags,hFrame,hPos⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
