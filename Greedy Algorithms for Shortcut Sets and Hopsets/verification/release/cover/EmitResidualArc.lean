import EncodePackedRequest

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM

def residualArcWords (tail head : ℕ) (cost : ℤ) : List ℕ :=
  [tail,head,cost.natAbs,if cost < 0 then 1 else 0]

private def destAt (k : ℕ) : Expr := .bin .add (.reg 0) (.const k)

/-- Append the two endpoints and the signed cost to the residual rows. -/
def emitResidualArc : Stmt :=
  .seq (.store (.reg 0) (.reg 1))
    (.seq (.store (destAt 1) (.reg 2))
      (.seq (.store (destAt 2) (.reg 3))
        (.seq (.store (destAt 3) (.reg 4)) (.ret (destAt 4)))))

theorem emitResidualArc_runs {w dest tail head pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ} (cost : ℤ) (hFit : dest+4 < 2^w) :
    let sign : ℕ := if cost < 0 then 1 else 0
    ∃ finish, Runs w host bits emitResidualArc (startState [dest,tail,head,cost.natAbs,sign] mem pos)
        (.returned (dest+4)) finish 26 ∧
      ListAt finish.mem dest (residualArcWords tail head cost) ∧
      (∀ a, a < dest ∨ dest+4 ≤ a → finish.mem a = mem a) ∧ finish.pos = pos := by
  let sign : ℕ := if cost < 0 then 1 else 0
  let initial := startState [dest,tail,head,cost.natAbs,sign] mem pos
  let updated := Function.update (Function.update (Function.update (Function.update mem dest tail)
    (dest+1) head) (dest+2) cost.natAbs) (dest+3) sign
  let finish := {initial with mem := updated}
  have hd₁ : dest+1 < 2^w := by omega
  have hd₂ : dest+2 < 2^w := by omega
  have hd₃ : dest+3 < 2^w := by omega
  have h₁ : 1 < 2^w := by omega
  have h₂ : 2 < 2^w := by omega
  have h₃ : 3 < 2^w := by omega
  have h₄ : 4 < 2^w := by omega
  refine ⟨finish,⟨6,?_⟩,?_,?_,rfl⟩
  · simp [exec,emitResidualArc,destAt,initial,startState,Expr.eval,BinOp.eval,Expr.size,
      hd₁,hd₂,hd₃,hFit,h₁,h₂,h₃,h₄,finish,updated,sign]
  · intro i hi
    have h : i < 4 := hi
    interval_cases i <;> simp [finish,updated,residualArcWords,sign]
  · intro a ha
    change updated a = mem a
    unfold updated
    rw [Function.update_of_ne (by omega : a ≠ dest+3),Function.update_of_ne (by omega : a ≠ dest+2),
      Function.update_of_ne (by omega : a ≠ dest+1),Function.update_of_ne (by omega : a ≠ dest)]

/-- A residual direction that is absent consumes no output space. -/
theorem emitResidualArcIf_runs {w proc dest tail head value : ℕ} {host : Program}
    {bits : ℕ → Bool} {st : State} {condition : Expr} {args : List Expr} (cost : ℤ)
    (hProc : host.procs[proc]? = some emitResidualArc) (hDest : st.regs 2 = dest)
    (hCond : condition.eval w st = some value)
    (hArgs : evalArgs w st args = some [dest,tail,head,cost.natAbs,if cost < 0 then 1 else 0])
    (hFit : dest+(if value = 0 then [] else residualArcWords tail head cost).length < 2^w) :
    let output := if value = 0 then [] else residualArcWords tail head cost
    ∃ finish steps, Runs w host bits (.cond condition (.call 2 proc args) .nop)
        st .normal finish steps ∧
      ListAt finish.mem dest output ∧
      (∀ a, a < dest ∨ dest+output.length ≤ a → finish.mem a = st.mem a) ∧
      finish.regs = Function.update st.regs 2 (dest+output.length) ∧ finish.pos = st.pos ∧
      steps ≤ condition.size+argsSize args+28 := by
  by_cases hZero : value = 0
  · simp only [hZero,ite_true,List.length_nil,Nat.add_zero]
    refine ⟨st,condition.size+2,?_,listAt_nil _ _,fun _ _ => rfl,by simp [hDest],rfl,by omega⟩
    refine runs_cond_iff.mpr ⟨0,1,hZero ▸ hCond,?_,by omega⟩
    exact ⟨1,rfl⟩
  · simp only [hZero,ite_false] at hFit ⊢
    change dest+4 < 2^w at hFit
    obtain ⟨emitted,hRun,hData,hFrame,hPos⟩ := emitResidualArc_runs
      (host := host) (bits := bits) (mem := st.mem) (pos := st.pos) (tail := tail) (head := head) cost hFit
    let finish := {emitted with regs := Function.update st.regs 2 (dest+4)}
    have hCall : Runs w host bits (.call 2 proc args) st .normal finish (argsSize args+27) := by
      exact runs_call_iff.mpr ⟨_,emitResidualArc,.returned (dest+4),emitted,26,hArgs,
        hProc,hRun,rfl,rfl,by omega⟩
    refine ⟨finish,condition.size+argsSize args+28,?_,hData,hFrame,rfl,hPos,le_rfl⟩
    refine runs_cond_iff.mpr ⟨value,argsSize args+27,hCond,?_,by omega⟩
    simpa only [hZero,ite_false] using hCall

end GreedyShortcuts.ChainCoverFlow.WordCodec
