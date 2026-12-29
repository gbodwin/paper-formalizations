import RawCoverFirstSolve

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM

private def rawCount : Expr := .load (.const 2)

private def rawBuffer (stride : ℕ) : Expr :=
  .bin .add (.const 3) (.bin .mul (.const stride) rawCount)

private def nativeCoverEntryArgs : List Expr :=
  [.const 3,rawCount,rawBuffer 2,rawBuffer 3,.load (.const 0),.const 0,.const 0,
    rawBuffer 5,rawBuffer 6,rawBuffer 8,rawBuffer 9]

/-- The ordinary WordRAM entry reads the header and places the compact
workspace after the input. Its callee returns the output length at address zero. -/
def nativeCoverEntry (pipeline : ℕ) : Stmt :=
  .call 1 pipeline nativeCoverEntryArgs ;; .ret (.reg 1)

private theorem evalRawBuffer {w n d : ℕ} {st : State}
    (hCount : rawCount.eval w st = some n) (hThree : 3 < 2^w)
    (hD : d < 2^w) (hFit : 3+d*n < 2^w) :
    (rawBuffer d).eval w st = some (3+d*n) := by
  have hMul : d*n < 2^w := by omega
  simp [rawBuffer,Expr.eval,BinOp.eval,hThree,hD,hCount,hFit,hMul]

theorem nativeCoverEntryArgs_eval {w n ell : ℕ} (records : List (ℕ × ℕ))
    (hFit : nativeCoverSolverStart records.length < 2^w) :
    evalArgs w (startState [(nativeCoverInput n ell records).length] (initMem (nativeCoverInput n ell records)) 0)
      nativeCoverEntryArgs = some (nativeCoverRawArgs n records.length) := by
  let R := records.length
  let mem := initMem (nativeCoverInput n ell records)
  let st := startState [(nativeCoverInput n ell records).length] mem 0
  have hLarge : 317*R+40 < 2^w := hFit
  have hSpan : 3+9*R < 2^w := by omega
  have hZero : 0 < 2^w := by omega
  have hTwo : 2 < 2^w := by omega
  have hThree : 3 < 2^w := by omega
  have hCount : rawCount.eval w st = some R := by simp [rawCount,Expr.eval,hTwo,st,startState,mem,initMem,nativeCoverInput,R]
  have hRead : (.load (.const 0) : Expr).eval w st = some n := by
    simp [Expr.eval,st,startState,mem,initMem,nativeCoverInput]
  have hBuffers (d : ℕ) (hd : d ≤ 9) : (rawBuffer d).eval w st = some (3+d*R) :=
    evalRawBuffer hCount hThree (by omega) ((Nat.add_le_add_left (Nat.mul_le_mul_right R hd) 3).trans_lt hSpan)
  change evalArgs w st nativeCoverEntryArgs = some (nativeCoverRawArgs n R)
  simp only [nativeCoverEntryArgs,evalArgs,hCount,hRead,hBuffers 2 (by decide),hBuffers 3 (by decide),
    hBuffers 5 (by decide),hBuffers 6 (by decide),hBuffers 8 (by decide),hBuffers 9 (by decide)]
  simp [Expr.eval,hZero,hThree,nativeCoverRawArgs,nativeCoverSpace]

/-- Link the raw initialized pipeline to a literal public input and output.
The proof accounts for the public procedure call and the header arguments. -/
theorem nativeCoverEntry_runsTo {w n ell pipeline work : ℕ} {host : Program} {bits : ℕ → Bool}
    {body : Stmt} {after : State} (records : List (ℕ × ℕ)) (out : List ℕ)
    (hEntry : host.procs[0]? = some (nativeCoverEntry pipeline)) (hPipe : host.procs[pipeline]? = some body)
    (hFit : nativeCoverSolverStart records.length < 2^w)
    (hRun : Runs w host bits body
      (startState (nativeCoverRawArgs n records.length) (initMem (nativeCoverInput n ell records)) 0)
      (.returned out.length) after work)
    (hOut : ListAt after.mem 0 out) :
    RunsTo w host (nativeCoverInput n ell records) bits out (work+49) := by
  let input := nativeCoverInput n ell records
  let mem := initMem input
  let start := startState [input.length] mem 0
  let packed := {after with regs := Function.update start.regs 1 out.length}
  have hArgs := nativeCoverEntryArgs_eval (n := n) (ell := ell) records hFit
  have hCall : Runs w host bits (.call 1 pipeline nativeCoverEntryArgs) start .normal packed (work+44) := by
    refine runs_call_iff.mpr ⟨_,_,.returned out.length,after,work,hArgs,hPipe,hRun,rfl,rfl,?_⟩
    simp [nativeCoverEntryArgs,rawBuffer,rawCount,argsSize,Expr.size]
    omega
  have hRet : Runs w host bits (.ret (.reg 1)) packed (.returned out.length) packed 2 :=
    runs_ret_iff.mpr ⟨_,by simp [Expr.eval,packed],rfl,rfl,rfl⟩
  have hInvoke : Runs w host bits (nativeCoverEntry pipeline) start (.returned out.length) packed (work+47) :=
    runs_seq_iff.mpr (Or.inr ⟨packed,work+44,2,hCall,hRet,by omega⟩)
  have hLength : input.length < 2^w := by
    have h : 317*records.length+40 < 2^w := hFit
    have hLen : input.length = 3+2*records.length := by simp [input,nativeCoverInput]; omega
    omega
  let before := startState [] mem 0
  let finish := {packed with regs := Function.update before.regs 0 out.length}
  have hProgram : Runs w host bits (.call 0 0 [.const input.length]) before .normal finish (work+49) := by
    refine runs_call_iff.mpr ⟨[input.length],_,.returned out.length,packed,work+47,
      by simp [evalArgs,Expr.eval,hLength],hEntry,hInvoke,rfl,rfl,?_⟩
    simp [argsSize,Expr.size]
    omega
  obtain ⟨fuel,hExec⟩ := hProgram
  have hOutput : (List.range (finish.regs 0)).map finish.mem = out := by
    apply List.ext_getElem (by simp [finish])
    intro i hi hj
    simpa [finish,packed] using hOut i hj
  refine ⟨fuel,?_⟩
  change (match exec w host bits fuel (.call 0 0 [.const input.length]) before with
    | none => none
    | some (_,st,cost) => some ((List.range (st.regs 0)).map st.mem,cost)) = _
  rw [hExec]
  exact congrArg (fun list => some (list,work+49)) hOutput

/-- Fit the packed keys, native workspace and linked guest in a word width
computed from the actual standard input, including its ambient labels. -/
theorem nativeCoverInput_width (c n ell : ℕ) (records : List (ℕ × ℕ)) :
    let input := nativeCoverInput n ell records
    let w := wordSize (10*(c+1)) input
    let b := w-3
    w = b+3 ∧ n^2 ≤ 2^w ∧ nativeCoverSolverStart records.length ≤ 2^b ∧
      18*(13*records.length+2)^2 < 2^b ∧ c*(2*Nat.log 2 (13*records.length+2)+8) ≤ b := by
  let input := nativeCoverInput n ell records
  let X := input.length+input.foldr max 0+2
  let q := Nat.log 2 X+1
  let w := wordSize (10*(c+1)) input
  let b := w-3
  let R := records.length
  have hSize : input.length = 3+2*R := by simp [input,nativeCoverInput,R]; omega
  have hMax : n ≤ input.foldr max 0 := by
    change n ≤ max n (([ell,R]++endpointWords records).foldr max 0)
    exact Nat.le_max_left _ _
  have hXn : n < X := by dsimp only [X]; omega
  have hR : R+1 ≤ X := by dsimp only [X]; omega
  have hX : X < 2^q := Nat.lt_pow_succ_log_self (by decide) X
  have hq : 3 ≤ q := by
    have hFour : 4 ≤ X := by dsimp only [X]; omega
    have h := Nat.log_mono_right (b := 2) hFour
    change 2 ≤ Nat.log 2 X at h
    dsimp only [q]
    omega
  have hw : w = 10*(c+1)*q := rfl
  have hwLarge : 10*q ≤ w := by
    rw [hw]
    exact Nat.mul_le_mul_right q (by omega)
  have hb : w = b+3 := by dsimp only [b]; omega
  have hPad := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show q+9 ≤ b from by omega)
  have hWork : nativeCoverSolverStart R ≤ 2^b := by
    apply le_trans _ hPad
    rw [pow_add,show (2:ℕ)^9 = 512 from rfl]
    dsimp only [nativeCoverSolverStart]
    omega
  have hRad : n^2 ≤ 2^w := by
    apply (Nat.pow_le_pow_left (hXn.trans hX).le 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hRows : 13*R+2 < 16*2^q := by omega
  have hData : 18*(13*R+2)^2 < 2^b := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2*q+13 ≤ b from by omega))
    have hp := Nat.pow_lt_pow_left hRows (by decide : 2 ≠ 0)
    calc
      _ < 18*(16*2^q)^2 := Nat.mul_lt_mul_of_pos_left hp (by decide)
      _ ≤ 2^(2*q+13) := by
        rw [mul_pow,← pow_mul,pow_add,show (2:ℕ)^13 = 8192 from rfl]
        rw [Nat.mul_comm 2 q]
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          Nat.mul_le_mul_right (2^(q*2)) (by decide : 18*16^2 ≤ 8192)
  have hLog : Nat.log 2 (13*R+2) < q+4 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_add,show (2:ℕ)^4 = 16 from rfl,show 2^q*16 = 16*2^q from Nat.mul_comm _ _]
    exact hRows
  have hGuest : c*(2*Nat.log 2 (13*R+2)+8) ≤ b := by
    have hc := Nat.mul_le_mul_left c (show 2*Nat.log 2 (13*R+2)+8 ≤ 8*q by omega)
    apply hc.trans
    have hMargin : c*(8*q)+3 ≤ w := by
      rw [hw]
      nlinarith only [hq,Nat.zero_le (c*q)]
    omega
  exact ⟨hb,hRad,hWork,hData,hGuest⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
