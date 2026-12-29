import WordRAM.Logic
import Mathlib.Data.Nat.Log

/-! The binary-integer bit counts used in the pinned flow header. -/
namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM

private def logTest : Expr := .bin .lt (.const 1) (.reg 0)

private def halveAndCount : Stmt :=
  .seq (.assign 0 (.bin .div (.reg 0) (.const 2)))
    (.assign 1 (.bin .add (.reg 1) (.const 1)))

private def countHalvings : Stmt := .loop logTest halveAndCount

/-- Register zero is the unsigned value. Return its binary logarithm,
with the same convention as the solver encoding at zero. -/
def log2Word : Stmt :=
  .seq (.assign 1 (.const 0)) (.seq countHalvings (.ret (.reg 1)))

private theorem countHalvings_runs {w : ℕ} {p : Program} {bits : ℕ → Bool}
    (hTwo : 2 < 2^w) (n : ℕ) {acc : ℕ} {start : State}
    (hN : n < 2^w) (hAcc : acc+Nat.log 2 n < 2^w)
    (hn : start.regs 0 = n) (ha : start.regs 1 = acc) :
    ∃ finish, Runs w p bits countHalvings start .normal finish (13*Nat.log 2 n+4) ∧
      finish.regs 1 = acc+Nat.log 2 n ∧ finish.mem = start.mem ∧ finish.pos = start.pos := by
  have hOne : 1 < 2^w := by omega
  induction n using Nat.strong_induction_on generalizing start acc with
  | h n ih =>
    by_cases hSmall : n < 2
    · have hLog : Nat.log 2 n = 0 := Nat.log_of_lt hSmall
      refine ⟨start,?_,by simpa only [hLog,Nat.add_zero] using ha,rfl,rfl⟩
      unfold countHalvings
      apply runs_loop_iff.mpr
      refine Or.inl ⟨?_,rfl,rfl,?_⟩
      · simp [logTest,Expr.eval,BinOp.eval,hn,hOne,show ¬ 1 < n by omega]
      · simp [hLog,logTest,Expr.size]
    · have hLarge : 1 < n := by omega
      have hHalf : n/2 < n := Nat.div_lt_self (by omega) (by decide)
      have hHalfWord : n/2 < 2^w := hHalf.trans hN
      have hLog : 0 < Nat.log 2 n := Nat.log_pos (by decide) (by omega)
      have hDiv : Nat.log 2 (n/2)+1 = Nat.log 2 n := by
        rw [Nat.log_div_base]; omega
      have hNextFit : (acc+1)+Nat.log 2 (n/2) < 2^w := by omega
      have hStepFit : acc+1 < 2^w := by omega
      let half := {start with regs := Function.update start.regs 0 (n/2)}
      let next := {half with regs := Function.update half.regs 1 (acc+1)}
      have hDivide : Runs w p bits (.assign 0 (.bin .div (.reg 0) (.const 2)))
          start .normal half 4 :=
        runs_assign_iff.mpr ⟨n/2,by simp [Expr.eval,BinOp.eval,hn,hTwo,hHalfWord],rfl,rfl,rfl⟩
      have hIncrement : Runs w p bits (.assign 1 (.bin .add (.reg 1) (.const 1)))
          half .normal next 4 :=
        runs_assign_iff.mpr ⟨acc+1,by simp [half,Expr.eval,BinOp.eval,ha,hOne,hStepFit],rfl,rfl,rfl⟩
      have hStep : Runs w p bits halveAndCount start .normal next 9 :=
        runs_seq_iff.mpr (Or.inr ⟨half,4,4,hDivide,hIncrement,rfl⟩)
      obtain ⟨finish,hRest,hReg,hMem,hPosition⟩ := ih (n/2) hHalf hHalfWord hNextFit
        (start := next) (by simp [next,half]) (by simp [next])
      refine ⟨finish,?_,by omega,hMem,hPosition⟩
      unfold countHalvings at hRest ⊢
      apply runs_loop_iff.mpr
      refine Or.inr (Or.inr ⟨1,next,9,13*Nat.log 2 (n/2)+4,?_,by decide,hStep,hRest,?_⟩)
      · simp [logTest,Expr.eval,BinOp.eval,hn,hOne,hLarge]
      · simp only [logTest,Expr.size]
        omega

/-- Exact instruction-level count, with memory and random position
unchanged. Input registers besides zero can have any original values. -/
theorem log2Word_runs {w : ℕ} {p : Program} {bits : ℕ → Bool} {start : State} {n : ℕ}
    (hTwo : 2 < 2^w) (hn : start.regs 0 = n) (hFit : n < 2^w) :
    ∃ finish, Runs w p bits log2Word start (.returned (Nat.log 2 n)) finish (13*Nat.log 2 n+10) ∧
      finish.mem = start.mem ∧ finish.pos = start.pos := by
  let ready := {start with regs := Function.update start.regs 1 0}
  have hInit : Runs w p bits (.assign 1 (.const 0)) start .normal ready 2 :=
    runs_assign_iff.mpr ⟨0,by simp [Expr.eval],rfl,rfl,rfl⟩
  have hLogFit : 0+Nat.log 2 n < 2^w := by
    simp only [Nat.zero_add]
    exact (Nat.log_le_self 2 n).trans_lt hFit
  obtain ⟨finish,hLoop,hReg,hMem,hPos⟩ := countHalvings_runs (p := p) (bits := bits) hTwo n
    (start := ready) hFit hLogFit (by simp [ready,hn]) (by simp [ready])
  have hRet : Runs w p bits (.ret (.reg 1)) finish (.returned (Nat.log 2 n)) finish 2 :=
    runs_ret_iff.mpr ⟨Nat.log 2 n,by simpa [Expr.eval] using hReg,rfl,rfl,rfl⟩
  have hLast : Runs w p bits (.seq countHalvings (.ret (.reg 1))) ready
      (.returned (Nat.log 2 n)) finish (13*Nat.log 2 n+7) :=
    runs_seq_iff.mpr (Or.inr ⟨finish,_,_,hLoop,hRet,by omega⟩)
  exact ⟨finish,runs_seq_iff.mpr (Or.inr ⟨ready,_,_,hInit,hLast,by omega⟩),hMem,hPos⟩

end GreedyShortcuts.ChainCoverFlow.WordCodec
