import CompactPair
import LearnMachine
namespace GraphRegularity.Gate.Compact
open Machine Addr Cost LearnRun
variable {n b w : ℕ}
theorem fit01 {l : List ℚ} (h : ∀ x ∈ l, Fits (w+1) (rep x)) :
    ∀ x ∈ (0::1::l), Fits (w+1) (rep x) := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl|rfl|u
  · exact fits_bits (by rw [Rat.cast_zero];exact Bits.zero)
  · exact fits_bits WL.oneBit
  · exact h _ u
def choiceCost (n b j : ℕ) := charge n 5 (Choose.width n b j)+Choose.time n b j
theorem choice [NeZero n] {M : MatrixQ n} {P : ℚ} (hm : WL.Sized b M) (hP : Bits b (P:ℝ)) (j : ℕ) :
    let w := Choose.width n b j
    let f := Orbit.fields n j P
    (Trace.advance (next Choose.beginWith Choose.step))^[choiceCost n b j]
      (pair Choose.State n w (pack f) (pack (matrix M))) =
        .run (.done n (mcode w M) (header w n j P) (vcode w (chooseQ (order n) M P j).1)) := by
  intro W f
  let d := learnBits n j+b
  let K := Expr.width (adjOps n) (Pass.capacity n d)
  have h : d ≤ K := (Pass.reserve n d).trans (Nat.le_add_left _ _)
  have l : b ≤ K := (Nat.le_add_left _ _).trans h
  have c := learn_budget n j b
  have g : ∀ x ∈ f, Fits W (rep x) := by
    apply fit01 (w:=K)
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact fits_bits (WL.natBit (c.hn.trans h))
    · exact fits_bits (WL.natBit (c.hj.trans h))
    · exact fits_bits (hP.mono l)
  have a := prepare Choose.beginWith Choose.step f M g (matrix_fit M hm l)
  have z := (Within.fromRun (Choose.machine hm hP j)).lift (g:=next Choose.beginWith Choose.step)
    PairState.run (by intro i t e;simp only [next,e,Option.map_some])
  exact (a.trans z).run rfl
end GraphRegularity.Gate.Compact
