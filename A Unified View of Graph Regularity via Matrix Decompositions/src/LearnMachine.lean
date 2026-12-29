import LearnChoose
import BasisPlay
namespace GraphRegularity.Gate.LearnRun.Choose
open Machine Addr Orbit Cost
variable {n b : ℕ} [NeZero n] {M : MatrixQ n} {P : ℚ}
def width (n b j : ℕ) := Pass.width n (learnBits n j+b)
def time (n b j : ℕ) :=
  let w := width n b j
  spent n w 4+(w+1+(attempt n (learnBits n j+b) j+1)+1)
theorem machine (hm : WL.Sized b M) (hP : Bits b (P:ℝ)) (j : ℕ) :
    let w := width n b j
    let m := mcode w M
    let h := header w n j P
    (Trace.advance step)^[time n b j] (beginWith n h m) =
      .done n m h (vcode w (chooseQ (order n) M P j).1) := by
  intro w m h
  let d := learnBits n j+b
  have g := learn_budget n j b
  have l : b ≤ d := Nat.le_add_left _ _
  have u := Pass.reserve n d
  have t := (Train.priceT (hP.mono (l.trans u)) n j).lift (g:=step) (.price m)
    (by intro i r e;simp only [step,e])
  have hf : Fits w (rep P) := fits_bits (hP.mono ((l.trans u).trans (Nat.le_add_left _ _)))
  have z := (Axis.Sign.read hf).lift (g:=step) (.sign n m h) (by intro i r e;simp only [step,e])
  apply Within.run _ rfl
  refine t.trans (.cons rfl ((Within.exactT z).trans ?_))
  unfold chooseQ
  split
  · rename_i e
    rw [decide_eq_false (not_not.mpr e)]
    have a : fallback n w ≤ attempt n d j := by
      unfold attempt
      dsimp only
      unfold w width d
      omega
    exact .cons rfl ((flat (g.hn.trans u) j P m).mono a)
  · rename_i e
    rw [decide_eq_true e]
    exact .cons rfl (run g (hm.mono l) (hP.mono l))

theorem certificate (hm : WL.Sized b M) (hP : Bits b (P:ℝ)) (j : ℕ) :
    let w := width n b j
    let m := mcode w M
    let h := header w n j P
    ∃ y : DistQ n, (Trace.advance step)^[time n b j] (beginWith n h m) =
        .done n m h (vcode w y) ∧ WL.Sized (chooseBits n j) y ∧
        pack y = (basisRule (explicitComplete n)).choose (pack M) P j :=
  ⟨_,machine hm hP j,choose_sized _ _ _ _,choose_basis _ _ _ _ (explicitComplete n)⟩
end GraphRegularity.Gate.LearnRun.Choose
