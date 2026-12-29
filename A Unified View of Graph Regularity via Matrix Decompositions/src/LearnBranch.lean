import LearnPrelude
namespace GraphRegularity.Gate.LearnRun.Pass
open Machine Addr Orbit Cost
variable {n j b k : ℕ} {x : DistQ n} {M : MatrixQ n} {P : ℚ}
def accept (n w : ℕ) :=
  bill n w false+(Feed.span n w+1+Feed.size n w+Feed.span n w+1)+1
def reject (n w : ℕ) := Feed.span n w+1+(Feed.time n w+1)+1
def time (n b : ℕ) := price n b+(accept n (width n b)+reject n (width n b))
def finish (w j : ℕ) (P : ℚ) (x : DistQ n) (m : Store) : Option (VecQ n) → State
  | none => .done n m (header w n j P) true (vcode w (blendQ (playQ x) j))
  | some v => .done n m (header w n j P) false (vcode w (stepQ x (playQ x) (payout j v)))
theorem accepted (hn : n ≤ b) (hj : j ≤ b) (hp : WL.Sized b (playQ x)) (hP : Bits b (P:ℝ))
    (m : Store) :
    let w := width n b
    Within step (accept n w) (reached w j P x m none) (finish w j P x m none) := by
  intro w
  let h := header w n j P
  let u := Orbit.input w j P x
  let p := vcode w (playQ x)
  let q := Orbit.input w j P (playQ x)
  have l := reserve n b
  have c := (applyT (hn.trans l) (hj.trans l) (hp.mono l) (hP.mono l)
    (e:=⟨q,[],[]⟩) rfl false []).lift (g:=step) (.blend m h u p)
      (by intro i y e;simp only [step,e])
  have z := cleanT n m h u p q (vcode w (blendQ (playQ x) j))
  rw [show q.length=Feed.span n w from Feed.span_eq _ _ _ _,
    show p.length=Feed.size n w from lenX _ _,show u.length=Feed.span n w from Feed.span_eq _ _ _ _] at z
  simp only [store,List.append_nil] at c
  exact .cons rfl (c.trans (.cons rfl z))
theorem rejected (hn : n ≤ b) (hj : j ≤ b) (hx : WL.Scores k x)
    (hk : k ≤ b) (hp : WL.Sized b (playQ x)) (ht : 4*n*j ≤ b) {v : VecQ n}
    (hv : WL.Sized (WL.testBits n b) v) (P : ℚ) (m : Store) :
    let w := width n b
    Within step (reject n w) (reached w j P x m (some v)) (finish w j P x m (some v)) := by
  intro w
  have l := reserve n b
  have u : WL.testBits n b ≤ capacity n b :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have c := (Feed.run (hn.trans l) (hj.trans l) (hv.mono u) hx (hk.trans l)
    (hp.mono l) (played hx) (ht.trans l) P).lift (g:=step) (.feed m)
      (by intro i y e;simp only [step,e])
  have z := eraseT n m (header w n j P) (Orbit.input w j P x) (vcode w (playQ x))
    (vector w v) (Orbit.input w j P (playQ x))
  rw [Feed.span_eq] at z
  exact .cons rfl (z.trans (c.trans (.one rfl)))
theorem run (hn : n ≤ b) (hj : j ≤ b) (hm : WL.Sized b M) (hP : Bits b (P:ℝ))
    (hx : WL.Scores k x) (hk : k ≤ b) (hp : WL.Sized b (playQ x)) (ht : 4*n*j ≤ b) :
    let w := width n b
    let m := mcode w M
    Within step (time n b) (beginWith n m (header w n j P) (vcode w x))
      (finish w j P x m (testQ (order n) M P j (playQ x)).1) := by
  intro w m
  apply (inspect hn hj hm hP hx hk hp).trans
  cases e : (testQ (order n) M P j (playQ x)).1 with
  | none => exact (accepted hn hj hp hP m).mono (Nat.le_add_right _ _)
  | some v =>
    have u := WL.test_bits ord_nodup hm hn hj hp hP e
    exact (rejected hn hj hx hk hp ht u P m).mono (Nat.le_add_left _ _)
end GraphRegularity.Gate.LearnRun.Pass
