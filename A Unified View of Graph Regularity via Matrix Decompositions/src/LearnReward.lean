import LearnFeed
namespace GraphRegularity.Gate.LearnRun.Feed
open Machine Addr Orbit Cost
variable {n k b j : ℕ} {x p : DistQ n} {v : VecQ n}
def hlen (w : ℕ) := 5*(w+1)
def size (n w : ℕ) := n*(w+1)
def span (n w : ℕ) := hlen w + size n w
theorem span_eq (w j : ℕ) (P : ℚ) (x : DistQ n) : (Orbit.input w j P x).length = span n w := by
  rw [input_eq,List.length_append,lenH,lenX];rfl
def time (n w : ℕ) :=
  Copy.time (hlen w) + (Calc.payCost n w +
    (Copy.time (size n w)+Copy.time (span n w)+(Calc.stepCost n w+1)+1)+1)
def beginWith (n : ℕ) (h x p v : Store) := State.join n x p (.flip h [] v)
theorem run (hn : n ≤ b) (hj : j ≤ b) (hv : WL.Sized b v) (hx : WL.Scores k x)
    (hk : k ≤ b) (hp : WL.Sized b p) (hz : ∀ i, 0 ≤ p i) (ht : 4*n*j ≤ b) (P : ℚ) :
    let w := precision n b
    let h := header w n j P
    let u := Orbit.input w j P x
    let z := vcode w p
    Within step (time n w) (beginWith n h u z (vector w v))
      (.done n h (vcode w (stepQ x p (payout j v)))) := by
  intro w h u z
  let a := vcode w (payout j v)
  have t := (Copy.both h (vector w v)).lift (g:=step) (.join n u z)
    (by intro i l e;simp only [step,e])
  have l := (Calc.award hn hj hv P).lift (g:=step) (.pay h u z)
    (by intro i l e;simp only [step,e])
  have c := assemble n h u z a
  have g := (Calc.advance hx hk hp hz (WL.pay_scores v j) ht j P).lift (g:=step) (.run h)
    (by intro i l e;simp only [step,e])
  rw [show h.length = hlen w from lenH _ _ _ _] at t
  rw [show u.length = span n w from span_eq _ _ _ _,show z.length = size n w from lenX _ _] at c
  exact (Within.exactT t).trans (.cons rfl (l.trans (.cons rfl (c.trans (g.trans (.one rfl))))))
end GraphRegularity.Gate.LearnRun.Feed
