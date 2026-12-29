import WLTest
namespace GraphRegularity.Machine.WL
open Cost
variable {n b j d : ℕ} {l : Axes n} {P : ℚ} {M : MatrixQ n}

def roundTime (n b : ℕ) :=
  playCost n b + testTime n b + n*price b 5 +
    (payoutCost n (testBits n b + b) + stepCost n b)

structure Budget (n j d b : ℕ) : Prop where
  hn : n ≤ b
  hj : j ≤ b
  reward : 4*n*j ≤ b
  play : playBits n d ≤ b

theorem before {s r : ℕ} (c : Budget n j d b) (h : s+r*(4*n*j) ≤ d) : s ≤ b :=
  le_trans (by unfold playBits; omega : s ≤ playBits n d) c.play

theorem after {s r : ℕ} (c : Budget n j d b) (h : s+r*(4*n*j) ≤ d) : playBits n s ≤ b := by
  apply le_trans _ c.play
  have hs : s ≤ d := by omega
  unfold playBits; gcongr

/-- No recurrence through unbuffered functions. Each distribution is stored
by tab or distArray. Every pivot uses walkWords on precisely the supplied
axes and every integer reward is obtained by the word floor. -/
def trainWord (hl : l.Nodup) (hm : Sized b M) (hP : Bits b (P:ℝ)) (c : Budget n j d b) :
    (r s : ℕ) → (x : DistQ n) → Scores s x → s + r*(4*n*j) ≤ d →
    Bill (train l M P j r x).1 (r*roundTime n b)
  | 0,_,_,_,_ => ⟨none,0,rfl,Nat.zero_le _⟩
  | r+1,s,x,hx,h => by
    let p := playWord x (hx.bits (before c h)) c.hn
    have hp : Sized b p.out := by
      rw [p.exactOut]
      exact (play_bits (hx.bits le_rfl)).mono (after c h)
    let a := testWord hl hm c.hn c.hj hp hP
    have e : a.out = (testQ l M P j (playQ x)).1 := by rw [a.exactOut,p.exactOut]
    match ha : a.out with
    | none =>
      let z := blendWord c.hn c.hj hp
      refine ⟨some z.out,p.ticks+a.ticks+z.ticks,?_,?_⟩
      · rw [train,playView,← e,ha,z.exactOut,p.exactOut]
      · rw [Nat.succ_mul]
        have g := Nat.add_le_add (Nat.add_le_add p.within a.within) z.within
        exact g.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
    | some v =>
      have hv := test_bits hl hm c.hn c.hj hp hP (a.exactOut.symm.trans ha)
      let y := payWord (c.reward.trans (Nat.le_add_left _ _)) (hv.mono (Nat.le_add_right _ b))
      have hy : Scores (4*n*j) y.out := by rw [y.exactOut]; exact pay_scores _ _
      let u := stepWord hx hp hy c.reward
      have hu : Scores (s+4*n*j) u.out := by rw [u.exactOut]; exact step_scores hx hy
      let q := trainWord hl hm hP c r (s+4*n*j) u.out hu (by rw [Nat.succ_mul] at h; omega)
      refine ⟨q.out,p.ticks+a.ticks+(y.ticks+u.ticks)+q.ticks,?_,?_⟩
      · rw [train,playView,← e,ha,q.exactOut,u.exactOut,y.exactOut,p.exactOut]
        simp only [stepView,payView]
      · rw [Nat.succ_mul,add_comm (r*_)]
        exact Nat.add_le_add (Nat.add_le_add
          ((Nat.add_le_add p.within a.within).trans (Nat.le_add_right _ _))
          (Nat.add_le_add y.within u.within)) q.within

end GraphRegularity.Machine.WL
