import LearnBranch
namespace GraphRegularity.Gate.LearnRun.Train
open Machine Addr Orbit Cost
inductive State where
  | next (k n : ℕ) (m h x : Store)
  | pass (k : ℕ) (s : Pass.State)
  | wipe (k n : ℕ) (m h y : Store)
  | clear (n : ℕ) (m h x : Store)
  | done (n : ℕ) (m h : Store) (out : Option Store)
def step : State → Option State
  | .next 0 n m h x => some (.clear n m h x)
  | .next (k+1) n m h x => some (.pass k (Pass.beginWith n m h x))
  | .pass k s =>
    match Pass.step s with
    | some t => some (.pass k t)
    | none => match s with
      | .done n m h true y => some (.wipe k n m h y)
      | .done n m h false x => some (.next k n m h x)
      | _ => none
  | .wipe (k+1) n m h y => some (.wipe k n m h y)
  | .wipe 0 n m h y => some (.done n m h (some y))
  | .clear n m h (_::x) => some (.clear n m h x)
  | .clear n m h [] => some (.done n m h none)
  | _ => none
theorem wipe (k n : ℕ) (m h y : Store) :
    Within step (k+1) (.wipe k n m h y) (.done n m h (some y)) := by
  induction k with
  | zero => exact .one rfl
  | succ _ ih => exact .cons rfl ih
theorem clear (n : ℕ) (m h x : Store) :
    Within step (x.length+1) (.clear n m h x) (.done n m h none) := by
  induction x with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
def time (n b k : ℕ) := k*(Pass.time n b+2)+(Feed.size n (Pass.width n b)+1+1)
theorem enough (n b k : ℕ) : k+1 ≤ time n b k := by
  unfold time
  have t : k ≤ k*(Pass.time n b+2) := Nat.le_mul_of_pos_right _ (by omega)
  omega
variable {n b d j : ℕ} {P : ℚ} {M : MatrixQ n}
theorem loop (h : WL.Budget n j d b) (hm : WL.Sized b M) (hP : Bits b (P:ℝ))
    (k s : ℕ) (x : DistQ n) (hx : WL.Scores s x) (hs : s+k*(4*n*j) ≤ d) :
    let w := Pass.width n b
    let m := mcode w M
    let a := header w n j P
    Within step (time n b k) (.next k n m a (vcode w x))
      (.done n m a ((train (order n) M P j k x).1.map (vcode w))) := by
  intro w m a
  induction k generalizing s x with
  | zero =>
    have c := clear n m a (vcode w x)
    rw [lenX] at c
    rw [time,zero_mul,zero_add]
    exact .cons rfl c
  | succ k ih =>
    have hp := (WL.play_bits (hx.bits le_rfl)).mono (WL.after h hs)
    have t := (Pass.run h.hn h.hj hm hP hx (WL.before h hs) hp h.reward).lift (g:=step)
      (.pass k) (by intro i z e;simp only [step,e])
    rw [show time n b (k+1)=Pass.time n b+(time n b k+1)+1 by unfold time;ring]
    refine .cons rfl (t.trans ?_)
    rw [train,playView]
    cases e : (testQ (order n) M P j (playQ x)).1 with
    | none =>
      exact .cons rfl ((wipe k n m a (vcode w (blendQ (playQ x) j))).mono (enough n b k))
    | some v =>
      simp only [stepView,payView]
      exact .cons rfl (ih _ _ (WL.step_scores hx (WL.pay_scores v j)) (by
        rw [Nat.succ_mul] at hs;omega))
end GraphRegularity.Gate.LearnRun.Train
