import WFail
namespace GraphRegularity.Machine.WL
open Cost Expr Algorithmic
variable {n b k : ℕ} {A : MatrixQ n} {τ : ℚ}

def passTicks (n b κ U : ℕ) :=
  playCost n b + n^2*rowTicks n b U + (tailTicks n b U + gateTicks (tailWidth n b)) +
  n*price b 2 + (failTicks n b κ U + stepCost n b)

def slate (n k : ℕ) := n+(k+4)+listSize k (n^2)+playBits n (trials n*n)

theorem slate_room (n k : ℕ) : Room n k (slate n k) := by
  constructor <;> unfold slate <;> omega

theorem slate_ok {s : ℕ} (hs : s ≤ trials n*n) : playBits n s ≤ slate n k := by
  apply le_trans _ (Nat.le_add_left _ _)
  unfold playBits; gcongr

variable [NeZero n]
/-- A failed pass evaluates the product query once, then runs the full
word certificate learner. A successful pass returns its ordered buffer. -/
def outerWord (q : OracleQ n) (κ U : ℕ) (ha : Sized b A)
    (ht : Bits k (τ:ℝ)) (c : Room n k b) (hb : playBits n (trials n*n) ≤ b)
    (r : ℕ) (hr : r ≤ n^2) : (t s : ℕ) → (x : DistQ n) → Scores s x →
    s+t*n ≤ trials n*n →
    Bill (outer A τ q (order n) κ U r t x).1 (t*passTicks n b κ U)
  | 0,_,_,_,_ => ⟨none,0,rfl,Nat.zero_le _⟩
  | t+1,s,x,hx,h => by
    have hs : s ≤ trials n*n := by omega
    have h0 : playBits n s ≤ b := le_trans (by unfold playBits; gcongr) hb
    let p := playWord x (hx.bits (le_trans (by unfold playBits; omega) h0)) c.hn
    have hp : Sized b p.out := by rw [p.exactOut]; exact (play_bits (hx.bits le_rfl)).mono h0
    let D := wordPrefix q U c ha ht hp r hr
    have f : Sized b D.out.F := by
      rw [D.exactOut]
      exact (prefix_size ht A q p.out r).mono (c.fit hr)
    let g := passWord q U c.hn ((Nat.le_add_left 4 k).trans c.hk) ha
      (ht.mono ((Nat.le_add_right k 4).trans c.hk)) hp f
    have e : g.out = accepted A τ q (playQ x) (prefixQ A τ q (playQ x) r).F := by
      rw [g.exactOut,D.exactOut,p.exactOut]
    have bill := Nat.add_le_add (Nat.add_le_add p.within
      (D.within.trans (Nat.mul_le_mul_right _ hr))) g.within
    exact if ok : g.out then by
      let w := weightsWord c.hn hp
      refine ⟨some ⟨r,w.out,D.out⟩,p.ticks+D.ticks+g.ticks+w.ticks,?_,?_⟩
      · rw [outer,playView,ite_eq_left (e.symm.trans ok),w.exactOut,D.exactOut,p.exactOut]
      · rw [Nat.succ_mul]
        exact (Nat.add_le_add bill w.within).trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
    else by
      let a := failWord q κ U c.hn ha hp f
      have hz : Learn.Prob (pack p.out) := by
        rw [p.exactOut,play_eq]
        apply Learn.play_prob
        intro i
        obtain ⟨d,_,ed⟩ := hx i
        simp [pack,ed]
      have sa : Scores n a.out := by rw [a.exactOut]; exact fail_scores _ _ hz
      let u := stepWord hx hp sa c.hn
      have hu : Scores (s+n) u.out := by rw [u.exactOut]; exact step_scores hx sa
      let y := outerWord q κ U ha ht c hb r hr t (s+n) u.out hu (by rw [Nat.succ_mul] at h; omega)
      refine ⟨y.out,p.ticks+D.ticks+g.ticks+(a.ticks+u.ticks)+y.ticks,?_,?_⟩
      · rw [outer,playView,ite_eq_right (fun h' => ok (e.trans h')),y.exactOut,u.exactOut,
          a.exactOut,D.exactOut,p.exactOut]
        simp only [stepView]
      · rw [Nat.succ_mul,add_comm (t*_)]
        exact Nat.add_le_add (Nat.add_le_add (bill.trans (Nat.le_add_right _ _))
          (Nat.add_le_add a.within u.within)) y.within

end GraphRegularity.Machine.WL
