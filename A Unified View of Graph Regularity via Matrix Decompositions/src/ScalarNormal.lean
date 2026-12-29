import ScalarTrim
namespace GraphRegularity.Gate.Trim
open Machine

theorem absMag (s : Bool) (n : ℕ) : (Mag.signed s n).natAbs = n := by
  cases s <;> simp [Mag.signed]

theorem canonical (s : Bool) (n d : ℕ) (hd : 0 < d) :
    let x := mkRat (Mag.signed s n) d
    Mag.signed s (n / n.gcd d) = x.num ∧ d / n.gcd d = x.den := by
  intro x
  have e := exact_sign (Mag.signed s n) (n.gcd d)
    (by rw [absMag]; exact Nat.gcd_dvd_left _ _)
  rw [absMag] at e
  have a : Machine.signed (Mag.signed s n) (n / n.gcd d) =
      Mag.signed s (n / n.gcd d) := by
    cases s <;> cases n <;> simp [Machine.signed,Mag.signed] <;> omega
  unfold x
  rw [Rat.num_mkRat,Rat.den_mkRat,absMag,ite_eq_right hd.ne',Nat.gcd_comm d n]
  exact ⟨a.symm.trans e,by rw [ite_eq_right hd.ne']⟩

def time (w n : ℕ) := Nonzero.time n + (Reduce.time n + n+1 + (w+1+(n+n+2)) + 2)
def start (w : ℕ) (s : Bool) (a b : Tape) := State.check w s a (Nonzero.start b)
theorem run (w : ℕ) (s : Bool) (a b : Tape) (h : a.length = b.length)
    (x : ℚ) (hx : Fits w (rep x)) (e : mkRat (Mag.signed s (val a)) (val b) = x) :
    Within step (time w b.length) (start w s a b) (.done (word w x)) := by
  have t := (Nonzero.test b).lift (g := step) (.check w s a)
    (by intro i j z; simp only [step,z])
  by_cases p : 0 < val b
  · rw [decide_eq_true p] at t
    obtain ⟨u,v,lu,lv,vu,vv,z⟩ := Reduce.run a b h p
    have r := z.lift (g := step) (.gcd w s) (by intro i j k; simp only [step,k])
    have pair := canonical s (val a) (val b) p
    dsimp only at pair
    rw [e] at pair
    have y := finish w s u v x hx (by rw [vu,pair.1]) (vv.trans pair.2)
    rw [lu,lv] at y
    have full : Within step (Nonzero.time b.length + (Reduce.time b.length +
        (w+1+(b.length+b.length+1)+1)+1)) (start w s a b) (.done (word w x)) :=
      (Within.exactT t).trans (.cons rfl (r.trans (.cons rfl y)))
    exact full.mono (by unfold time; omega)
  · rw [decide_eq_false p] at t
    have u := dropT w a b h
    rw [h] at u
    rw [Nat.eq_zero_of_not_pos p,Rat.mkRat_zero] at e
    subst x
    have y := finish w false [] [true] 0 hx (by rfl) (by rfl)
    have full : Within step (Nonzero.time b.length + (b.length+1+(w+1+(0+1+1))+1))
        (start w s a b) (.done (word w 0)) :=
      (Within.exactT t).trans (.cons rfl ((Within.exactT u).trans y))
    exact full.mono (by unfold time; omega)
end GraphRegularity.Gate.Trim
