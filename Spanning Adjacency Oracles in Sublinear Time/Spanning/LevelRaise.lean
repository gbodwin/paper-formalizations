import Spanning.LevelLimb

namespace Spanning.Levels.Limb
variable {b x y : ℕ}

def raiseWord (b x : ℕ) : ℕ → Memory.CPU.Task (List ℕ)
| 0 => ⟨[1],3⟩
| d+1 =>
  let q := raiseWord b x d
  let r := scale b x 0 q.val
  ⟨r.val,q.steps+r.steps+10⟩

def powCost (d : ℕ) := 7*d*d+20*d+3

theorem raise_ok (hb : 1 < b) (hx : x < b) (d : ℕ) :
    let q := raiseWord b x d
    Valid b q.val ∧ value b q.val = x^d ∧ q.val.length = d+1 ∧ q.steps = powCost d := by
  induction d with
  | zero => simp [raiseWord,Valid,value,powCost,hb]
  | succ d ih =>
    obtain ⟨v,h,l,s⟩ := ih
    obtain ⟨a,c,e,t⟩ := scale_ok hx (Nat.zero_lt_of_lt hb) v
    refine ⟨a,?_,e.trans (congrArg Nat.succ l),?_⟩
    · rw [raiseWord]; simpa only [h,add_zero,pow_succ] using c
    · simp only [raiseWord,s,t,l,powCost]
      ring

def powerTimes (b x y d : ℕ) : Memory.CPU.Task (List ℕ) :=
  let q := raiseWord b x d
  let r := scale b y 0 q.val
  ⟨r.val,q.steps+r.steps+10⟩

theorem power_times (hb : 1 < b) (hx : x < b) (hy : y < b) (d : ℕ) :
    let q := powerTimes b x y d
    Valid b q.val ∧ value b q.val = x^d*y ∧ q.val.length = d+2 ∧
      q.steps = powCost (d+1) := by
  obtain ⟨v,h,l,s⟩ := raise_ok hb hx d
  obtain ⟨a,c,e,t⟩ := scale_ok hy (Nat.zero_lt_of_lt hb) v
  refine ⟨a,?_,e.trans (congrArg Nat.succ l),?_⟩
  · simpa only [powerTimes,h,add_zero] using c
  · simp only [powerTimes,s,t,l,powCost]
    ring

end Spanning.Levels.Limb
