import ScalarPad
namespace GraphRegularity.Gate.Trim
inductive State where
  | check (w : ℕ) (s : Bool) (a : Tape) (t : Nonzero.State)
  | gcd (w : ℕ) (s : Bool) (t : Reduce.State)
  | drop (w : ℕ) (a b : Tape)
  | emit (w : ℕ) (s seen : Bool) (a b p q : Tape)
  | endWord (s : Bool) (a b p q : Tape)
  | done (v : Word)
deriving Repr

def step : State → Option State
  | .check w s a t =>
    match Nonzero.step t with
    | some u => some (.check w s a u)
    | none => match t with
      | .done b false => some (.drop w a b)
      | .done b true => some (.gcd w s (Reduce.start a b))
      | _ => none
  | .gcd w s t =>
    match Reduce.step t with
    | some u => some (.gcd w s u)
    | none => match t with
      | .done a b => some (.emit w s false a b [] [])
      | _ => none
  | .drop w (_::a) (_::b) => some (.drop w a b)
  | .drop w [] [] => some (.emit w false false [] [true] [] [])
  | .emit (w+1) s seen a b p q =>
      some (.emit w s (seen || a.headD false) a.tail b.tail (a.headD false::p) (b.headD false::q))
  | .emit 0 s seen a b p q => some (.endWord (s && seen) a b p q)
  | .endWord s (_::a) b p q => some (.endWord s a b p q)
  | .endWord s [] (_::b) p q => some (.endWord s [] b p q)
  | .endWord s [] [] p q => some (.done ⟨s,p,q⟩)
  | _ => none

theorem dropT (w : ℕ) (a b : Tape) (e : a.length = b.length) :
    Trace step (a.length+1) (.drop w a b) (.emit w false false [] [true] [] []) := by
  induction a generalizing b with
  | nil => cases b <;> simp at e; exact .cons rfl (.refl _)
  | cons i a ih => cases b <;> simp at e; exact .cons rfl (ih _ e)
theorem endT (s : Bool) (a b p q : Tape) :
    Trace step (a.length+b.length+1) (.endWord s a b p q) (.done ⟨s,p,q⟩) := by
  induction a with
  | nil =>
    rw [List.length_nil,zero_add]
    induction b with
    | nil => exact .cons rfl (.refl _)
    | cons _ _ ih => exact .cons rfl ih
  | cons _ _ ih => rw [List.length_cons,Nat.succ_add]; exact .cons rfl ih

theorem flag (a : Tape) (z : Bool) : (z || decide (0 < val a)) =
    ((z || a.headD false) || decide (0 < val a.tail)) := by
  cases a with
  | nil => cases z <;> rfl
  | cons i a => cases i <;> cases z <;> simp [val]; exact decide_eq_decide.mpr Iff.rfl

theorem emitT (w : ℕ) (s z : Bool) (a b p q : Tape) (h : val a < 2^w) :
    Within step (w+1+(a.length+b.length+1)) (.emit w s z a b p q)
      (.done ⟨s && (z || decide (0 < val a)),(bits w (val a)).reverse ++ p,
        (bits w (val b)).reverse ++ q⟩) := by
  induction w generalizing z a b p q with
  | zero =>
    have e : val a = 0 := by rw [pow_zero] at h; omega
    rw [e,show (z || decide (0 < 0)) = z by simp,add_comm (0+1)]
    exact .cons rfl (.exactT (endT _ _ _ _ _))
  | succ w ih =>
    rw [flag]
    simp only [bits,Pad.head,Pad.tail,List.reverse_cons,List.append_assoc,List.singleton_append]
    have t := ih (z || a.headD false) a.tail b.tail (a.headD false::p) (b.headD false::q)
      (by rw [← Pad.tail]; exact Machine.half h)
    have u : Within step (w+1+(a.tail.length+b.tail.length+1)+1)
        (.emit (w+1) s z a b p q) _ := .cons rfl t
    exact u.mono (by simp only [List.length_tail]; omega)

theorem finish (w : ℕ) (s : Bool) (a b : Tape) (x : ℚ)
    (hx : Machine.Fits w (Machine.rep x)) (e : Mag.signed s (val a) = x.num) (d : val b = x.den) :
    Within step (w+1+(a.length+b.length+1)) (.emit w s false a b [] []) (.done (word w x)) := by
  have z : val a = x.num.natAbs := by rw [← e]; cases s <;> simp [Mag.signed]
  have t := emitT w s false a b [] [] (by rw [z]; exact hx.1)
  have j : (s && (false || decide (0 < val a))) = decide (x.num < 0) := by
    rw [← e]; cases s <;> simp [Mag.signed]
  rw [j,z,d,List.append_nil,List.append_nil] at t
  exact t
end GraphRegularity.Gate.Trim
