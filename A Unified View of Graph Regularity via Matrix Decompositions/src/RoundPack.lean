import RoundTrace
namespace GraphRegularity.Gate.Emit
inductive State where
  | column (w x : ℕ) (d : Bool) (buf out : Store)
  | divide (w x q : ℕ) (odd d : Bool) (buf out : Store)
  | rewind (buf out : Store)
  | done (out : Store)
deriving Repr

def step : State → Option State
  | .column (w+1) x d buf out => some (.divide w x 0 false d buf out)
  | .divide w (x+1) q false d buf out => some (.divide w x q true d buf out)
  | .divide w (x+1) q true d buf out => some (.divide w x (q+1) false d buf out)
  | .divide w 0 q b d buf out => some (.column w q false (.inr (b,d)::buf) out)
  | .column 0 0 _ buf out => some (.rewind buf out)
  | .rewind (v::buf) out => some (.rewind buf (v::out))
  | .rewind [] out => some (.done out)
  | _ => none

theorem divide (w x q : ℕ) (d : Bool) (buf out : Store) :
    Trace step (x+1) (.divide w x q false d buf out)
      (.column w (q+x/2) false (.inr (decide (x%2=1),d)::buf) out) := by
  induction x using Nat.twoStepInduction generalizing q with
  | zero => exact .cons rfl (.refl _)
  | one => exact .cons rfl (.cons rfl (.refl _))
  | more x ih _ =>
    rw [show q+(x+2)/2=q+1+x/2 by omega,show (x+2)%2=x%2 by omega]
    exact .cons rfl (.cons rfl (ih _))

theorem rewind (buf out : Store) :
    Trace step (buf.length+1) (.rewind buf out) (.done (buf.reverse ++ out)) := by
  induction buf generalizing out with
  | nil => exact .cons rfl (.refl _)
  | cons v buf ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)

theorem columns (w x : ℕ) (d : Bool) (buf out : Store) (h : x < 2^w) :
    Within step (w*(x+2)+1) (.column w x d buf out)
      (.rewind ((digits w x d.toNat).reverse ++ buf) out) := by
  induction w generalizing x d buf with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : x = 0 := by omega
    rw [zero_mul]; exact .one rfl
  | succ w ih =>
    have a := divide w x 0 d buf out
    rw [zero_add] at a
    have b := ih (x/2) false (.inr (decide (x%2=1),d)::buf) (Machine.half h)
    have c := (Within.exactT a).trans b
    have e : d.toNat / 2 = 0 := by cases d <;> rfl
    have f : decide (d.toNat % 2 = 1) = d := by cases d <;> rfl
    rw [digits,e,f,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine (Within.cons (f := step) (y := .divide w x 0 false d buf out) (x := State.column (w+1) x d buf out) rfl c).mono ?_
    rw [Nat.succ_mul]
    have t := Nat.mul_le_mul_left w (show x/2+2 ≤ x+2 by omega)
    omega

def put (w x : ℕ) (b : Bool) (out : Store) := State.column w x true []
  (.inl (!b && !(x == 0))::out)
def value (b : Bool) (x : ℕ) : ℚ := if b then x else -(x:ℚ)
theorem recordEq (w x : ℕ) (b : Bool) :
    record w (value b x) = digits w x 1 ++ [.inl (!b && !(x == 0))] := by
  cases b <;> simp [record,value]
  cases x <;> simp

theorem write (w x : ℕ) (b : Bool) (out : Store) (h : x ≤ w) :
    Within step (w*(w+2)+1+(w+1)) (put w x b out)
      (.done (record w (value b x) ++ out)) := by
  let u : Store := .inl (!b && !(x == 0))::out
  have t := columns w x true [] u (h.trans_lt Nat.lt_two_pow_self)
  rw [List.append_nil] at t
  have r := rewind (digits w x true.toNat).reverse u
  rw [List.reverse_reverse,List.length_reverse,digits_length] at r
  rw [recordEq,List.append_assoc,List.singleton_append]
  exact (t.trans (.exactT r)).mono (by gcongr)
end GraphRegularity.Gate.Emit
