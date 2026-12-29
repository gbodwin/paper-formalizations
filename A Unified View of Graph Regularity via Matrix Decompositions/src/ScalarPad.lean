import ScalarReduce
namespace GraphRegularity.Gate.Pad
inductive State where
  | init (k w n : ℕ) (a b : Tape)
  | more (k w n : ℕ) (a b : Tape)
  | third (k w n : ℕ) (a b : Tape)
  | take (w n : ℕ) (a b p q : Tape)
  | rev (w : ℕ) (p q a b : Tape)
  | done (w : ℕ) (a b : Tape)
deriving Repr

def step : State → Option State
  | .init (k+1) w n a b => some (.more k (w+1) (n+1) a b)
  | .more k w n a b => some (.third k w (n+1) a b)
  | .third k w n a b => some (.init k w (n+1) a b)
  | .init 0 w n a b => some (.take w (n+1) a b [] [])
  | .take w (n+1) a b p q => some (.take w n a.tail b.tail (a.headD false::p) (b.headD false::q))
  | .take w 0 [] [] p q => some (.rev w p q [] [])
  | .rev w (x::p) (y::q) a b => some (.rev w p q (x::a) (y::b))
  | .rev w [] [] a b => some (.done w a b)
  | _ => none

theorem head (a : Tape) : decide (val a % 2 = 1) = a.headD false := by
  cases a with
  | nil => rfl
  | cons x a => cases x <;> simp [val,Nat.add_mod]
theorem tail (a : Tape) : val a / 2 = val a.tail := by
  cases a with
  | nil => rfl
  | cons x a => rw [val,List.tail_cons]; cases x <;> simp; omega

theorem initT (k w n : ℕ) (a b : Tape) :
    Trace step (3*k+1) (.init k w n a b) (.take (w+k) (n+3*k+1) a b [] []) := by
  induction k generalizing w n with
  | zero => exact .cons rfl (.refl _)
  | succ k ih =>
    rw [show w+(k+1) = w+1+k by omega,
      show n+3*(k+1)+1 = n+1+1+1+3*k+1 by omega,show 3*(k+1)+1 = 3*k+1+1+1+1 by omega]
    exact .cons rfl (.cons rfl (.cons rfl (ih _ _)))
theorem takeT (w n : ℕ) (a b p q : Tape) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    Trace step (n+1) (.take w n a b p q)
      (.rev w ((bits n (val a)).reverse ++ p) ((bits n (val b)).reverse ++ q) [] []) := by
  induction n generalizing a b p q with
  | zero =>
    simp at ha hb
    subst a b
    exact .cons rfl (.refl _)
  | succ n ih =>
    simp only [bits,head,tail,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _ _ _ (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega))
theorem revT (w : ℕ) (p q a b : Tape) (h : p.length = q.length) :
    Trace step (p.length+1) (.rev w p q a b) (.done w (p.reverse ++ a) (q.reverse ++ b)) := by
  induction p generalizing q a b with
  | nil => cases q <;> simp at h; exact .cons rfl (.refl _)
  | cons x p ih =>
    cases q <;> simp at h
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _ _ h)

def time (w : ℕ) := 3*w+1 + (3*w+1+1) + (3*w+1+1)
theorem run (w : ℕ) (a b : Tape) (ha : a.length ≤ 3*w+1) (hb : b.length ≤ 3*w+1) :
    Trace step (time w) (.init w 0 0 a b)
      (.done w (bits (3*w+1) (val a)) (bits (3*w+1) (val b))) := by
  have x := initT w 0 0 a b
  rw [zero_add,zero_add] at x
  have y := takeT w _ a b [] [] ha hb
  simp only [List.append_nil] at y
  have z := revT w (bits (3*w+1) (val a)).reverse (bits (3*w+1) (val b)).reverse [] []
    (by simp)
  simp only [List.length_reverse,size,List.reverse_reverse,List.append_nil] at z
  exact (x.trans y).trans z
end GraphRegularity.Gate.Pad
