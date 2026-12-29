import AddrControl
namespace GraphRegularity.Gate.Addr
open Machine
variable (c : PC) (r : Bank) (e : Env) (s : Program.Code) (x y : Reg)
theorem rewindT (k n : ℕ) :
    Trace step (k+1) (.rewind c (put r x n) e s x k) (.go c (put r x (n+k)) e s) := by
  induction k generalizing n with
  | zero => exact .cons rfl (.refl _)
  | succ k ih =>
    rw [show n+(k+1) = n+1+k by omega]
    exact .cons (by simp [step,put]) (ih _)

theorem dupT (h : x ≠ y) (n j k : ℕ) :
    Trace step (n+1) (.dup c (put (put r x n) y j) e s x y k)
      (.rewind c (put (put r x 0) y (j+n)) e s x (k+n)) := by
  induction n generalizing k j with
  | zero => exact .cons (by simp [step,put,h]) (.refl _)
  | succ n ih =>
    rw [show j+(n+1) = j+1+n by omega,show k+(n+1) = k+1+n by omega]
    refine .cons ?_ (ih (j+1) (k+1))
    simp only [step,put,Function.update_self,Function.update_of_ne h]
    have w := update y x h.symm (put r x (n+1)) j n
    unfold put at w
    rw [w]
    simp

def addCost (n : ℕ) := n+1+(n+1)+1
theorem copyT (h : x ≠ y) :
    Runs (.add x y) (addCost (r x)) r e s (put r y (r y + r x)) e s := by
  intro c
  have a := dupT c r e s x y h (r x) (r y) 0
  have b := rewindT c (put r y (r y + r x)) e s x (r x) 0
  rw [update x y h r 0,zero_add] at a
  rw [zero_add,← update x y h _ (r x)] at b
  simp only [put,Function.update_eq_self] at a b
  exact .exactT (.cons rfl (a.trans b))

def loopTime (n k : ℕ) := n*(k+1)+1
theorem loopT {a : Cmd} {k : ℕ} (n : ℕ) (f : ℕ → Env) (v : ℕ → Program.Code)
    (h : ∀ j < n, Runs a k (put r x j) (f (j+1)) (v (j+1)) (put r x j) (f j) (v j)) :
    Runs (.loop x a) (loopTime n k) (put r x n) (f n) (v n) (put r x 0) (f 0) (v 0) := by
  induction n with
  | zero =>
    simp only [loopTime,zero_mul,zero_add]
    exact fun c => .one (by simp [step,put])
  | succ n ih =>
    have q := ih (fun i hi => h i (by omega))
    intro c
    rw [show loopTime (n+1) k = k+loopTime n k+1 by unfold loopTime; ring]
    exact .cons (by simp [step,put]) (((h n (by omega)) _).trans (q c))

def each (x : Reg) (a : Cmd) := Cmd.add .size x ⋉ .loop x a
def eachTime (n k : ℕ) := addCost n + loopTime n k + 1
theorem eachT {a : Cmd} {k n : ℕ} (hn : r .size = n) (hx : x ≠ .size) (hz : r x = 0)
    (f : ℕ → Env) (v : ℕ → Program.Code)
    (h : ∀ j < n, Runs a k (put r x j) (f (j+1)) (v (j+1)) (put r x j) (f j) (v j)) :
    Runs (each x a) (eachTime n k) r (f n) (v n) r (f 0) (v 0) := by
  have p := copyT r (f n) (v n) .size x hx.symm
  rw [hn,hz,zero_add] at p
  have q := loopT r x n f v h
  rw [show put r x 0 = r by rw [← hz]; exact Function.update_eq_self _ _] at q
  exact p.seq q
end GraphRegularity.Gate.Addr
