import ScalarRun
namespace GraphRegularity.Gate
inductive Trace {S : Type} (f : S → Option S) : ℕ → S → S → Prop
  | refl (s : S) : Trace f 0 s s
  | cons {x y z : S} {n : ℕ} (h : f x = some y) (t : Trace f n y z) : Trace f (n+1) x z
namespace Trace
variable {S T : Type} {f : S → Option S} {g : T → Option T} {x y z : S} {n m : ℕ}
theorem trans (h : Trace f n x y) (k : Trace f m y z) : Trace f (n+m) x z := by
  induction h with
  | refl => simpa using k
  | cons h _ ih => rw [Nat.succ_add]; exact cons h (ih k)
theorem lift (h : Trace f n x y) (i : S → T)
    (e : ∀ a b, f a = some b → g (i a) = some (i b)) : Trace g n (i x) (i y) := by
  induction h with
  | refl => exact refl _
  | cons h _ ih => exact cons (e _ _ h) ih
def advance (f : S → Option S) (s : S) := (f s).getD s
theorem run (h : Trace f n x y) : (advance f)^[n] x = y := by
  induction h with
  | refl => rfl
  | cons h _ ih => rw [Function.iterate_succ_apply,advance,h]; exact ih
end Trace

abbrev Tape := List Bool
def val : Tape → ℕ
  | [] => 0
  | a::l => a.toNat + 2 * val l

def bits : ℕ → ℕ → Tape
  | 0,_ => []
  | w+1,x => decide (x%2=1)::bits w (x/2)

@[simp] theorem size (w x : ℕ) : (bits w x).length = w := by
  induction w generalizing x <;> simp [bits, *]
theorem exactBits {w x : ℕ} (hx : x < 2^w) : val (bits w x) = x := by
  induction w generalizing x with
  | zero => rw [pow_zero] at hx; exact (show 0 = x by omega)
  | succ w ih =>
    rw [bits,val,ih (Machine.half hx)]
    by_cases h : x%2=1 <;> simp [h] <;> omega
theorem shiftPad (l : Tape) : val (l ++ [false]) = val l := by
  induction l <;> simp [val, *]
def sumBit (a b c : Bool) := xor (xor a b) c
def high (a b c : Bool) := (a && b) || (a && c) || (b && c)
theorem adder (a b c : Bool) :
    (sumBit a b c).toNat + 2*(high a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide
end GraphRegularity.Gate
