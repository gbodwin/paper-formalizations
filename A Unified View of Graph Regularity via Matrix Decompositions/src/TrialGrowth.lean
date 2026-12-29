import TrialLaunch
namespace GraphRegularity.Gate.Trial.Growth
open Unary
def size (p : Params) := p.1+p.2.1+p.2.2+2
def Poly (f : Params → ℕ) := ∃ d : ℕ, ∀ p, f p ≤ size p ^ d
theorem small (f : Params → ℕ) (h : ∀ p, f p ≤ size p) : Poly f :=
  ⟨1,fun p => by rw [pow_one];exact h p⟩
theorem first : Poly (fun p => p.1) := small _ (by intro p;unfold size;omega)
theorem second : Poly (fun p => p.2.1) := small _ (by intro p;unfold size;omega)
theorem third : Poly (fun p => p.2.2) := small _ (by intro p;unfold size;omega)
theorem constant (k : ℕ) : Poly (fun _ => k) := by
  refine ⟨k,fun p => (Nat.lt_two_pow_self (n:=k)).le.trans ?_⟩
  gcongr;unfold size;omega
variable {x y : Params → ℕ}
theorem mul (a : Poly x) (b : Poly y) : Poly (fun p => x p*y p) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  exact ⟨i+j,fun p => by rw [pow_add];exact Nat.mul_le_mul (h p) (g p)⟩
theorem square (a : Poly x) : Poly (fun p => x p^2) := by simpa only [pow_two] using mul a a
theorem add (a : Poly x) (b : Poly y) : Poly (fun p => x p+y p) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  refine ⟨i+j+1,fun p => ?_⟩
  have l : 1 ≤ size p := by unfold size;omega
  have u : x p ≤ size p^(i+j) := (h p).trans (by gcongr;omega)
  have v : y p ≤ size p^(i+j) := (g p).trans (by gcongr;omega)
  rw [pow_succ]
  exact (Nat.add_le_add u v).trans (by rw [←mul_two];gcongr;unfold size;omega)
theorem choice (s : Bool) (a : Poly x) (b : Poly y) :
    Poly (fun p => if s then x p else y p) := by cases s;exact b;exact a
end GraphRegularity.Gate.Trial.Growth
