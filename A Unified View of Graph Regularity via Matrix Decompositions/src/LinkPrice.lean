import LinkProgram
namespace GraphRegularity.Gate.Trial.Handoff.Price
variable {ι : Type} {s : ι → ℕ}
def Poly (s f : ι → ℕ) := ∃ d : ℕ, ∀ p, f p ≤ (s p + 2) ^ d
theorem small (f : ι → ℕ) (h : ∀ p, f p ≤ s p + 2) : Poly s f :=
  ⟨1,fun p => by rw [pow_one];exact h p⟩
theorem constant (k : ℕ) : Poly s (fun _ => k) := by
  refine ⟨k,fun p => (Nat.lt_two_pow_self (n:=k)).le.trans ?_⟩
  gcongr;omega
variable {x y z : ι → ℕ}
theorem mul (a : Poly s x) (b : Poly s y) : Poly s (fun p => x p*y p) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  exact ⟨i+j,fun p => by rw [pow_add];exact Nat.mul_le_mul (h p) (g p)⟩
theorem square (a : Poly s x) : Poly s (fun p => x p^2) := by simpa only [pow_two] using mul a a
theorem add (a : Poly s x) (b : Poly s y) : Poly s (fun p => x p+y p) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  refine ⟨i+j+1,fun p => ?_⟩
  have l : 1 ≤ s p + 2 := by omega
  have u : x p ≤ (s p+2)^(i+j) := (h p).trans (by gcongr;omega)
  have v : y p ≤ (s p+2)^(i+j) := (g p).trans (by gcongr;omega)
  rw [pow_succ]
  exact (Nat.add_le_add u v).trans (by rw [←mul_two];gcongr;omega)
theorem clog (a : Poly s x) : Poly s (fun p => Nat.clog 2 (x p)) := by
  obtain ⟨i,h⟩ := a
  exact ⟨i,fun p => (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=x p)).le).trans (h p)⟩
theorem plug {f : Unary.Params → ℕ} (g : Growth.Poly f)
    (a : Poly s x) (b : Poly s y) (c : Poly s z) : Poly s (fun p => f (x p,y p,z p)) := by
  obtain ⟨i,h⟩ := g
  obtain ⟨j,u⟩ := add (add (add a b) c) (constant 2)
  refine ⟨j*i,fun p => ?_⟩
  rw [pow_mul]
  exact (h (x p,y p,z p)).trans (Nat.pow_le_pow_left (u p) _)
open Growth in
theorem specG : Growth.Good spec :=
  plus (sizeG (plus (plus (plus goodDim (num 1)) goodDim) (num 1)) (plus goodBound goodFactor)) (num 1)
open Growth in
theorem gridG : Growth.Good gridPlan := plus (num 1) (times (times (num 2) goodDim) goodBound)
end GraphRegularity.Gate.Trial.Handoff.Price
