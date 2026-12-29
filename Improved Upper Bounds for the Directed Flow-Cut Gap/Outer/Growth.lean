import Outer.Decode
namespace Directed.Outer
open Ram

structure Data where
  n : ℕ
  e : ℕ
  C : ℕ
  B : ℕ

def length (x : Data) := x.n+x.e+x.C+x.B+1

def Poly (f : Data → ℕ) := ∃ a d : ℕ, ∀ x, f x ≤ a * length x ^ d

namespace Poly
variable {f g : Data → ℕ}
theorem num (a : ℕ) : Poly (fun _ => a) := ⟨a,0,by simp⟩
theorem one (t : ∀ x, f x ≤ length x) : Poly f := ⟨1,1,by simpa using t⟩

theorem add (u : Poly f) (v : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨a,d,p⟩ := u
  obtain ⟨b,e,q⟩ := v
  refine ⟨a+b,d+e,fun x => ?_⟩
  have h : 1 ≤ length x := Nat.succ_pos _
  rw [add_mul]
  exact Nat.add_le_add ((p x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by omega))))
    ((q x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by omega))))

theorem mul (u : Poly f) (v : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨a,d,p⟩ := u
  obtain ⟨b,e,q⟩ := v
  refine ⟨a*b,d+e,fun x => ?_⟩
  exact (Nat.mul_le_mul (p x) (q x)).trans_eq (by rw [pow_add]; ring)

theorem pow (d : ℕ) (u : Poly f) : Poly (fun x => (f x)^d) := by
  obtain ⟨a,k,p⟩ := u
  exact ⟨a^d,k*d,fun x => (Nat.pow_le_pow_left (p x) d).trans_eq (by rw [mul_pow,pow_mul])⟩

theorem order : Poly (fun x => room x.n x.e) := by
  have u : Poly Data.n := one (by intro x; unfold length; omega)
  have v : Poly Data.e := one (by intro x; unfold length; omega)
  unfold room Directed.budget
  repeat' first | exact u | exact v | apply num | apply add | apply mul

theorem prep (u : Poly f) : Poly (fun x => prepareFee (f x)) := by
  unfold prepareFee dimensionsFee layer indexFee sweep rowsMax colsMax
  repeat' first | exact u | apply num | apply add | apply mul
end Poly
end Directed.Outer
