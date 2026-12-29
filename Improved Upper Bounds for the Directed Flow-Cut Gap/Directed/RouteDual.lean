import Directed.RouteList
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

variable (G U a b B) (y : Row V → ℚ)

def flow (e : V × V) := if e.1 ∈ U ∧ G e.1 e.2 then y (.inr (.inr (.inl e))) else 0
def cap (i : V) := y (.inl i)
def supply (i : V) := y (.inr (.inl i))
def sink := y (.inr (.inr (.inr ())))
def goal := sink y - ∑ i, limit G a i * supply y i

theorem bill :
    Poly.dot (rhs G a B) y = (∑ i, 4*B*cap y i) - goal G a y := by
  simp only [Poly.dot,Fintype.sum_sum_type,rhs,zero_mul,sum_const_zero,
    Fintype.sum_unique,neg_mul,one_mul,cap,goal,sink,supply]
  ring

theorem test (h : LP.Dual (matrix G U b) cost y) (z : Col V → ℚ) (n : ∀ j, 0 ≤ z j) :
    -(∑ i, price z i) ≤ ∑ r, (∑ j, matrix G U b r j * z j)*y r := by
  rw [← objective]
  apply le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.2 j) (n j))
  simp only [sum_mul]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem split_sum (z : Col V → ℚ) :
    ∑ r, (∑ j, matrix G U b r j * z j)*y r =
    (∑ i, price z i * cap y i) + ((∑ i, potential z i * supply y i) +
      (flux (flow G U y) (fun e => delta (potential z) e - toll (price z) e)
        + -potential z b * sink y)) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [matrix,at_atom,price,cap]
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [matrix,at_atom,potential,supply]
  rw [Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases e : i ∈ U ∧ G i j
    · simp only [matrix,e.1,e.2,and_self,↓reduceIte,sub_mul,sum_sub_distrib,at_atom,flow,delta,toll,price,potential]
      ring
    simp [matrix,e,flow]
  simp only [Fintype.sum_unique,matrix,neg_mul,sum_neg_distrib,at_atom,potential,sink]
end Directed.Routes
