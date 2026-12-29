import Directed.RouteDual
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

variable {y : Row V → ℚ}
theorem funded (h : LP.Dual (matrix G U b) cost y) :
    Fund G U a b (flow G U y) (goal G a y) := by
  refine ⟨fun e => ?_,fun i j m => ?_,?_⟩
  · unfold flow; split; exact h.1 _; exact le_rfl
  · by_contra no
    simp [flow,no] at m
  intro d n u s e
  have q := test G U b y h (combine (fun _ => 0) d)
    (by rintro (i|i); exact le_rfl; exact n i)
  rw [split_sum] at q
  have z : price (combine (fun _ => 0) d) = fun _ => 0 := rfl
  have m : potential (combine (fun _ => 0) d) = d := rfl
  simp only [z,m,zero_mul,sum_const_zero,neg_zero,zero_add,e,toll,sub_zero,neg_mul,one_mul] at q
  have le : (∑ i, d i * supply y i) ≤ ∑ i, limit G a i * supply y i := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (h.1 _)
    unfold limit
    split
    · exact (s i (by assumption)).le
    exact u i
  unfold goal
  linarith

theorem cover (h : LP.Dual (matrix G U b) cost y) (hx : ∀ i, 0 ≤ x i)
    (capx : ∀ i, x i ≤ 4*B)
    (costx : goal G a y ≤ flux (flow G U y) (toll x)) :
    Poly.dot Emit.objective x ≤ Poly.dot (rhs G a B) y := by
  have q := test G U b y h (combine x (fun _ => 0))
    (by rintro (i|i); exact hx i; exact le_rfl)
  rw [split_sum] at q
  have z : price (combine x (fun _ => 0)) = x := rfl
  have m : potential (combine x (fun _ => 0)) = fun _ => 0 := rfl
  simp only [z,m,zero_mul,sum_const_zero,neg_zero,zero_add,delta,zero_sub,add_zero] at q
  have eq : flux (flow G U y) (fun e => -toll x e) = -flux (flow G U y) (toll x) := by
    simp only [flux,mul_neg,sum_neg_distrib]
  rw [eq] at q
  have le : (∑ i, x i*cap y i) ≤ ∑ i, 4*B*cap y i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (capx i) (h.1 _)
  rw [bill]
  simp only [Poly.dot,Emit.objective,neg_mul,one_mul,sum_neg_distrib]
  linarith
end Directed.Routes
