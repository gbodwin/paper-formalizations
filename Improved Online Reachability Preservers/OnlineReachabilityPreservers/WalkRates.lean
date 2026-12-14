import OnlineReachabilityPreservers.WalkPowers

/-! Uniform finite counts, with explicit dependence on the final budget
ratio. The two exponents coincide at equal budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetWalk
open Real
variable {k s t : ℕ} {n p : ℕ → ℕ} {x y : ℝ}

def Reaches (u : ℕ → ℕ) (t : ℕ) (x : ℝ) : Prop :=
  x*t*log 2 ≤ log (u t)+2*log 2

noncomputable def left (y : ℝ) := y/2-1/3

noncomputable def right (x : ℝ) := (2*x-1)^2/(4*x+2)

theorem rates :
    left 1 = 1/6 ∧ right 1 = 1/6 ∧
    (∀ y, 2/3 < y → 0 < left y) ∧ (∀ x, 1/2 < x → 0 < right x) := by
  refine ⟨by norm_num [left],by norm_num [right],?_,?_⟩
  · intro y hy
    unfold left
    linarith
  intro x hx
  exact div_pos (pow_pos (by linarith) _) (by linarith)

theorem vertices (half : Bool) (two : 2 ≤ k) (ps : 0 < s) (hn : Schedule n) (hp : Schedule p)
    (vx : Reaches n t 1) (py : Reaches p t y) :
    (left y-1/s)*t ≤ 10+((hits half k s n p t).card:ℝ) := by
  unfold left
  linarith only [first half two ps hn hp vx py]

theorem paths (half : Bool) (two : 2 ≤ k) (ps : 0 < s) (hn : Schedule n) (hp : Schedule p)
    (vx : Reaches n t x) (py : Reaches p t 1) (lo : 1/2 < x) (hi : x ≤ 1) :
    (right x-1/s)*t ≤ 10+((hits half k s n p t).card:ℝ) := by
  by_cases z : t = 0
  · simp only [z,Nat.cast_zero,mul_zero]
    positivity
  have tpos : 0 < (t:ℝ) := by positivity
  have xp : 0 < x := by linarith
  have a := smooth half two ps hn hp vx py (mul_le_mul_of_nonneg_right hi tpos.le)
    (by nlinarith)
  have e : (2*(x*t)-1*t)^2/(4*(x*t)+2*(1*t)) = right x*t := by
    unfold right
    field_simp
  rw [e] at a
  linarith

end OnlineReachabilityPreservers.BudgetWalk
