import OnlineReachabilityPreservers.ZoneGlintComparison

/-! Keep the second exponent of the online rate variable. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
variable {r : ℝ}

def online (r x y : ℝ) :=
  max (max x y) (max (3/4*x + 1/2*y) ((2-2*r)*x + r*y))

def boundary (r : ℝ) := 9/5 - 2*r

def terms (r a b : ℝ) : Prop :=
  1/4 ≤ 3*a+2*b ∧ boundary r ≤ 3*a+4*b

theorem basic (u : Above x y z) :
    x ≤ z ∧ y ≤ z ∧ 3/4*x + 1/2*y ≤ x/12 + z := by
  have m := u.1
  unfold Cedar.lower at m
  rw [max_le_iff,max_le_iff,max_le_iff] at m
  have low := m.2.1
  have top := m.1
  refine ⟨top.1,top.2,?_⟩
  rcases le_total x y with q|q
  · rw [max_eq_right q,min_eq_left q] at low
    linarith
  rw [max_eq_left q,min_eq_right q] at low
  linarith

theorem wide (hx : 0 ≤ x) (h : 4*x ≤ 3*y) (u : Above x y z)
    (hi : r ≤ 701/1000) :
    online r x y ≤ boundary r / 3*x + z := by
  have d := u.2.2.2 4 (by decide)
  rw [Box.gain_eq] at d
  norm_num at d
  have i := mul_le_mul_of_nonneg_right hi hx
  have m := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h)
  obtain ⟨v,w,j⟩ := basic u
  unfold online boundary
  simp only [max_le_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem modest (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 3*y ≤ 2*x) (u : Above x y z)
    (lo : 14017/20000 ≤ r) :
    online r x y ≤ y/8 + z := by
  have e := control hx hy u
  unfold Cedar.upper bill at e
  have m := e.trans (add_le_add_left (min_le_left ..) _)
  have t := mul_le_mul_of_nonneg_right lo (show 0 ≤ 2*x-y by linarith)
  unfold online
  rw [max_le_iff,max_le_iff,max_le_iff] at m ⊢
  exact ⟨m.1,m.2.1,by linarith only [m.2.2,t]⟩

end
end OnlineReachabilityPreservers.FourFrontier
