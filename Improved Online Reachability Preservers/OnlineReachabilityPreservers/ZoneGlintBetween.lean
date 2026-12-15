import OnlineReachabilityPreservers.ZoneGlintMoving

/-! The two forcing inequalities suffice for every intervening pair of budgets. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
variable {r : ℝ}

theorem middle (hx : 0 ≤ x) (hy : 0 ≤ y) (small : 2*x ≤ 3*y) (large : 3*y ≤ 4*x)
    (u : Above x y z) (lo : 14017/20000 ≤ r) (hi : r ≤ 701/1000)
    (t : terms r a b) :
    online r x y ≤ a*x+b*y + z := by
  have d := mul_le_mul_of_nonneg_right t.1 (sub_nonneg.mpr large)
  have f := mul_le_mul_of_nonneg_right t.2 (sub_nonneg.mpr small)
  unfold boundary at f
  have h := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr small)
  have bound : x/12 ≤ a*x+b*y := by linarith only [d,f,h,small]
  obtain ⟨v,w,j⟩ := basic u
  have e := control hx hy u
  have m := e.trans (add_le_add_left (le_trans (min_le_right ..) (min_le_left ..)) _)
  have l := mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr large)
  unfold Cedar.upper at m
  simp only [max_le_iff] at m
  unfold online
  exact max_le (max_le (by linarith only [v,hx,bound]) (by linarith only [w,hx,bound]))
    (max_le (by linarith only [j,bound]) (by linarith only [m.2.2,d,f,l]))

theorem apply_terms (hx : 0 ≤ x) (hy : 0 ≤ y) (u : Above x y z)
    (lo : 14017/20000 ≤ r) (hi : r ≤ 701/1000) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : terms r a b) : online r x y ≤ a*x+b*y + z := by
  rcases le_total (3*y) (2*x) with sm|sm
  · apply (modest hx hy sm u lo).trans
    apply add_le_add_left
    linarith only [mul_le_mul_of_nonneg_right t.1 hy,mul_le_mul_of_nonneg_left sm ha]
  rcases le_total (3*y) (4*x) with big|big
  · exact middle hx hy sm big u lo hi t
  apply (wide hx big u hi).trans
  apply add_le_add_left
  linarith only [mul_le_mul_of_nonneg_right t.2 hx,mul_le_mul_of_nonneg_left big hb]

end
end OnlineReachabilityPreservers.FourFrontier
