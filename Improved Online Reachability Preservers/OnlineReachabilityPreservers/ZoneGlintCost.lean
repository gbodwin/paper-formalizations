import OnlineReachabilityPreservers.ZoneGlintSharp

/-! One loss bound simultaneously improves the path-heavy power and keeps the previous guarantees. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
theorem path_bound (hx : 0 ≤ x) (xy : x ≤ y) (t : Above x y z) :
    Cedar.upper x y ≤ 3983/40000*y + z := by
  have s := t.1
  unfold Cedar.lower Cedar.floorLog at s
  rw [max_eq_right xy,min_eq_left xy,max_le_iff,max_le_iff,max_le_iff,min_le_iff] at s
  have d := t.2.2.1
  rw [Hazel.floorLog,min_le_iff] at d
  have f := t.2.2.2 4 (by decide)
  rw [Box.gain_eq] at f
  norm_num at f
  have u : Cedar.upper x y ≤ max y (5983/10000*x+14017/20000*y) := by
    unfold Cedar.upper
    rw [max_eq_right xy]
    exact max_le (le_max_left ..) (max_le (le_max_of_le_right (by linarith)) (le_max_right ..))
  refine u.trans ?_
  rcases s with ⟨h,j,k,w|w⟩ <;> rcases d with d|d <;>
    simp only [max_le_iff] <;> repeat' apply And.intro
  all_goals linarith


def charge (x y : ℝ) := min (bill x y) (max (x/12) (3983/40000*y))

theorem combined (hx : 0 ≤ x) (hy : 0 ≤ y) (t : Above x y z) :
    Cedar.upper x y ≤ charge x y + z := by
  rw [charge,← min_add_add_right]
  refine le_min (control hx hy t) ?_
  rcases le_total x y with xy|yx
  · exact (path_bound hx xy t).trans (add_le_add_left (le_max_right ..) _)
  have small := Elm.left hy yx
  have lo := max_le t.1 t.2.1
  unfold Elm.price at small
  have use := le_max_left (x/12) (3983/40000*y)
  linarith only [lo,small,use]

def cost (n p : ℕ) : ℝ :=
  min (Elm.cost n p) (exp (charge (log n) (log p)))

theorem unit (hn : 0 < n) (hp : 0 < p) : 1 ≤ cost n p := by
  have x0 := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have y0 := log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)
  unfold cost
  refine le_min (Elm.ranges hn hp).1 (one_le_exp_iff.mpr ?_)
  unfold charge bill
  positivity

theorem mixed (hn : 0 < n) (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : Region a b) :
    cost n p ≤ (n:ℝ)^a * (p:ℝ)^b := by
  apply min_le_of_right_le
  rw [rpow_def_of_pos (by exact_mod_cast hn : 0 < (n:ℝ)),
    rpow_def_of_pos (by exact_mod_cast hp : 0 < (p:ℝ)),← exp_add,exp_le_exp,
    mul_comm (log (n:ℝ)),mul_comm (log (p:ℝ))]
  apply min_le_of_left_le
  exact pay (log_nonneg (by exact_mod_cast hn)) (log_nonneg (by exact_mod_cast hp)) ha hb r

theorem ranges (hn : 0 < n) (hp : 0 < p) :
    cost n p ≤ Elm.cost n p ∧
    (p ≤ n → cost n p ≤ (n:ℝ)^(1/12:ℝ)) ∧
    (n ≤ p → cost n p ≤ (p:ℝ)^(3983/40000:ℝ)) := by
  refine ⟨min_le_left ..,fun e => (min_le_left ..).trans ((Elm.ranges hn hp).2.2.1 e),?_⟩
  intro e
  have x := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have y := log_le_log (by exact_mod_cast hn : 0 < (n:ℝ)) (Nat.cast_le.mpr e)
  apply min_le_of_right_le
  rw [rpow_def_of_pos (by exact_mod_cast hp : 0 < (p:ℝ)),exp_le_exp]
  apply min_le_of_right_le
  exact max_le (by linarith) (by linarith)

end
end OnlineReachabilityPreservers.FourFrontier
