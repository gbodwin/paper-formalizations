import EpicFail.Lower

/-! Metric obstruction underlying Claim 8.3. -/
noncomputable section
open scoped ENNReal
namespace EpicFail.Short
variable {V : Type*} {E H : Edges V} {x y z u v : V} {b c : ℝ≥0∞}

def unit : Weight V := fun _ => 1

theorem one (hne : x ≠ y) : 1 ≤ dist E unit x y := by
  apply le_dist
  intro c p
  cases p with
  | nil => contradiction
  | step => exact le_add_right le_rfl

theorem two (hne : x ≠ y) (hn : s(x,y) ∉ E) : 2 ≤ dist E unit x y := by
  apply le_dist
  intro c p
  cases p with
  | nil => contradiction
  | @step _ z _ c he p =>
    have hzy : z ≠ y := by rintro rfl; contradiction
    have h := (one hzy).trans p.bound
    change (2 : ℝ≥0∞) ≤ 1 + c
    rw [show (2 : ℝ≥0∞) = 1+1 by norm_num]
    exact add_le_add le_rfl h

theorem twoH (simple : ∀ x, s(x,x) ∉ H) (hne : x ≠ y) (hn : s(x,y) ∉ H) :
    2 ≤ dist H (update E unit) x y := by
  apply le_dist
  intro c p
  cases p with
  | nil => contradiction
  | @step _ z _ c he p =>
    have hzy : z ≠ y := by rintro rfl; contradiction
    have hxz : x ≠ z := by rintro rfl; exact simple _ he
    rw [update_pair,show (2 : ℝ≥0∞) = 1+1 by norm_num]
    exact add_le_add (one hxz) ((one hzy).trans ((updated_ge E H unit z y).trans p.bound))

theorem three (simple : ∀ x, s(x,x) ∉ H) (hne : x ≠ y) (hn : s(x,y) ∉ H)
    (no : ∀ z, s(x,z) ∈ E → s(z,y) ∈ E → s(z,y) ∈ H → False) :
    3 ≤ dist H (update E unit) x y := by
  apply le_dist
  intro c p
  cases p with
  | nil => contradiction
  | @step _ z _ c he p =>
    have hzy : z ≠ y := by rintro rfl; contradiction
    have hxz : x ≠ z := by rintro rfl; exact simple _ he
    have hcost := (updated_ge E H unit z y).trans p.bound
    rw [update_pair]
    by_cases h : s(x,z) ∈ E
    · rw [show (3 : ℝ≥0∞) = 1+2 by norm_num]
      apply add_le_add (one hxz)
      by_cases hzyE : s(z,y) ∈ E
      · exact (twoH simple hzy (no z h hzyE)).trans p.bound
      · exact (two hzy hzyE).trans hcost
    · rw [show (3 : ℝ≥0∞) = 2+1 by norm_num]
      exact add_le_add (two hxz h) ((one hzy).trans hcost)

/-- If the direct edge is absent and both two-hop shortcut placements
and alternative three-step walks are ruled out, stretch three is impossible. -/
theorem four (simple : ∀ x, s(x,x) ∉ H) (hne : u ≠ v) (hn : s(u,v) ∉ H)
    (left : ∀ z, z ≠ v → s(u,z) ∈ E → s(z,v) ∉ H)
    (right : ∀ z, z ≠ u → s(z,v) ∈ E → s(u,z) ∉ H)
    (no3 : ∀ a b, a ≠ v → b ≠ u → s(u,a) ∈ E → s(a,b) ∈ E → s(b,v) ∈ E → False) :
    4 ≤ dist H (update E unit) u v := by
  apply le_dist
  intro c p
  cases p with
  | nil => contradiction
  | @step _ z _ c he p =>
    have hzv : z ≠ v := by rintro rfl; contradiction
    have hzu : z ≠ u := by rintro rfl; exact simple _ he
    rw [update_pair]
    by_cases h : s(u,z) ∈ E
    · rw [show (4 : ℝ≥0∞) = 1+3 by norm_num]
      refine add_le_add (one (Ne.symm hzu)) (le_trans (three simple hzv (left z hzv h) ?_) p.bound)
      intro b hzb hb hH
      by_cases hbu : b = u
      · subst b
        exact hn hH
      exact no3 z b hzv hbu h hzb hb
    · have hv : s(z,v) ∉ E := fun h' => right z hzu h' he
      rw [show (4 : ℝ≥0∞) = 2+2 by norm_num]
      exact add_le_add (two (Ne.symm hzu) h)
        ((two hzv hv).trans ((updated_ge E H unit z v).trans p.bound))

end EpicFail.Short
