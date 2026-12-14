import OnlineReachabilityPreservers.WalkUniform
import OnlineReachabilityPreservers.WalkExact

/-! At every cutoff from two on, one fixed retention denominator
works on a positive proportion of scales along each power sequence
in either of two closed ranges. Successful indices can differ. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetWalk
variable {x y u v ε : ℝ}

theorem weaker (le : x ≤ u) (t : ℕ) : Reaches (reduce (ray u)) t x := by
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le
    (Nat.cast_nonneg t)) (by positivity : (0:ℝ) ≤ Real.log 2)).trans (ray_reaches u t)

theorem rays (e : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∃ T : ℕ, 0 < T ∧ ∀ (half : Bool) {k t : ℕ}, 2 ≤ k → T ≤ t →
      (∀ y v : ℝ, 2/3 < y → y ≤ v → v ≤ 1 →
        (left y-ε)*t ≤ ((wins half k s 1 v t).card:ℝ)) ∧
      (∀ x u : ℝ, 1/2 < x → x ≤ u → u ≤ 1 →
        (right x-ε)*t ≤ ((wins half k s u 1 t).card:ℝ)) := by
  obtain ⟨s,ps,T,pt,f⟩ := uniform e
  refine ⟨s,ps,T,pt,?_⟩
  intro half k t two ht
  have one := (ray_schedule (le_refl (1:ℝ))).reduce_ok
  constructor
  · intro a b l m h
    refine ((f half two ht one (ray_schedule h).reduce_ok).1 a
      (ray_reaches _ _) (weaker m _)).trans ?_
    exact Nat.cast_le.mpr (count zero_lt_one (by linarith))
  intro a b l m h
  refine ((f half two ht (ray_schedule h).reduce_ok one).2 a l (m.trans h)
    (weaker m _) (ray_reaches _ _)).trans ?_
  exact Nat.cast_le.mpr (count (by linarith) zero_lt_one)

theorem density (hy : 2/3 < y) (hx : 1/2 < x) :
    ∃ s : ℕ, 0 < s ∧ ∃ T : ℕ, 0 < T ∧ ∀ (half : Bool) {k t : ℕ}, 2 ≤ k → T ≤ t →
      (∀ v : ℝ, y ≤ v → v ≤ 1 →
        (left y/2)*t ≤ ((wins half k s 1 v t).card:ℝ)) ∧
      (∀ u : ℝ, x ≤ u → u ≤ 1 →
        (right x/2)*t ≤ ((wins half k s u 1 t).card:ℝ)) := by
  have ep : 0 < min (left y/2) (right x/2) := lt_min
    (half_pos (rates.2.2.1 y hy)) (half_pos (rates.2.2.2 x hx))
  obtain ⟨s,ps,T,pt,f⟩ := rays ep
  refine ⟨s,ps,T,pt,?_⟩
  intro half k t two ht
  constructor
  · intro b lo hi
    refine le_trans ?_ ((f half two ht).1 y b hy lo hi)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [min_le_left (left y/2) (right x/2)]
  intro b lo hi
  refine le_trans ?_ ((f half two ht).2 x b hx lo hi)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [min_le_right (left y/2) (right x/2)]

end OnlineReachabilityPreservers.BudgetWalk
