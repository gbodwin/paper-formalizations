import OnlineReachabilityPreservers.WalkRay

/-! The slack and the minimum number of steps depend only on the
desired accuracy. No asymptotic constants depend on a cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetWalk
variable {ε : ℝ} {s t g : ℕ} {r : ℝ}

theorem threshold (e : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∃ T : ℕ, 0 < T ∧ ∀ t ≥ T, 10+(t:ℝ)/s ≤ ε*t := by
  obtain ⟨s,sm⟩ := exists_nat_gt (2/ε)
  obtain ⟨T,big⟩ := exists_nat_gt (20/ε)
  have sp : 0 < (s:ℝ) := lt_trans (by positivity) sm
  have tp : 0 < (T:ℝ) := lt_trans (by positivity) big
  refine ⟨s,by exact_mod_cast sp,T,by exact_mod_cast tp,?_⟩
  intro t ht
  have le : (T:ℝ) ≤ t := by exact_mod_cast ht
  have hs : 1/(s:ℝ) < ε/2 := (div_lt_iff₀ sp).mpr (by linarith [(div_lt_iff₀ e).mp sm])
  rw [div_eq_mul_one_div]
  linarith [mul_lt_mul_of_pos_left hs (tp.trans_le le), (div_lt_iff₀ e).mp big,
    mul_le_mul_of_nonneg_left le e.le]

theorem absorb (enough : 10+(t:ℝ)/s ≤ ε*t) (count : (r-1/s)*t ≤ 10+(g:ℝ)) :
    (r-ε)*t ≤ (g:ℝ) := by
  rw [div_eq_mul_one_div] at enough
  linarith

theorem uniform (e : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∃ T : ℕ, 0 < T ∧ ∀ (half : Bool) {k t : ℕ}, 2 ≤ k → T ≤ t →
      ∀ {n p : ℕ → ℕ}, Schedule n → Schedule p →
      (∀ y : ℝ, Reaches n t 1 → Reaches p t y →
        (left y-ε)*t ≤ ((hits half k s n p t).card:ℝ)) ∧
      (∀ x : ℝ, 1/2 < x → x ≤ 1 → Reaches n t x → Reaches p t 1 →
        (right x-ε)*t ≤ ((hits half k s n p t).card:ℝ)) := by
  obtain ⟨s,ps,T,pt,ready⟩ := threshold e
  refine ⟨s,ps,T,pt,?_⟩
  intro half k t two ht n p hn hp
  exact ⟨fun _ a b => absorb (ready t ht) (vertices half two ps hn hp a b),
    fun _ l h a b => absorb (ready t ht) (paths half two ps hn hp a b l h)⟩

end OnlineReachabilityPreservers.BudgetWalk
