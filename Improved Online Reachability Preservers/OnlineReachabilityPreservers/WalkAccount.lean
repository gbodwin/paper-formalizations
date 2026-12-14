import OnlineReachabilityPreservers.WalkStep

/-! Count the scales that supply one common witness across the
rectangle. Neither budget has to be nondecreasing. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetWalk
open Real Finset
open scoped Classical
variable {k s : ℕ} {n p : ℕ → ℕ} {half : Bool}

noncomputable def hits (half : Bool) (k s : ℕ) (n p : ℕ → ℕ) (t : ℕ) :=
  (range t).filter fun i => Box half k s (n (i+1)) (p (i+1))

theorem more {t : ℕ} (ok : Box half k s (n (t+1)) (p (t+1))) :
    (hits half k s n p (t+1)).card = (hits half k s n p t).card + 1 := by
  have fresh : t ∉ hits half k s n p t := by simp [hits]
  unfold hits at *
  rw [range_add_one,filter_insert,ite_eq_left ok,card_insert_of_notMem fresh]

theorem account (two : 2 ≤ k) (ps : 0 < s) (hn : Schedule n) (hp : Schedule p)
    (t : ℕ) (paths : Fin (p t) → List (Fin (n t))) (ss : ∀ i, (paths i).Nodup)
    (ok : localOrderAdmissible half k paths) (pos : 0 < ∑ i, (paths i).length) :
    log (∑ i, (paths i).length : ℕ) ≤
      (3+(t:ℝ)*(1+1/(s:ℝ))+(hits half k s n p t).card)*log 2 := by
  induction t with
  | zero =>
    have high : (∑ i, (paths i).length) ≤ ∑ _i : Fin (p 0), n 0 := by
      apply sum_le_sum
      intro i _
      rw [← List.toFinset_card_of_nodup (ss i)]
      simpa using card_le_univ (paths i).toFinset
    simp [hn.start,hp.start] at high
    rw [show (∑ i, (paths i).length) = 1 by omega,Nat.cast_one,log_one]
    positivity
  | succ t ih =>
    let M := ∑ i, (paths i).length
    by_cases thin : M ≤ 8*max (n (t+1)) (p (t+1))
    · have h := linear pos (thin.trans (Nat.mul_le_mul_left _ (max_le (hn.cap _) (hp.cap _))))
      apply h.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have extra : (0:ℝ) ≤ ((t+1:ℕ):ℝ)*(1/s) := by positivity
      linarith [Nat.cast_nonneg (α:=ℝ) (hits half k s n p (t+1)).card]
    obtain ⟨prev,nd,legal,top,d,_⟩ := localOrderExtremal_isDense (n t) (p t)
      k half (hn.pos t) (hp.pos t)
    have b := (hn.pos t).trans_le d
    have prior := ih prev nd legal b
    rw [Nat.cast_succ]
    by_cases good : Box half k s (n (t+1)) (p (t+1))
    · have high := scaled_rectangle_mass_bound (by decide : 0 < 2) (by decide : 0 < 2)
        top (hn.step _) (hp.step _) paths ss ok
      rw [more good,Nat.cast_succ]
      linarith only [fast pos b high,prior,show (0:ℝ) ≤ 1/s*log 2 by positivity]
    have mono : (hits half k s n p t).card ≤ (hits half k s n p (t+1)).card :=
      card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have small : 4*s*M ≤ (4*s+2)*2*∑ i, (prev i).length := by
      by_contra! high
      exact good (growth two (hn.pos _) (hp.pos _) (hn.step _) (hp.step _)
        top paths ss ok (le_of_not_ge thin) high.le)
    have extra := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr mono)
      (by positivity : (0:ℝ) ≤ log 2)
    linarith only [slow ps pos b small,prior,extra]

end OnlineReachabilityPreservers.BudgetWalk
