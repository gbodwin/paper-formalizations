import OnlineReachabilityPreservers.ZTwinScale

/-! Each increase above the prescribed threshold needs a successful
shell. Count a shell only once, even if there are several new records. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
open Finset
open scoped Classical
variable {k t R : ℕ} {half : Bool}

def Shell (half : Bool) (k R i : ℕ) : Prop :=
  ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ 2^i < max n p ∧ max n p ≤ 2^(i+1) ∧ Works half k n p R

def wins (half : Bool) (k R t : ℕ) :=
  (range t).filter fun i => Shell half k R i

theorem step (win : Shell half k R t) :
    (wins half k R (t+1)).card = (wins half k R t).card+1 := by
  have fresh : t ∉ wins half k R t := by simp [wins]
  unfold wins at *
  rw [range_add_one,filter_insert,ite_eq_left win,card_insert_of_notMem fresh]

theorem account (half : Bool) (two : 2 ≤ k) (high : 8 ≤ R) (t : ℕ) :
    Bound half k (2^t) (2^t) (R*(2:ℝ)^(wins half k R t).card) := by
  induction t with
  | zero =>
    intro v hv q hq pv pq paths ss _
    have le : (∑ i, (paths i).length) ≤ ∑ _i : Fin q, v := by
      apply sum_le_sum
      intro i _
      rw [← List.toFinset_card_of_nodup (ss i)]
      simpa using card_le_univ (paths i).toFinset
    simp at hv hq
    have x := show v = 1 by omega
    have y := show q = 1 by omega
    simp [x,y] at le
    have rr : (8:ℝ) ≤ R := by exact_mod_cast high
    refine (Nat.cast_le.mpr le).trans ?_
    simp [x,y,wins,weight,root]
    linarith
  | succ t ih =>
    have up : (R:ℝ)*2^(wins half k R t).card ≤ (R:ℝ)*2^(wins half k R (t+1)).card := by
      gcongr
      · norm_num
      exact filter_subset_filter (Shell half k R) (range_mono (Nat.le_succ _))
    by_cases h : Shell half k R t
    · rw [step h,pow_succ,pow_succ (2:ℝ),mul_comm (2^t),show
        (R:ℝ)*(2^(wins half k R t).card*2) = 2*(R*2^(wins half k R t).card) by ring]
      exact ih.double (by positivity)
    obtain ⟨n,hn,p,hp,paths,s,r,b⟩ := maximum half k
      (show 0 < 2^(t+1) by positivity) (show 0 < 2^(t+1) by positivity)
    have top : s ≤ (R:ℝ)*2^(wins half k R t).card := by
      by_contra! lt
      have sr : (R:ℝ) ≤ s := le_trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) lt.le
      apply h
      refine ⟨n,p,r.hn,r.hp,?_,max_le hn hp,r.works two high (large r sr)⟩
      by_contra! small
      have z := ih n (le_trans (le_max_left _ _) small) p
        (le_trans (le_max_right _ _) small) r.hn r.hp paths r.ss r.ok
      rw [← r.eq] at z
      exact (not_lt_of_ge z) (mul_lt_mul_of_pos_right lt (positive r.hn r.hp))
    intro v hv q hq pv pq rows ss ok
    exact (b v hv q hq pv pq rows ss ok).trans
      (mul_le_mul_of_nonneg_right (top.trans up) (positive pv pq).le)

end OnlineReachabilityPreservers.Twin
