import OnlineReachabilityPreservers.LateIteration
import OnlineReachabilityPreservers.TableOneRate

/-! A stronger online graph bound and the estimate printed in Table 1.
These use a new restricted charge, separate from the numerical
comparison of the exponents in the footnote. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset

open TableOne Set Filter
universe u

/-- Transfer the new incidence estimate to the actual online algorithm.
Allow equality at the first exponent and any interior second exponent. -/
theorem graph {α A B : ℝ} (ha : α ∈ Ioo (7/10:ℝ) (701/1000))
    (hz : onlineCubic α = 0) (hA : A ≤ 3/4) (hB : B < α) (h0 : 0 ≤ B) :
    Guarantee.{u} (fun n p => n + n^A*p^(2-2*A) + n^(2-2*B)*p^B) := by
  obtain ⟨_, sec, _, clim, _⟩ := theorem38_exponent_limits ha hz
  obtain ⟨m,large,bk⟩ := ((eventually_gt_atTop (0:ℕ)).and (clim.eventually (Ioi_mem_nhds hB))).exists
  obtain _ | k := m
  · exact (lt_irrefl _ large).elim
  obtain ⟨C,hC,prior⟩ := ordered.{u,0} k
  have b1 : onlineSecondExponent (k+1) ≤ 1 := by linarith [(sec (k+1)).2,ha.2]
  have B1 : B ≤ 1 := by linarith [ha.2]
  refine ⟨C+2, by linarith, ?_⟩
  intro V _ _ G
  refine ⟨fun _ _ h => sinkPreserver_prefix G h, ?_⟩
  intro D
  obtain ⟨sub, correct, _⟩ := sinkPreserver_spec G D
  refine ⟨sub, correct, ?_⟩
  let H := sinkPreserver G D
  let n : ℝ := Fintype.card V
  let p : ℝ := D.length
  let F := n + n^A*p^(2-2*A) + n^(2-2*B)*p^B
  change (H.card:ℝ) ≤ (C+2)*F
  have cp : 0 ≤ C := by linarith
  have F0 : 0 ≤ F := by dsimp only [F]; positivity
  have gF : n^(2-2*B)*p^B ≤ F := le_add_of_nonneg_left (by positivity)
  have cap : (H.card:ℝ) ≤ n^2 := by
    have h := card_le_univ H
    rw [Fintype.card_prod, ← pow_two] at h
    change (H.card:ℝ) ≤ (Fintype.card V:ℝ)^2
    exact_mod_cast h
  by_cases n0 : Fintype.card V = 0
  · have z : n = 0 := by change (Fintype.card V:ℝ)=0; exact_mod_cast n0
    rw [z, zero_pow (by decide : 2 ≠ 0)] at cap
    exact cap.trans (by positivity)
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n0)
  by_cases p0 : D = []
  · have z : H = ∅ := by simp [H, sinkPreserver, liftedRun, p0]
    rw [z, Finset.card_empty, Nat.cast_zero]
    positivity
  have hp : 0 < p := Nat.cast_pos.mpr (List.length_pos_iff.mpr p0)
  rcases le_total p (n^2) with small|large
  · have nF : n ≤ F := (le_add_of_nonneg_right (by positivity :
        0 ≤ n^A*p^(2-2*A))).trans (le_add_of_nonneg_right (by positivity))
    have fF : n^A*p^(2-2*A) ≤ F :=
      (le_add_of_nonneg_left hn.le).trans (le_add_of_nonneg_right (by positivity))
    have pF := (pairs_le_mixed B1 hn.le hp small).trans gF
    have rate : onlineRate (3/4) (onlineSecondExponent (k+1)) n p ≤ F :=
      max_le nF (max_le ((first_le hA (by norm_num) hn hp).trans (max_le nF fF))
        (max_le ((mixed_term_le (le_of_lt bk) b1 hn hp).trans (max_le gF pF)) pF))
    have bound : (H.card:ℝ)+p ≤
        C*onlineRate (3/4) (onlineSecondExponent (k+1)) n p + 2*n :=
      lift_with_pairs prior G D
    linarith only [bound,hp,nF,mul_le_mul_of_nonneg_left rate cp]
  · have atCap := pairs_le_mixed B1 hn.le (sq_pos_of_pos hn) le_rfl
    have cF := atCap.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg n) large h0) (by positivity)).trans gF)
    exact cap.trans (cF.trans (le_mul_of_one_le_left F0 (by linarith)))

theorem three_quarters :
    Guarantee.{u} (fun n p => n + n^(3/4:ℝ)*p^(1/2:ℝ) + n^(3/5:ℝ)*p^(7/10:ℝ)) := by
  obtain ⟨α,⟨ha,hz⟩,_⟩ := theorem38_root
  simpa only [show (2:ℝ)-2*(3/4) = 1/2 by norm_num, show (2:ℝ)-2*(7/10) = 3/5 by norm_num]
    using graph.{u} ha hz (A := 3/4) le_rfl ha.1 (by norm_num)

end OnlineReachabilityPreservers.Late

namespace OnlineReachabilityPreservers.TableOne
universe u

/-- The online pairwise row of Table 1 for every prefix, including the
middle range left open by direct comparison with the sharp formula. -/
theorem online : Guarantee.{u} printed := by
  obtain ⟨α,⟨ha,hz⟩,_⟩ := theorem38_root
  unfold printed
  simpa only [show (2:ℝ)-2*(73/100) = 54/100 by norm_num,
    show (2:ℝ)-2*(7/10) = 3/5 by norm_num] using
      Late.graph.{u} ha hz (A := 73/100) (by norm_num) ha.1 (by norm_num)

end OnlineReachabilityPreservers.TableOne
