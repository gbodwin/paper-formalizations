import OnlineReachabilityPreservers.WidePathHeavyComplete
import OnlineReachabilityPreservers.LocalOfflineBound

/-! Use Theorem 43 through twice the vertex budget. The score for
descent in the path count is mass to the seventh divided by p². -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Above
open Finset
local notation "Before" => SourceAudit.BeforeIn

theorem diagonal {n p : ℝ} (hp : 1 ≤ p) (fit : p ≤ n) :
    offlineRate (1/Real.sqrt 2) n p ≤ n^(353/350:ℝ) * p^(2/7:ℝ) := by
  have hn := hp.trans fit
  have n0 := zero_le_one.trans hn
  have p0 := zero_le_one.trans hp
  have root : 247/350 ≤ 1/Real.sqrt 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have bound {x y : ℝ} (t : 2/7 ≤ y) (u : x+y-2/7 ≤ 353/350) :
      n^x*p^y ≤ n^(353/350:ℝ)*p^(2/7:ℝ) := calc
    _ = n^x*(p^(y-2/7)*p^(2/7:ℝ)) := by
      rw [← Real.rpow_add (by linarith : 0<p),sub_add_cancel]
    _ ≤ n^x*(n^(y-2/7)*p^(2/7:ℝ)) := by
      gcongr
    _ ≤ _ := by
      rw [← mul_assoc,← Real.rpow_add (by linarith : 0<n)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)
  have base : n ≤ n^(353/350:ℝ)*p^(2/7:ℝ) := calc
    _ = n^(1:ℝ)*1 := by simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
      (Real.one_le_rpow hp (by norm_num)) zero_le_one (by positivity)
  exact max_le base (max_le (bound (by norm_num) (by norm_num))
    (max_le (bound (by linarith) (by linarith)) (fit.trans base)))

theorem base_score :
    ∃ C : ℕ, ∀ {s n p k : ℕ}, 4 ≤ k → n ≤ 2^(400*s+401) →
      0 < p → p ≤ 2*n → ∀ rows : Rows n p, Valid k rows →
      mass rows ^ 7 ≤ 2^(C+2824*s)*p^2 := by
  obtain ⟨B,hB,estimate⟩ := theorem43_list_limit.{0}
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (B^7) (by norm_num : (1:ℝ)<2)
  refine ⟨c+3000,?_⟩
  intro s n p k four upper hp fit rows valid
  have root : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have est := estimate (Fin n) p rows valid.1 (fun _ h => valid.2 (h.trans four))
  rw [Fintype.card_fin] at est
  let N : ℝ := 2^(400*s+402:ℕ)
  have big : 2*n ≤ 2^(400*s+402) := by rw [pow_succ' 2 (400*s+401)];omega
  have bound : (n:ℝ) ≤ N := by unfold N; exact_mod_cast (show n ≤ 2^(400*s+402) by omega)
  have large : (p:ℝ) ≤ N := by unfold N; exact_mod_cast fit.trans big
  have r := offlineRate_mono (by positivity : 0 ≤ 1/Real.sqrt 2)
    (one_div_le_one_div_of_le (by norm_num) root |>.trans (by norm_num))
    (Nat.cast_nonneg n) (Nat.cast_nonneg p) bound (le_refl _)
  have e := r.trans (diagonal (by exact_mod_cast hp) large)
  have top : (mass rows:ℝ) ≤ N^(353/350:ℝ)*(p:ℝ)^(2/7:ℝ)*B := by
    simpa [mass] using est.trans (mul_le_mul_of_nonneg_right e (by linarith))
  have grow : (N^(353/350:ℝ))^7 ≤ (2:ℝ)^(3000+2824*s) := by
    have np : 0 ≤ N := by unfold N; positivity
    rw [← Real.rpow_mul_natCast np]
    unfold N
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast (2:ℝ) (3000+2824*s)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have sq : ((p:ℝ)^(2/7:ℝ))^7 = (p:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    norm_num
  have pow := pow_le_pow_left₀ (Nat.cast_nonneg _) top 7
  rw [mul_pow,mul_pow,sq] at pow
  have fin := pow.trans (mul_le_mul (mul_le_mul_of_nonneg_right grow (sq_nonneg _)) hc.le
    (pow_nonneg (by linarith : 0 ≤ B) _) (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)))
  rw [mul_comm _ ((2:ℝ)^c),← mul_assoc,← pow_add,← add_assoc] at fin
  exact_mod_cast fin

end OnlineReachabilityPreservers.Above
