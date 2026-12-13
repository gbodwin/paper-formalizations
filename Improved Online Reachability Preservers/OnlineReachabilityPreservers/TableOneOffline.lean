import OnlineReachabilityPreservers.TableOneOuter
import OnlineReachabilityPreservers.ConsequenceOnline
import OnlineReachabilityPreservers.OfflineSharp

/-! The two checks in Table 1 have different proofs and different status. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.TableOne

open Finset

universe u

/-- Compare the exact offline rate with the displayed Table 1 rate up to n² demands. -/
theorem compare_offline {n p : ℝ} (hn : 0 < n) (hp : 0 < p) (small : p ≤ n^2) :
    Comparison.sharp n p ≤ 2*printed n p := by
  have lead := first_le (show (73/100:ℝ) ≤ 3/4 by norm_num) (by norm_num) hn hp
  rw [show (2:ℝ)-2*(3/4)=1/2 by norm_num, show (2:ℝ)-2*(73/100)=54/100 by norm_num] at lead
  have s := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)
  have lo : 7/10 ≤ 1/Real.sqrt 2 := by
    rw [le_div_iff₀ s]
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hi : 1/Real.sqrt 2 ≤ 1 := by
    rw [div_le_iff₀ s, one_mul]
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) s.le).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have pBound := pairs_le_mixed (show (7/10:ℝ) ≤ 1 by norm_num) hn.le hp small
  have mix := (mixed_term_le lo hi hn hp).trans (max_le le_rfl pBound)
  rw [Comparison.vertexPower, show (2:ℝ)-2*(7/10)=3/5 by norm_num] at mix
  have upper := lead.trans (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left hn.le))
  have a : 0 ≤ n^(73/100:ℝ)*p^(54/100:ℝ) := by positivity
  have b : 0 ≤ n^(3/5:ℝ)*p^(7/10:ℝ) := by positivity
  unfold Comparison.sharp printed
  linarith only [upper,mix,a,b]

/-- The edge cap covers repeated demands past n². -/
theorem from_sharp {V : Type u} [Fintype V] {K : ℝ} (hK : 0 < K)
    (H : Arcs V) (D : List (V × V))
    (size : (H.card:ℝ) ≤ K*Comparison.sharp (Fintype.card V) D.length) :
    (H.card:ℝ) ≤ (2*K+1)*printed (Fintype.card V) D.length := by
  let n : ℝ := Fintype.card V
  let p : ℝ := D.length
  change (H.card:ℝ) ≤ K*Comparison.sharp n p at size
  change (H.card:ℝ) ≤ (2*K+1)*printed n p
  have pos : 0 ≤ printed n p := by unfold printed; positivity
  have cap : (H.card:ℝ) ≤ n^2 := by
    have h := card_le_univ H
    rw [Fintype.card_prod, ← pow_two] at h
    unfold n
    exact_mod_cast h
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hp : 0 ≤ p := Nat.cast_nonneg _
  rcases hn.eq_or_lt with z|hn
  · rw [← z, zero_pow (by decide : 2 ≠ 0)] at cap
    exact cap.trans (by positivity)
  rcases hp.eq_or_lt with z|hp
  · rw [← z] at size ⊢
    have hh : (0:ℝ) < 1/Real.sqrt 2 := by positivity
    simp only [Comparison.sharp, printed, Real.zero_rpow hh.ne',
      Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), Real.zero_rpow (by norm_num : (54/100:ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (7/10:ℝ) ≠ 0), mul_zero, add_zero] at size ⊢
    exact size.trans (mul_le_mul_of_nonneg_right (by linarith) hn.le)
  rcases le_total p (n^2) with small|large
  · have h := mul_le_mul_of_nonneg_left (compare_offline hn hp small) hK.le
    linarith only [size,h,pos]
  have h := pairs_le_mixed (show (7/10:ℝ) ≤ 1 by norm_num) hn.le (sq_pos_of_pos hn) le_rfl
  rw [show (2:ℝ)-2*(7/10)=3/5 by norm_num] at h
  have r := h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sq_nonneg n) large (by norm_num : (0:ℝ) ≤ 7/10)) (by positivity))
  have f : n^2 ≤ printed n p := r.trans (le_add_of_nonneg_left (by positivity))
  exact cap.trans (f.trans (le_mul_of_one_le_left pos (by linarith)))

/-- The offline check in the table holds for every graph and request list. -/
theorem offline :
    ∃ K > (0:ℝ), ∀ (V : Type u) [LinearOrder V] [Fintype V] (G : Arcs V) (D : List (V × V)),
      let H := offlinePreserver G D
      H ⊆ G ∧ Preserves G H D ∧ (H.card:ℝ) ≤ K*printed (Fintype.card V) D.length := by
  obtain ⟨K,hK,h⟩ := theorem4_sharp.{u}
  refine ⟨2*K+1, by positivity, ?_⟩
  intro V _ _ G D
  obtain ⟨sub,corr,bound⟩ := h V G D
  exact ⟨sub,corr,from_sharp hK _ D bound⟩

/-- If no uniform online constant works for the algorithm, then at each
scale a violation in the intermediate range forces a cutoff-four barrier
at no larger combined budget. -/
theorem obstruction (failure : ¬ Guarantee.{u} printed) (a : ℕ) (C : ℝ) :
    ∃ (V : Type u) (_ : LinearOrder V) (_ : Fintype V) (G : Arcs V) (D : List (V × V)),
      Fintype.card V < D.length^2 ∧ D.length^59 < (Fintype.card V)^48 ∧
      C*printed (Fintype.card V) D.length < ((sinkPreserver G D).card:ℝ) ∧
      Comparison.Separator.Barrier 4 a (Fintype.card V+D.length) := by
  obtain ⟨K,hK,h⟩ := Comparison.online_dichotomy.{u}
  let L := 10*((a : ℝ)+3)*K+2
  have k0 := zero_lt_one.trans_le hK
  have l0 : 0 < L := by unfold L; positivity
  have bad := mt remaining_iff.{u}.mpr failure
  unfold SizeOn at bad
  push Not at bad
  obtain ⟨V,v,f,G,D,⟨r,s⟩,large⟩ := bad (max C (2*L+1)) (lt_max_of_lt_right (by positivity))
  have pos : 0 ≤ printed (Fintype.card V) D.length := by unfold printed; positivity
  refine ⟨V,v,f,G,D,r,s,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_max_left _ _) pos) large,?_⟩
  rcases ((h V G).2 D a).2.2 with size|barrier
  · have lim := from_sharp l0 (sinkPreserver G D) D size
    exact False.elim (large.not_ge (lim.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pos)))
  exact barrier

end OnlineReachabilityPreservers.TableOne
