import OnlineReachabilityPreservers.TableOneRate

/-! The printed online pairwise bound away from an intermediate range. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.TableOne

universe u

/-- If the pair count is small, the linear term covers the first power.
At the other end, the second power covers it. -/
theorem absorb {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p)
    (region : p^2 ≤ n ∨ n^48 ≤ p^59) :
    n + n^(27/37:ℝ)*p^(20/37:ℝ) + n^(3/5:ℝ)*p^(7/10:ℝ) ≤ 2*printed n p := by
  have u : 0 ≤ n^(73/100:ℝ)*p^(54/100:ℝ) := by positivity
  have v : 0 ≤ n^(3/5:ℝ)*p^(7/10:ℝ) := by positivity
  unfold printed
  rcases hn.eq_or_lt with z|hn
  · subst n
    norm_num [Real.zero_rpow]
  rcases hp.eq_or_lt with z|hp
  · subst p
    norm_num [Real.zero_rpow]
    linarith
  rcases region with small|dense
  · have h : n^(27/37:ℝ)*p^(20/37:ℝ) ≤ n := by
      rw [show (20:ℝ)/37 = 2-2*(27/37) by norm_num, first_normalized hn hp]
      exact mul_le_of_le_one_right hn.le
        (Real.rpow_le_one (by positivity) ((div_le_one hn).mpr small) (by norm_num))
    linarith only [h,u,v]
  · have h := Real.rpow_le_rpow (by positivity) dense (show (0:ℝ) ≤ 1/370 by norm_num)
    rw [← Real.rpow_natCast_mul hn.le 48, ← Real.rpow_natCast_mul hp.le 59] at h
    push_cast at h
    have cmp : n^(27/37:ℝ)*p^(20/37:ℝ) ≤ n^(3/5:ℝ)*p^(7/10:ℝ) := by
      rw [show (27:ℝ)/37 = 3/5+48*(1/370) by norm_num,
        show (7:ℝ)/10 = 20/37+59*(1/370) by norm_num, Real.rpow_add hn,
        Real.rpow_add hp, mul_right_comm]
      exact (mul_le_mul_of_nonneg_left h (by positivity :
        0 ≤ n^(3/5:ℝ)*p^(20/37:ℝ))).trans_eq (mul_assoc _ _ _)
    linarith only [cmp,u,hn]

/-- Size assertion for the same executable graph algorithm on a specified
range of integer prefix sizes. -/
def SizeOn (R : ℕ → ℕ → Prop) : Prop :=
  ∃ K > (0:ℝ), ∀ (V : Type u) [LinearOrder V] [Fintype V] (G : Arcs V) (D : List (V × V)),
    R (Fintype.card V) D.length →
    ((sinkPreserver G D).card:ℝ) ≤ K*printed (Fintype.card V) D.length

/-- An unconditional Table 1 estimate on the two outer ranges. -/
theorem outer : SizeOn.{u} (fun n p => p^2 ≤ n ∨ n^48 ≤ p^59) := by
  obtain ⟨K,hK,h⟩ := footnote.{u}
  refine ⟨K*2, by positivity, ?_⟩
  intro V _ _ G D region
  have r : (D.length:ℝ)^2 ≤ Fintype.card V ∨ (Fintype.card V:ℝ)^48 ≤ (D.length:ℝ)^59 := by
    exact_mod_cast region
  rw [mul_assoc]
  exact ((h V G).2 D).2.2.trans
    (mul_le_mul_of_nonneg_left (absorb (Nat.cast_nonneg _) (Nat.cast_nonneg _) r) hK.le)

/-- Precisely the additional estimate needed for the printed row on
this algorithm. The equivalence includes correctness and prefix inclusion. -/
theorem remaining_iff :
    Guarantee.{u} printed ↔ SizeOn.{u} (fun n p => n < p^2 ∧ p^59 < n^48) := by
  constructor
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,fun V _ _ G D _ => ((h V G).2 D).2.2⟩
  rintro ⟨J,hJ,g⟩
  obtain ⟨K,hK,h⟩ := outer.{u}
  refine ⟨max J K, hJ.trans_le (le_max_left _ _), ?_⟩
  intro V _ _ G
  refine ⟨fun _ _ H => sinkPreserver_prefix G H, ?_⟩
  intro D
  obtain ⟨sub,correct,_⟩ := sinkPreserver_spec G D
  refine ⟨sub,correct,?_⟩
  have pos : 0 ≤ printed (Fintype.card V) D.length := by unfold printed; positivity
  by_cases t : D.length^2 ≤ Fintype.card V ∨ (Fintype.card V)^48 ≤ D.length^59
  · exact (h V G D t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pos)
  push Not at t
  exact (g V G D t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) pos)

end OnlineReachabilityPreservers.TableOne
