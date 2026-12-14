import OnlineReachabilityPreservers.WindowScaleRate

/-! The cutoff may be kept throughout. From six onward the comparison
also holds against an indexed maximum excluding all sizes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Band
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k j B : ℕ}

theorem monotone {M : ℕ} (full : FullMaximum n p j B) (all : FullMaximum n p p M) :
    M ≤ B := by
  obtain ⟨rows,ss,ok,rfl⟩ := all.1
  exact full.2 rows ss (fun d _ => bridgeFree_all_of_cutoff_ge_min ok (min_le_right ..) d)

theorem lower (hn : 2 ≤ n) (hp : 0 < p) (cap : p ≤ n^2)
    (four : 4 ≤ k) (same : k ≤ 5 → j = k) (full : FullMaximum n p j B) :
    (max (n:ℝ) p)^(2/3:ℝ)*(min (n:ℝ) p)^(1/2:ℝ) ≤ 7077888*(B:ℝ) ∧
    (max (n:ℝ) p)^(slope k)*min (n:ℝ) p ≤ 7077888*(B:ℝ) := by
  obtain ⟨M,all,_,_⟩ := full_exists (by omega : 0 < n) hp p
  have mb := monotone full all
  obtain ⟨rows,_,_,rfl⟩ := all.1
  have rates := (three_lattice_rates_le_full hn hp cap rows all.2).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mb) (by norm_num))
  have L : (max (n:ℝ) p)^(2/3:ℝ)*(min (n:ℝ) p)^(1/2:ℝ) ≤ 7077888*(B:ℝ) := by
    rcases le_total (p:ℝ) n with e|e
    · rw [max_eq_left e,min_eq_right e]
      exact (le_max_left ..).trans rates
    rw [max_eq_right e,min_eq_left e,mul_comm]
    exact (le_max_left ..).trans ((le_max_right ..).trans rates)
  refine ⟨L,?_⟩
  by_cases small : k ≤ 5
  · rw [slope,min_eq_left (by omega : k ≤ 6)]
    exact moment_rate (by omega) hp four small (same small ▸ full)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have X := np.trans_le (le_max_left (n:ℝ) p)
  have Y := lt_min np pp
  have eq : slope k = 1/6 := by norm_num [slope,min_eq_right (by omega : 6 ≤ k)]
  rw [eq]
  apply le_trans _ L
  calc
    _ = (max (n:ℝ) p)^(1/6:ℝ) * (min (n:ℝ) p)^(1/2:ℝ) * (min (n:ℝ) p)^(1/2:ℝ) := by
      rw [mul_assoc,← Real.rpow_add Y,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
    _ ≤ (max (n:ℝ) p)^(1/6:ℝ) * (max (n:ℝ) p)^(1/2:ℝ) * (min (n:ℝ) p)^(1/2:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow Y.le min_le_max (by norm_num)) (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add X,show (1/6:ℝ)+1/2=2/3 by norm_num]

noncomputable def loss (k n p : ℕ) : ℝ :=
  min (halfFullLoss n p) (factor k (max (n:ℝ) p) (min (n:ℝ) p))

theorem unit (hn : 0 < n) (hp : 0 < p) (four : 4 ≤ k) : 1 ≤ loss k n p := by
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  exact le_min (le_min (Real.one_le_rpow n1 (by norm_num)) (Real.one_le_rpow p1 (by norm_num)))
    (one four (le_min n1 p1) min_le_max)

theorem indexed :
    ∃ C ≥ (1:ℝ), ∀ {n p k j B : ℕ}, 0 < n → 0 < p → 4 ≤ k → (k ≤ 5 → j = k) →
      FullMaximum n p j B → ∀ rows : Family n p, (∀ i, (rows i).Nodup) →
      HalfBridgeFree (Before rows) k → (mass rows:ℝ) ≤ C*loss k n p*(B:ℝ) := by
  obtain ⟨i,al,au,bl,bu⟩ := iteration
  obtain ⟨K,hK,online⟩ := theorem38_list_iteration.{0} i
  obtain ⟨D,hD,old⟩ := indexed_half_to_full_two_budget
  let C := max D (7077888*K)
  have hc : 7077888*K ≤ C := le_max_right ..
  refine ⟨C,hD.trans (le_max_left ..),?_⟩
  intro n p k j B hn hp four same full rows ss ok
  have dense := full.dense hn hp
  have bp : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  by_cases good : 2 ≤ n ∧ p ≤ n^2
  · obtain ⟨one,two⟩ := lower good.1 hp good.2 four same full
    have xz : max (n:ℝ) p ≤ 7077888*(B:ℝ) := by
      have h : max (n:ℝ) p ≤ (B:ℝ) := by exact_mod_cast dense
      linarith
    have est := rate four n1 p1 al au bl bu xz one two
    have input := online (Fin n) p rows ss (fun d hd => ok (hd.trans four))
    rw [Fintype.card_fin,← Nat.cast_sum] at input
    have new : (mass rows:ℝ) ≤ 7077888*K*factor k (max (n:ℝ) p) (min (n:ℝ) p)*(B:ℝ) :=
      input.trans ((mul_le_mul_of_nonneg_left est (by linarith : 0 ≤ K)).trans_eq (by ring))
    unfold loss
    rw [mul_min_of_nonneg _ _ (show 0 ≤ C by linarith),min_mul_of_nonneg _ _ bp]
    have f0 := zero_le_one.trans (Band.one four (le_min n1 p1) min_le_max)
    refine le_min ?_ (new.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc f0) bp))
    obtain ⟨M,all,d,l⟩ := full_exists hn hp p
    have mb := monotone full all
    obtain ⟨best,_,_,rfl⟩ := all.1
    have prev := old hn hp four best all.2 d l rows ss ok
    rw [← Nat.cast_sum] at prev
    have h0 : 0 ≤ halfFullLoss n p := zero_le_one.trans
      ((unit hn hp four).trans (min_le_left ..))
    have dc : D ≤ C := le_max_left ..
    apply prev.trans
    change D * halfFullLoss n p * (mass best:ℝ) ≤ _
    gcongr
  have many : 2*(n*n-n) ≤ (3:ℕ)*(3-1)*p := by
    by_cases small : n < 2
    · have h : n = 1 := by omega
      simp [h]
    have big : n^2 < p := Nat.lt_of_not_ge (fun le => good ⟨by omega,le⟩)
    rw [pow_two] at big
    omega
  have h := halfBridgeFree_mass_le_of_unbalanced_budgets rows ss ok
    (by omega) hn hp (by decide : 3 ≤ 3) (Or.inl many)
  have low : (mass rows:ℝ) ≤ 3*(B:ℝ) := by
    unfold mass
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ dense)
  exact low.trans (mul_le_mul_of_nonneg_right ((show 3 ≤ C by linarith).trans
    (le_mul_of_one_le_right (by linarith) (unit hn hp four))) bp)

end OnlineReachabilityPreservers.Comparison.Band
