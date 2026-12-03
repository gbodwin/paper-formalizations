import OnlineReachabilityPreservers.CompatibleOutputPathCopies
import OnlineReachabilityPreservers.RoundedCropCaps

/-! Amplification at the exact rounded crop margin. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A positive margin after the two original lower charges yields
one-eighth retention after safe splitting of the opposite-pruned rows. -/
theorem regularization_list_frozen_half_of_positive_crop_score {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (cutoff : 3 ≤ k)
    (splitSafe : let M := ∑ i, (paths i).length
      HalfBridgeFree (Before (listRegularizedPaths (removeOppositeIntersections paths) (4*M/n) (4*M/p))) k)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (room : let M := ∑ i, (paths i).length
      (frozenLowerPeelCharge n p M : ℝ) < halfPrunedCropScore M (∑ i, (removeOppositeIntersections paths i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let r := max 8 M
  have mPos : 0<M := hn.trans_le dense
  have spare : (M-1)/r=0 := Nat.div_eq_of_lt ((Nat.sub_lt mPos (by decide)).trans_le (le_max_right 8 M))
  have fits : frozenCropChargeFits n p M (∑ i, (removeOppositeIntersections paths i).length) r := by
    unfold frozenCropChargeFits
    simpa only [spare,Nat.cast_zero,add_zero] using room
  obtain ⟨v,vFit,q,qFit,block,blockSimple,blockFree,kept,upper,caps⟩ :=
    regularization_list_frozen_half_of_integer_crop_charge paths simple free cutoff splitSafe hn hp dense long
      (le_max_left 8 M) fits
  have massPos : 0 < ∑ i, (block i).length := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at kept
    exact mPos.not_ge kept
  have active : ∃ i, 0 < (block i).length := by
    by_contra! zero
    have all : (∑ i, (block i).length) = 0 := sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (zero i))
    exact massPos.ne' all
  obtain ⟨i,nonempty⟩ := active
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp nonempty)
  obtain ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanAllowed,enough,cleanUpper,cleanCaps,_,_⟩ :=
    exists_frozen_caps_from_fitting_path_block (half := true) block blockSimple blockFree caps
      (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt i.isLt) vFit qFit massPos upper
  exact ⟨v',v'Fit,q',q'Fit,clean,cleanSimple,cleanAllowed,enough,cleanUpper,cleanCaps⟩

private theorem positive_half_five_crop_score {M K p a : ℕ} (positive : 0<M)
    (credit : M+p≤2*K) (upper : K≤M)
    (room : (124*a)*(M*p)+4*p^2 < 27*M^2+54*(M*p)) :
    (M:ℝ)/4+(a:ℝ)*p < halfPrunedCropScore M K := by
  let u : ℝ := ((M:ℝ)+p)/2
  have ordered : M+p≤K*2 := by omega
  have lower : u≤(K:ℝ) := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast ordered)
  have score := half_pruned_crop_score_ge positive lower upper
  apply lt_of_lt_of_le _ score
  have massPos : 0<(M:ℝ) := Nat.cast_pos.mpr positive
  have scale : 0<124*(M:ℝ) := by positivity
  apply (mul_lt_mul_iff_right₀ scale).mp
  have values : (124*(a:ℝ))*((M:ℝ)*(p:ℝ))+4*(p:ℝ)^2 <
      27*(M:ℝ)^2+54*((M:ℝ)*(p:ℝ)) := by exact_mod_cast room
  have penalty : 4*u^2/(31*(M:ℝ))*(124*(M:ℝ)) = 16*u^2 := by
    field_simp
    ring
  rw [mul_sub,mul_comm (124*(M:ℝ)) (4*u^2/(31*(M:ℝ))),penalty]
  dsimp only [u]
  nlinarith only [values]

/-- At half cutoff five, the last-incidence credit and the integer
path charge give this quadratic test for nonempty simple input rows. -/
theorem regularization_list_frozen_half_five_of_quadratic_crop_margin {n p : ℕ}
    (paths : Fin p → List (Fin n)) (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (fits : let M := ∑ i, (paths i).length
      let a := (M-1)/(4*p)
      124*a*(M*p)+4*p^2 < 27*M^2+54*(M*p)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let a := (M-1)/(4*p)
  let K := ∑ i, (removeOppositeIntersections paths i).length
  have simple (i) := (valid i).2
  have nonempty (i) := (valid i).1
  have counted : (univ.filter fun i : Fin p => paths i≠[]).card=p := by simp [nonempty]
  have long : p≤M := calc
    _ = ∑ _ : Fin p, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum (fun i _ => List.length_pos_iff.mpr (nonempty i))
  have credit := removeOppositeIntersections_mass_with_nonempty_paths simple free (by decide)
  rw [counted] at credit
  have upper : K≤M := sum_le_sum (fun i _ => (removeOppositeIntersections_sublist paths i).length_le)
  have paid : 4*(n*((M-1)/(4*n)))≤M := calc
    _ = ((M-1)/(4*n))*(4*n) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have realPaid : 4*((n:ℝ)*(((M-1)/(4*n):ℕ):ℝ))≤(M:ℝ) := by exact_mod_cast paid
  have exactCharge : (frozenLowerPeelCharge n p M : ℝ)≤(M:ℝ)/4+(a:ℝ)*p := by
    dsimp [frozenLowerPeelCharge]
    push_cast
    change (n:ℝ)*(((M-1)/(4*n):ℕ):ℝ)+(p:ℝ)*(a:ℝ)≤(M:ℝ)/4+(a:ℝ)*p
    linarith only [realPaid,mul_comm (p:ℝ) (a:ℝ)]
  exact regularization_list_frozen_half_of_positive_crop_score paths simple free (by decide)
    (listRegularizedPaths_halfFree_five_after_opposite_pruning paths simple free) hn hp dense long
    (exactCharge.trans_lt (positive_half_five_crop_score (hn.trans_le dense) credit upper fits))

private theorem half_five_quadratic_margin_of_linear_mean_test {M p : ℕ} (hp : 0<p)
    (large : 5*p<M) (linear : 620*((M-1)/(4*p))*p≤135*M+266*p) :
    let a := (M-1)/(4*p)
    124*a*(M*p)+4*p^2 < 27*M^2+54*(M*p) := by
  let a := (M-1)/(4*p)
  have pPos : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have lower : 5*(p:ℝ)<(M:ℝ) := by exact_mod_cast large
  have paid : 620*(a:ℝ)*(p:ℝ)≤135*(M:ℝ)+266*(p:ℝ) := by exact_mod_cast linear
  have bottom : 4*(p:ℝ)≤5*(27*(M:ℝ)+54*(p:ℝ)-124*(a:ℝ)*(p:ℝ)) := by linarith only [paid]
  have bound := mul_le_mul_of_nonneg_right bottom (Nat.cast_nonneg M : 0≤(M:ℝ))
  have pos : 0<(p:ℝ)*(4*(M:ℝ)-20*(p:ℝ)) := mul_pos pPos (by linarith only [lower])
  exact_mod_cast (show 124*(a:ℝ)*((M:ℝ)*p)+4*(p:ℝ)^2<27*(M:ℝ)^2+54*((M:ℝ)*p) from
    by nlinarith only [pos,bound])

/-- A linear test within each interval of constant rounded lower length
charge gives distinct nonempty witnesses at half cutoff five. -/
theorem regularization_literal_frozen_half_five_of_linear_crop_mean_test {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (fit : let M := ∑ i, (paths i).length
      5*p<M ∧ 620*((M-1)/(4*p))*p≤135*M+266*p) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,oneToOne,nonempty,simple,allowed,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 8)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun _ => regularization_list_frozen_half_five_of_quadratic_crop_margin paths valid free hn hp dense
        (half_five_quadratic_margin_of_linear_mean_test hp fit.1 fit.2))
  exact ⟨v,vFit,q,qFit,clean,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,retention,upper,caps⟩

end OnlineReachabilityPreservers
