import OnlineReachabilityPreservers.RoundedCropCaps

/-! The last-incidence credit and integer peeling cover mean row lengths up to sixteen. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Count the original nonempty rows and charge the integer lower cap
using the full original path budget. -/
def frozenNonemptyRowPeelFits (M p occupied : ℕ) : Prop :=
  M≤12*occupied ∨
    (12*occupied≤M ∧ 12*(2*p*((M-1)/(4*p))-occupied)≤5*M)

/-- Either the nonempty-row mass credit or the integer path peeling
bound pays for the original caps and retention `M/288`. -/
theorem frozen_crop_charge_fits_of_nonempty_row_credit {n p M K occupied : ℕ}
    (positive : 0<M) (budget : frozenNonemptyRowPeelFits M p occupied)
    (credit : M+occupied≤2*K) (upper : K≤M) : frozenCropChargeFits n p M K 288 := by
  let P := frozenLowerPeelCharge n p M
  have mPos : (0:ℝ)<M := Nat.cast_pos.mpr positive
  have divisor : 0<31*(M:ℝ) := by positivity
  have peelOne (q : ℕ) : (q:ℝ)*(((M-1)/(4*q):ℕ):ℝ)≤(M:ℝ)/4 := by
    have paid : 4*(q*((M-1)/(4*q)))≤M := calc
      _ = ((M-1)/(4*q))*(4*q) := by ring
      _ ≤ M-1 := Nat.div_mul_le_self _ _
      _ ≤ M := Nat.sub_le _ _
    have real : 4*((q:ℝ)*(((M-1)/(4*q):ℕ):ℝ))≤(M:ℝ) := by exact_mod_cast paid
    linarith only [real]
  have peelEq : (P:ℝ)=(n:ℝ)*(((M-1)/(4*n):ℕ):ℝ)+(p:ℝ)*(((M-1)/(4*p):ℕ):ℝ) := by
    simp only [P,frozenLowerPeelCharge,Nat.cast_add,Nat.cast_mul]
  have margin : (M:ℝ)/288+(P:ℝ)≤halfPrunedCropScore M K := by
    rcases budget with short | ⟨enoughRows,integerFee⟩
    · have retained : 13*M≤24*K := by omega
      have score := half_pruned_crop_score_of_large_mass positive retained upper
      rw [peelEq]
      linarith only [peelOne n,peelOne p,score]
    · let U : ℝ := ((M:ℝ)+occupied)/2
      have count : (M:ℝ)+(occupied:ℝ)≤2*(K:ℝ) := by exact_mod_cast credit
      have uLower : U≤(K:ℝ) := by dsimp only [U]; linarith only [count]
      have countBound : (occupied:ℝ)≤(M:ℝ)/12 := by
        have real : 12*(occupied:ℝ)≤(M:ℝ) := by exact_mod_cast enoughRows
        linarith only [real]
      have uUpper : U≤(13/24)*(M:ℝ) := by dsimp only [U]; linarith only [countBound]
      have u0 : 0≤U := by dsimp only [U]; positivity
      have loss : 4*U^2/(31*(M:ℝ))≤(169/4464)*(M:ℝ) := by
        apply (div_le_iff₀ divisor).mpr
        have squares := mul_nonneg (sub_nonneg.mpr uUpper)
          (show 0≤(13/24)*(M:ℝ)+U by positivity)
        nlinarith only [squares]
      let weight := (M-1)/(4*p)
      have share : 2*p*weight≤(2*p*weight-occupied)+occupied := by omega
      have scaled : 12*(2*p*weight)≤5*M+12*occupied := by
        have total := Nat.mul_le_mul_left 12 share
        rw [Nat.mul_add] at total
        exact total.trans (Nat.add_le_add_right integerFee _)
      have real : 12*(2*(p:ℝ)*(weight:ℝ))≤5*(M:ℝ)+12*(occupied:ℝ) := by exact_mod_cast scaled
      have pathFee : (p:ℝ)*(((M-1)/(4*p):ℕ):ℝ)≤(occupied:ℝ)/2+(5/24)*(M:ℝ) := by
        change (p:ℝ)*(weight:ℝ)≤(occupied:ℝ)/2+(5/24)*(M:ℝ)
        linarith only [real]
      rw [peelEq]
      calc
        _ ≤ U-4*U^2/(31*(M:ℝ)) := by
          dsimp only [U] at loss ⊢
          linarith only [loss,peelOne n,pathFee,mPos.le]
        _ ≤ halfPrunedCropScore M K := half_pruned_crop_score_ge positive uLower upper
  have target : (((M-1)/288:ℕ):ℝ)<(M:ℝ)/288 := by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<288)).mpr
    exact_mod_cast (show ((M-1)/288)*288<M from (Nat.div_mul_le_self _ _).trans_lt (by omega))
  change (P:ℝ)+(((M-1)/288:ℕ):ℝ)<halfPrunedCropScore M K
  linarith only [margin,target]

/-- Mean length at most sixteen pays the charge when all original rows
are nonempty. -/
theorem frozenNonemptyRowPeelFits_of_mean_length_at_most_sixteen {M p : ℕ}
    (hp : 0<p) (mean : M≤16*p) : frozenNonemptyRowPeelFits M p p := by
  by_cases short : M≤12*p
  · exact Or.inl short
  have length : (M-1)/(4*p)≤3 := by
    apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<4*p)).mpr (by omega : M-1<4*(4*p))
  refine Or.inr ⟨by omega,?_⟩
  have product := Nat.mul_le_mul_left (2*p) length
  omega

/-- The integer charge also covers mean lengths between seventeen and
twenty when all original rows are nonempty. -/
theorem frozenNonemptyRowPeelFits_of_mean_length_seventeen_to_twenty {M p : ℕ}
    (hp : 0<p) (lower : 17*p≤M) (upper : M≤20*p) : frozenNonemptyRowPeelFits M p p := by
  have length : (M-1)/(4*p)≤4 := by
    apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<4*p)).mpr (by omega : M-1<5*(4*p))
  refine Or.inr ⟨by omega,?_⟩
  have product := Nat.mul_le_mul_left (2*p) length
  omega

/-- With the nonempty-row pruning credit, mean length at most sixteen
suffices for the integer crop charge at retention `M/288`. -/
theorem frozen_crop_charge_fits_of_mean_length_at_most_sixteen {n p M K : ℕ}
    (hp : 0<p) (positive : 0<M) (mean : M≤16*p) (credit : M+p≤2*K) (upper : K≤M) :
    frozenCropChargeFits n p M K 288 :=
  frozen_crop_charge_fits_of_nonempty_row_credit positive
    (frozenNonemptyRowPeelFits_of_mean_length_at_most_sixteen hp mean) credit upper

/-- Apply the original caps using the count of nonempty original rows
and the budget of all original row labels. -/
theorem regularization_list_frozen_half_of_nonempty_row_peel {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (cutoff : 3≤k) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (budget : frozenNonemptyRowPeelFits (∑ i, (paths i).length) p (univ.filter fun i => paths i≠[]).card)
    (safe : let M := ∑ i, (paths i).length
      HalfBridgeFree (Before (listRegularizedPaths (removeOppositeIntersections paths) (4*M/n) (4*M/p))) k) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  have upper : (∑ i, (removeOppositeIntersections paths i).length)≤∑ i, (paths i).length :=
    sum_le_sum (fun i _ => (removeOppositeIntersections_sublist paths i).length_le)
  have credit := removeOppositeIntersections_mass_with_nonempty_paths simple free cutoff
  exact regularization_list_frozen_half_of_integer_crop_charge paths simple free cutoff safe
    hn hp dense long (by decide) (frozen_crop_charge_fits_of_nonempty_row_credit (hn.trans_le dense) budget credit upper)

/-- For simple nonempty rows of mean length at most sixteen, an
admissible split of the opposite-pruned rows suffices for both original
budgets and all four original-average caps. -/
theorem regularization_list_frozen_half_of_mean_length_at_most_sixteen {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (cutoff : 3≤k) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (mean : (∑ i, (paths i).length)≤16*p)
    (splitSafe : let M := ∑ i, (paths i).length
      HalfBridgeFree (Before (listRegularizedPaths (removeOppositeIntersections paths) (4*M/n) (4*M/p))) k) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  have simple (i : Fin p) := (valid i).2
  have long : p≤M := calc
    _ = ∑ _ : Fin p, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum (fun i _ => List.length_pos_iff.mpr (valid i).1)
  have nonempty (i : Fin p) := (valid i).1
  have counted : (univ.filter fun i : Fin p => paths i≠[]).card=p := by simp [nonempty]
  apply regularization_list_frozen_half_of_nonempty_row_peel paths simple free cutoff hn hp dense long _ splitSafe
  rw [counted]
  exact frozenNonemptyRowPeelFits_of_mean_length_at_most_sixteen hp mean

/-- At cutoff five the opposite-pruned splits are admissible for all
simple nonempty input of mean length at most sixteen. -/
theorem regularization_list_frozen_half_five_of_mean_length_at_most_sixteen {n p : ℕ}
    (paths : Fin p → List (Fin n)) (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (mean : (∑ i, (paths i).length)≤16*p) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_half_of_mean_length_at_most_sixteen paths valid free (by decide) hn hp dense mean
    (listRegularizedPaths_halfFree_five_after_opposite_pruning paths (fun i => (valid i).2) free)

/-- The mean-length bound also gives a distinct nonempty witness for
distinct nonempty simple input at half cutoff five. -/
theorem regularization_literal_frozen_half_five_of_mean_length_at_most_sixteen {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (mean : (∑ i, (paths i).length)≤16*p) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,oneToOne,nonempty,simple,allowed,retention,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 288)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun _ => regularization_list_frozen_half_five_of_mean_length_at_most_sixteen paths valid free hn hp dense mean)
  exact ⟨v,vFit,q,qFit,clean,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,retention,upper,caps⟩

/-- The half-five charge permits empty original row labels. The starting
length cap uses the full original row budget. -/
theorem regularization_list_frozen_half_five_of_nonempty_row_peel {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (budget : frozenNonemptyRowPeelFits (∑ i, (paths i).length) p (univ.filter fun i => paths i≠[]).card) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_half_of_nonempty_row_peel paths simple free (by decide) hn hp dense long budget
    (listRegularizedPaths_halfFree_five_after_opposite_pruning paths simple free)

/-- With mean length between seventeen and twenty, distinct nonempty
simple input also has a distinct nonempty original-average witness. -/
theorem regularization_literal_frozen_half_five_of_mean_length_seventeen_to_twenty {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length)
    (lower : 17*p≤∑ i, (paths i).length) (upper : (∑ i, (paths i).length)≤20*p) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  have nonempty (i : Fin p) := (valid i).1
  have counted : (univ.filter fun i : Fin p => paths i≠[]).card=p := by simp [nonempty]
  have budget : frozenNonemptyRowPeelFits (∑ i, (paths i).length) p (univ.filter fun i => paths i≠[]).card := by
    rw [counted]
    exact frozenNonemptyRowPeelFits_of_mean_length_seventeen_to_twenty hp lower upper
  obtain ⟨v,vFit,q,qFit,clean,oneToOne,nonempty',simple,allowed,retention,upper',caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 5) (retention := 288)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_nonempty_row_peel paths (fun i => (valid i).2)
        free hn hp dense long budget)
  exact ⟨v,vFit,q,qFit,clean,oneToOne,fun i => ⟨nonempty' i,simple i⟩,allowed,retention,upper',caps⟩

end OnlineReachabilityPreservers
