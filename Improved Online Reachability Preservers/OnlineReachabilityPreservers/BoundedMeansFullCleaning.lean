import OnlineReachabilityPreservers.BiregularBridgeFreePaths
import OnlineReachabilityPreservers.HalfGridCleaning
import OnlineReachabilityPreservers.RepeatedRegularPaths

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem dense_quarter_mean_bounds {q M C : ℕ} (positive : 0 < q)
    (dense : 8*q < M) (bounded : M ≤ C*q) :
    let w := (M+4*q-1)/(4*q)
    3 ≤ w ∧ w ≤ C ∧ M ≤ 4*w*q ∧ w*q ≤ 4*M := by
  let w := (M+4*q-1)/(4*q)
  obtain ⟨_,covers,rounded⟩ := quarterMean_ceiling positive (Nat.zero_lt_of_lt dense)
  change M ≤ (4*q)*w at covers
  change (4*q)*w ≤ M+4*q-1 at rounded
  have widthLarge : 3 ≤ w := by
    by_contra! small
    have tooFew : M ≤ 8*q :=
      (covers.trans (Nat.mul_le_mul_left (4*q) (show w≤2 by omega))).trans_eq (by ring)
    omega
  have scaled : M ≤ (4*q)*C := bounded.trans (by
    calc
      C*q ≤ (4*C)*q := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring)
  have widthBounded : w ≤ C := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (show 0<4*q by omega)).2
    rw [Nat.mul_comm (C+1) _,Nat.mul_add,Nat.mul_one]
    omega
  have fourTimes : 4*(w*q) ≤ M+4*q-1 := by
    simpa only [Nat.mul_assoc,Nat.mul_comm q w] using rounded
  exact ⟨widthLarge,widthBounded,covers.trans_eq (by ring),show w*q≤4*M by omega⟩

/-- For any fixed upper bound on the two original averages and any fixed
finite full cutoff, sufficiently large original budgets admit a distinct
simple full-free witness. It satisfies all four original-average caps and
has mass between one eighth of the original mass and the original mass. -/
theorem exists_large_budget_frozen_full_of_both_means_at_most (C cutoff : ℕ) :
    ∃ bound : ℕ, 0<bound ∧ ∀ {n p : ℕ} (paths : Fin p → List (Fin n)),
      Function.Injective paths → (∀ i, paths i≠[] ∧ (paths i).Nodup) → HalfBridgeFree (Before paths) 2 →
      bound≤n → bound≤p → n≤(∑ i, (paths i).length) → (∑ i, (paths i).length)≤C*min n p →
      let M := ∑ i, (paths i).length
      ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
        M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  classical
  let Shape := {ab : Fin (C+1) × Fin (C+1) // 0<ab.1.val ∧ 2≤ab.2.val}
  have families (s : Shape) := exists_biregular_fullFree_path_family s.val.1.val s.val.2.val cutoff s.property.2
  choose t tPos base distinct valid free length degree using families
  let cost (s : Shape) := max (s.val.2.val*t s) (max (s.val.1.val*t s) (s.val.2.val*(s.val.1.val*t s)))
  let bound := (Finset.univ.sup cost)+1
  refine ⟨bound,Nat.succ_pos _,?_⟩
  intro n p paths originalDistinct originalValid halfTwo nFit pFit dense means
  let M := ∑ i, (paths i).length
  have hn : 0<n := (Nat.succ_pos _).trans_le nFit
  have hp : 0<p := (Nat.succ_pos _).trans_le pFit
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,oneToOne,cleanValid,all,mass,upper,caps⟩ :=
      regularization_literal_half_full_all_of_low_mass paths originalDistinct originalValid halfTwo (by decide) hn hp dense low
    exact ⟨v,vFit,q,qFit,clean,oneToOne,cleanValid,all cutoff,mass,upper,caps⟩
  have maxDense : 8*max n p<M := Nat.lt_of_not_ge low
  have vertexDense : 8*n<M := (Nat.mul_le_mul_left _ (le_max_left _ _)).trans_lt maxDense
  have rowDense : 8*p<M := (Nat.mul_le_mul_left _ (le_max_right _ _)).trans_lt maxDense
  have vertexBound : M≤C*n := means.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  have rowBound : M≤C*p := means.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  let d := (M+4*n-1)/(4*n)
  let w := (M+4*p-1)/(4*p)
  obtain ⟨dLarge,dBound,dCover,dCap⟩ := dense_quarter_mean_bounds hn vertexDense vertexBound
  obtain ⟨wLarge,wBound,wCover,wCap⟩ := dense_quarter_mean_bounds hp rowDense rowBound
  change 3≤d at dLarge
  change d≤C at dBound
  change 3≤w at wLarge
  change w≤C at wBound
  let shape : Shape := ⟨(⟨d,by omega⟩,⟨w,by omega⟩),show 0<d ∧ 2≤w from ⟨by omega,by omega⟩⟩
  have fits : cost shape≤bound :=
    (Finset.le_sup (f := cost) (Finset.mem_univ shape)).trans (Nat.le_succ _)
  have blockVertices : w*t shape≤n := (le_max_left _ _).trans (fits.trans nFit)
  have blockRows : d*t shape≤p := ((le_max_left _ _).trans (le_max_right _ _)).trans (fits.trans pFit)
  have blockMass : w*(d*t shape)≤M := ((le_max_right _ _).trans (le_max_right _ _)).trans
    (fits.trans (nFit.trans dense))
  exact frozen_of_compatible_regular_path_block (base shape) (distinct shape) (valid shape) (free shape)
    (length shape) (degree shape) (Nat.mul_pos (by omega) (tPos shape)) (Nat.mul_pos (by omega) (tPos shape))
    (by omega) blockVertices blockRows blockMass dCover wCover dCap wCap

end OnlineReachabilityPreservers
