import OnlineReachabilityPreservers.HalfSixArrivalTriangleCover
import OnlineReachabilityPreservers.HalfSixDenseCoverLimits
import OnlineReachabilityPreservers.FrozenRoundedWidthTrimming

/-! Original-average caps using interval erasures and the actual rounded trim charge. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Charge only actual deleted incidences and the rounded caps at the
starting budgets. The requested retention can be any paid factor. -/
def HalfSixIntervalCoverPaysWidthCharge {n p : ℕ} (paths : Fin p → List (Fin n))
    (deleted : Finset (Fin p×Fin n)) (retention : ℕ) : Prop :=
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := (pieceIncidences pruned univ ∩ deleted).card
  (retention+2)*M+2*retention*quadraticWidthTrimCharge n p M (K-C)≤2*retention*(K-C)
/-- The interval cover supplies admissible widths and counts actual deletions. -/
theorem halfSixIntervalCover_erased_widths {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (D L : ℕ) :
    let pruned := removeOppositeIntersections paths
    let C := (pieceIncidences pruned univ ∩ deleted).card
    let kept := erasePieceIncidences pruned deleted
    (∀ i, (kept i).Nodup) ∧ HalfBridgeFree (Before (listRegularizedPaths kept D L)) 6 ∧
      (∑ i, (kept i).length)+C=(∑ i, (pruned i).length) ∧ (∑ i, (kept i).length)≤∑ i, (paths i).length := by
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := (pieceIncidences pruned univ ∩ deleted).card
  let kept := erasePieceIncidences pruned deleted
  have prunedSimple (i : Fin p) : (pruned i).Nodup := (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have toPruned (i : Fin p) : (kept i).Sublist (pruned i) := erasePieceIncidences_sublist pruned deleted i
  have sub (i : Fin p) : (kept i).Sublist (paths i) := (toPruned i).trans (removeOppositeIntersections_sublist paths i)
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree : HalfBridgeFree (Before kept) 6 := localOrderAdmissible_of_sublist (half := true) simple sub free
  have unique {a b x y} (different : a≠b) (xa : x∈kept a) (xb : x∈kept b) (ya : y∈kept a) (yb : y∈kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((toPruned a).subset xa) ((toPruned b).subset xb) ((toPruned a).subset ya) ((toPruned b).subset yb)
  have safe := (halfSixIntervalTriangleIncidenceCover_iff_erase pruned prunedSimple deleted).mp cover
  have widths := listRegularizedPaths_halfFree_six_of_triangle_intervals keptSimple keptFree
    (fun {_ _ _ _} => unique) safe D L
  have mass : (∑ i, (kept i).length)+C=K := erasePieceIncidences_mass_add_loss prunedSimple univ deleted
  exact ⟨keptSimple,widths,mass,sum_le_sum (fun i _ => (sub i).length_le)⟩

/-- An interval-sensitive cover with sufficient mass for the actual
trim bounds and frozen peeling gives the indexed original-average caps. -/
theorem regularization_list_frozen_half_six_of_interval_cover_width_charge {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : HalfSixIntervalCoverPaysWidthCharge paths deleted retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := (pieceIncidences pruned univ ∩ deleted).card
  let kept := erasePieceIncidences pruned deleted
  obtain ⟨keptSimple,widths,mass,upper⟩ :=
    halfSixIntervalCover_erased_widths paths simple free deleted cover (4*M/n) (4*M/p)
  change (∑ i, (kept i).length)+C=K at mass
  have retained : (∑ i, (kept i).length)=K-C := by omega
  refine regularization_list_frozen_after_quadratic_width_trim_of_charge (half := true) (k := 6)
    kept keptSimple widths hn hp dense long (by simp) (by simp) upper ?_
  dsimp only
  rw [retained]
  exact charge

/-- The same certificate transfers to distinct nonempty input and output
whenever the retention factor is at least eight. -/
theorem regularization_literal_frozen_half_six_of_interval_cover_width_charge {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (factor : 8≤retention)
    (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : HalfSixIntervalCoverPaysWidthCharge paths deleted retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := retention)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense factor
      (fun long => regularization_list_frozen_half_six_of_interval_cover_width_charge paths (fun i => (valid i).2)
        free hn hp dense long deleted cover charge)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,lower,upper,caps⟩

/-- Charge each removed label at the largest integer weight below its
original lower cap, in addition to the exact rounded-width trim bounds. -/
def HalfSixIntervalCoverPaysRoundedPeel {n p : ℕ} (paths : Fin p → List (Fin n))
    (deleted : Finset (Fin p×Fin n)) (retention : ℕ) : Prop :=
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := (pieceIncidences pruned univ ∩ deleted).card
  M+retention*(quadraticWidthTrimCharge n p M (K-C)+frozenLowerPeelCharge n p M)≤retention*(K-C)

/-- An interval-sensitive cover with sufficient mass for the actual
trim bounds and integer peeling gives the indexed original-average caps. -/
theorem regularization_list_frozen_half_six_of_interval_cover_rounded_peel {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : HalfSixIntervalCoverPaysRoundedPeel paths deleted retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := (pieceIncidences pruned univ ∩ deleted).card
  let kept := erasePieceIncidences pruned deleted
  obtain ⟨keptSimple,widths,mass,upper⟩ :=
    halfSixIntervalCover_erased_widths paths simple free deleted cover (4*M/n) (4*M/p)
  change (∑ i, (kept i).length)+C=K at mass
  have retained : (∑ i, (kept i).length)=K-C := by omega
  refine regularization_list_frozen_after_quadratic_width_trim_of_rounded_peel (half := true) (k := 6)
    kept keptSimple widths hn hp dense long (by simp) (by simp) upper ?_
  dsimp only
  rw [retained]
  exact charge

/-- The same certificate transfers to distinct nonempty input and output
whenever the retention factor is at least eight. -/
theorem regularization_literal_frozen_half_six_of_interval_cover_rounded_peel {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (factor : 8≤retention)
    (deleted : Finset (Fin p×Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : HalfSixIntervalCoverPaysRoundedPeel paths deleted retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := retention)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense factor
      (fun long => regularization_list_frozen_half_six_of_interval_cover_rounded_peel paths (fun i => (valid i).2)
        free hn hp dense long deleted cover charge)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,lower,upper,caps⟩

private theorem denseHalfSixCover_trim_charge {n : ℕ} (positive : 0<n) :
    104*quadraticWidthTrimCharge n (n*4) (78*n) (42*n)≤294*n := by
  have D : 4*(78*n)/n=312 := by
    rw [show 4*(78*n)=312*n by ring,Nat.mul_div_cancel _ positive]
  have L : 4*(78*n)/(n*4)=78 := by
    rw [show 4*(78*n)=78*(n*4) by ring,Nat.mul_div_cancel _ (by omega : 0<n*4)]
  let loss := (42*n)^2/(1248*n)
  have scaled : (104*loss)*(12*n)≤(147*n)*(12*n) := calc
    _ = loss*(1248*n) := by ring
    _ ≤ (42*n)^2 := Nat.div_mul_le_self _ _
    _ = _ := by ring
  have bound := (Nat.mul_le_mul_right_iff (by omega : 0<12*n)).mp scaled
  unfold quadraticWidthTrimCharge
  rw [D,L,show 4*(312*n)=1248*n by ring,show 4*(78*(n*4))=1248*n by ring]
  change 104*(loss+loss)≤294*n
  omega

private theorem denseHalfSixCover_width_charge {n : ℕ} (positive : 0<n) :
    514*(78*n)+1024*quadraticWidthTrimCharge n (n*4) (78*n) (42*n)≤1024*(42*n) := by
  have bound := denseHalfSixCover_trim_charge positive
  omega

/-- The dense example that fails all three earlier cover budget tests
passes the exact original-width charge with empty deletion. The
original-width construction therefore gives an original-average witness. -/
theorem exists_dense_half_six_interval_width_charge (cutoff : ℕ) :
    ∃ n : ℕ, 0<n ∧ ∃ paths : Fin (n*4) → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) (max cutoff 6) ∧ (∑ i, (paths i).length)=78*n ∧
      (∑ i, (removeOppositeIntersections paths i).length)=42*n ∧
      HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) ∅ ∧
      HalfSixIntervalCoverPaysWidthCharge paths ∅ 512 ∧
      (∀ deleted : Finset (Fin (n*4)×Fin n),
        let M := ∑ i, (paths i).length
        let pruned := removeOppositeIntersections paths
        let K := ∑ i, (pruned i).length
        let C := (pieceIncidences pruned univ ∩ deleted).card
        let kept := erasePieceIncidences pruned deleted
        ¬(13*M+24*C≤24*K ∨
          ((2*(nonemptyTriangleRepairRows kept).card≤n*4 ∨ 2*(activeListVertices kept).card≤n) ∧ 5*M+12*C≤12*K))) ∧
      ∃ v≤n, ∃ q≤n*4, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        78*n≤512*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤78*n ∧ frozenListCaps n (n*4) (78*n) clean := by
  obtain ⟨n,positive,paths,distinct,simple,free,mass,pruned,_,_,oldCover,obstruction⟩ :=
    SourceAudit.exists_dense_fullFree_no_triangle_cover_budget cutoff
  have cover := oldCover.arrivalCover.intervalCover
  have charge : HalfSixIntervalCoverPaysWidthCharge paths ∅ 512 := by
    unfold HalfSixIntervalCoverPaysWidthCharge
    dsimp only
    simpa only [inter_empty,card_empty,Nat.sub_zero,mass,pruned] using denseHalfSixCover_width_charge positive
  have freeSix : BridgeFree (Before paths) 6 := fun _ size => free (size.trans (le_max_right _ _))
  have half := freeSix.halfFree
  have output := regularization_literal_frozen_half_six_of_interval_cover_width_charge paths distinct simple half
    positive (by omega) (by omega) (by decide) ∅ cover charge
  have checked := show ∃ v≤n, ∃ q≤n*4, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      78*n≤512*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤78*n ∧ frozenListCaps n (n*4) (78*n) clean from by
    simpa only [mass] using output
  exact ⟨n,positive,paths,distinct,simple,free,mass,pruned,cover,charge,obstruction,checked⟩

private theorem denseHalfSixCover_peel_charge {n : ℕ} (positive : 0<n) :
    frozenLowerPeelCharge n (n*4) (78*n)=35*n := by
  have dPos : 0<4*n := by omega
  have lPos : 0<4*(n*4) := by omega
  have d : (78*n-1)/(4*n)=19 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul dPos).mpr (by omega : 78*n-1<20*(4*n)))
    · exact (Nat.le_div_iff_mul_le dPos).mpr (by omega)
  have l : (78*n-1)/(4*(n*4))=4 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul lPos).mpr (by omega : 78*n-1<5*(4*(n*4))))
    · exact (Nat.le_div_iff_mul_le lPos).mpr (by omega)
  rw [frozenLowerPeelCharge,d,l]
  omega

/-- In the same dense family, integer peeling charges exactly `35*n`.
Both original budgets and all four original-average caps follow with
retention `M/19` via the empty interval cover. -/
theorem exists_dense_half_six_interval_rounded_peel (cutoff : ℕ) :
    ∃ n : ℕ, 0<n ∧ ∃ paths : Fin (n*4) → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) (max cutoff 6) ∧ (∑ i, (paths i).length)=78*n ∧
      (∑ i, (removeOppositeIntersections paths i).length)=42*n ∧
      HalfSixIntervalTriangleIncidenceCover (removeOppositeIntersections paths) ∅ ∧
      frozenLowerPeelCharge n (n*4) (78*n)=35*n ∧ HalfSixIntervalCoverPaysRoundedPeel paths ∅ 19 ∧
      ∃ v≤n, ∃ q≤n*4, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        78*n≤19*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤78*n ∧ frozenListCaps n (n*4) (78*n) clean := by
  obtain ⟨n,positive,paths,distinct,simple,free,mass,pruned,_,_,oldCover,_⟩ :=
    SourceAudit.exists_dense_fullFree_no_triangle_cover_budget cutoff
  have cover := oldCover.arrivalCover.intervalCover
  have peel := denseHalfSixCover_peel_charge positive
  have trim := denseHalfSixCover_trim_charge positive
  have charge : HalfSixIntervalCoverPaysRoundedPeel paths ∅ 19 := by
    unfold HalfSixIntervalCoverPaysRoundedPeel
    dsimp only
    rw [inter_empty,card_empty,Nat.sub_zero,mass,pruned,peel]
    omega
  have freeSix : BridgeFree (Before paths) 6 := fun _ size => free (size.trans (le_max_right _ _))
  have output := regularization_literal_frozen_half_six_of_interval_cover_rounded_peel paths distinct simple freeSix.halfFree
    positive (by omega) (by omega) (by decide) ∅ cover charge
  refine ⟨n,positive,paths,distinct,simple,free,mass,pruned,cover,peel,charge,?_⟩
  simpa only [mass] using output

end OnlineReachabilityPreservers
