import OnlineReachabilityPreservers.FrozenCappedRectanglePositiveMargin
import OnlineReachabilityPreservers.HalfFiveIncidenceHitting
import OnlineReachabilityPreservers.HalfSixArrivalTriangleCover

/-! A single incidence deletion can repair intersections and triangle intervals. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Hitting both configurations in the original family permits one
incidence set to repair both defects. -/
def HalfSixJointIncidenceCover {n p : ℕ} (paths : Fin p → List (Fin n))
    (deleted : Finset (Fin p×Fin n)) : Prop :=
  (∀ edge ∈ commonVertexPairRectangles paths, (edge∩deleted).Nonempty) ∧
    HalfSixIntervalTriangleIncidenceCover paths deleted

/-- After one joint deletion, row intersections are unique and the
interval-sensitive triangle conditions hold. -/
theorem halfSixJointIncidenceCover_erased_properties {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (deleted : Finset (Fin p×Fin n)) (cover : HalfSixJointIncidenceCover paths deleted) :
    let kept := erasePieceIncidences paths deleted
    (∀ ⦃i j x y⦄, i≠j → x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y) ∧
      HalfSixIntervalTrianglesSafe kept := by
  let kept := erasePieceIncidences paths deleted
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  refine ⟨?_,(halfSixIntervalTriangleIncidenceCover_iff_erase paths simple deleted).mp cover.2⟩
  intro i j x y different xi xj yi yj
  by_contra apart
  have edge := commonVertexPairRectangle_mem different apart ((sub i).subset xi) ((sub i).subset yi)
    ((sub j).subset xj) ((sub j).subset yj)
  obtain ⟨⟨row,vertex⟩,hit⟩ := cover.1 _ edge
  have removed := (mem_inter.mp hit).2
  obtain ⟨rowCases,vertexCases⟩ := mem_product.mp (mem_inter.mp hit).1
  simp only [mem_insert,mem_singleton] at rowCases vertexCases
  rcases rowCases with rfl | rfl <;> rcases vertexCases with rfl | rfl
  · exact (mem_erasePieceIncidences.mp xi).2 removed
  · exact (mem_erasePieceIncidences.mp yi).2 removed
  · exact (mem_erasePieceIncidences.mp xj).2 removed
  · exact (mem_erasePieceIncidences.mp yj).2 removed

/-- With one joint cover, charge the actual erased incidences only once
before applying the exact positive width-crop condition. -/
theorem regularization_list_frozen_half_six_of_joint_incidence_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n)) (cover : HalfSixJointIncidenceCover paths deleted)
    (room : let M := ∑ i, (paths i).length
      let K := M-(pieceIncidences paths univ ∩ deleted).card
      quadraticWidthTrimCharge n p M K+frozenLowerPeelCharge n p M<K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let C := (pieceIncidences paths univ ∩ deleted).card
  let kept := erasePieceIncidences paths deleted
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  obtain ⟨unique,safe⟩ := halfSixJointIncidenceCover_erased_properties paths simple deleted cover
  have keptFree : HalfBridgeFree (Before kept) 6 := localOrderAdmissible_of_sublist (half := true) simple sub free
  have allowed := listRegularizedPaths_halfFree_six_of_triangle_intervals keptSimple keptFree
    (fun {a b x y} different xa xb ya yb => @unique a b x y different xa xb ya yb) safe D L
  have mass : (∑ i, (kept i).length)+C=M := erasePieceIncidences_mass_add_loss simple univ deleted
  have count : (∑ i, (kept i).length)=M-C := by omega
  refine regularization_list_frozen_after_positive_exact_width_charge (half := true) kept keptSimple allowed
    hn hp dense long (by simp) (by simp) (by omega) ?_
  dsimp only
  rw [count]
  exact room

/-- The same joint cover gives an output-average witness whenever the
actual incidence deletion leaves the required fraction. -/
theorem regularization_list_output_average_half_six_of_joint_incidence_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n)) (cover : HalfSixJointIncidenceCover paths deleted)
    (room : let M := ∑ i, (paths i).length
      M≤r*(M-(pieceIncidences paths univ ∩ deleted).card)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let C := (pieceIncidences paths univ ∩ deleted).card
  let kept := erasePieceIncidences paths deleted
  obtain ⟨unique,safe⟩ := halfSixJointIncidenceCover_erased_properties paths simple deleted cover
  have mass : (∑ i, (kept i).length)+C=M := erasePieceIncidences_mass_add_loss simple univ deleted
  have count : (∑ i, (kept i).length)=M-C := by omega
  exact regularization_list_output_average_half_six_of_triangle_interval_repair paths kept simple free
    (erasePieceIncidences_sublist paths deleted) (fun {a b x y} different xa xb ya yb => @unique a b x y different xa xb ya yb) safe hn hp dense long (count.symm ▸ room)

/-- One joint cover also gives distinct nonempty witnesses at the
original averages from distinct nonempty input. -/
theorem regularization_literal_frozen_half_six_of_joint_incidence_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n)) (cover : HalfSixJointIncidenceCover paths deleted)
    (room : let M := ∑ i, (paths i).length
      let K := M-(pieceIncidences paths univ ∩ deleted).card
      quadraticWidthTrimCharge n p M K+frozenLowerPeelCharge n p M<K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,allowed,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (k := 6) (retention := 8)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_joint_incidence_cover paths (fun i => (valid i).2)
        free hn hp dense long deleted cover room)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,allowed,retained,upper,caps⟩

/-- Transfer the joint-cover output-average witness to distinct
nonempty input and output. -/
theorem regularization_literal_output_average_half_six_of_joint_incidence_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n)) (cover : HalfSixJointIncidenceCover paths deleted)
    (room : let M := ∑ i, (paths i).length
      M≤r*(M-(pieceIncidences paths univ ∩ deleted).card)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,allowed,retained,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 392*r)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_joint_incidence_cover paths (fun i => (valid i).2)
        free hn hp dense long deleted cover room)
  rw [← Nat.mul_assoc] at retained
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,allowed,retained,upper,caps⟩

/-- If erasure leaves unique intersections, the mask hits every original
two-row, two-vertex rectangle. -/
theorem hits_commonVertexPairRectangles_of_unique_erased {n p : ℕ}
    (paths : Fin p → List (Fin n)) (mask : Finset (Fin p × Fin n))
    (unique : ∀ ⦃i j x y⦄, i≠j →
      x∈erasePieceIncidences paths mask i → x∈erasePieceIncidences paths mask j →
      y∈erasePieceIncidences paths mask i → y∈erasePieceIncidences paths mask j → x=y) :
    ∀ edge ∈ commonVertexPairRectangles paths, (edge∩mask).Nonempty := by
  classical
  let kept := erasePieceIncidences paths mask
  intro edge on
  obtain ⟨pair,paired,placement⟩ := mem_biUnion.mp on
  obtain ⟨points,pointsOn,rfl⟩ := mem_image.mp placement
  obtain ⟨subset,twoCount⟩ := mem_powersetCard.mp pointsOn
  obtain ⟨x,y,apart,rfl⟩ := card_eq_two.mp twoCount
  have ordered := (mem_filter.mp paired).2
  have xOn := mem_inter.mp (subset (mem_insert_self _ _))
  have yOn := mem_inter.mp (subset (mem_insert_of_mem (mem_singleton_self _)))
  by_contra absentHit
  have keep {i v} (onRow : i∈({pair.1,pair.2}:Finset (Fin p)))
      (onVertex : v∈({x,y}:Finset (Fin n))) (onPath : v∈paths i) : v∈kept i := by
    refine mem_erasePieceIncidences.mpr ⟨onPath,fun gone => absentHit ?_⟩
    exact ⟨(i,v),mem_inter.mpr ⟨mem_product.mpr ⟨onRow,onVertex⟩,gone⟩⟩
  have first : pair.1∈({pair.1,pair.2}:Finset (Fin p)) := mem_insert_self _ _
  have second : pair.2∈({pair.1,pair.2}:Finset (Fin p)) := mem_insert_of_mem (mem_singleton_self _)
  have xIn : x∈({x,y}:Finset (Fin n)) := mem_insert_self _ _
  have yIn : y∈({x,y}:Finset (Fin n)) := mem_insert_of_mem (mem_singleton_self _)
  exact apart (unique ordered.ne
    (keep first xIn (List.mem_toFinset.mp xOn.1)) (keep second xIn (List.mem_toFinset.mp xOn.2))
    (keep first yIn (List.mem_toFinset.mp yOn.1)) (keep second yIn (List.mem_toFinset.mp yOn.2)))

/-- The rectangle and triangle tests are equivalent to the two properties
of the single erased row family. -/
theorem halfSixJointIncidenceCover_iff_erased_properties {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (mask : Finset (Fin p × Fin n)) :
    let kept := erasePieceIncidences paths mask
    HalfSixJointIncidenceCover paths mask ↔
      (∀ ⦃i j x y⦄, i≠j → x∈kept i → x∈kept j → y∈kept i → y∈kept j → x=y) ∧
      HalfSixIntervalTrianglesSafe kept := by
  refine ⟨halfSixJointIncidenceCover_erased_properties paths simple mask,?_⟩
  rintro ⟨unique,safe⟩
  exact ⟨hits_commonVertexPairRectangles_of_unique_erased paths mask (fun {i j x y} => @unique i j x y),(halfSixIntervalTriangleIncidenceCover_iff_erase paths simple mask).mpr safe⟩

end OnlineReachabilityPreservers
