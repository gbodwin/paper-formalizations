import OnlineReachabilityPreservers.HalfSixTriangleCover

/-! Output-average caps after a repair retaining an arbitrary fixed mass fraction. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A compatible rectangle split pays for output-average caps when the
supplied family retains at least the starting mass divided by `r`. -/
theorem regularization_list_output_average_of_retained_rectangle_splits {n p k M r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (half : Bool)
    (splits : ∀ (A : Finset (Fin n)) (B : Finset (Fin p)) (D L : ℕ),
      localOrderAdmissible half k (listRegularizedPaths (restrictListPaths paths A B) D L))
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (retained : M≤r*(∑ i, (paths i).length)) (upper : (∑ i, (paths i).length)≤M) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let K := ∑ i, (paths i).length
  have ofRetained {W : ℕ} (bound : K≤392*W) : M≤(392*r)*W :=
    (retained.trans (Nat.mul_le_mul_left r bound)).trans_eq (by ac_rfl)
  by_cases enough : max n p≤K
  · obtain ⟨v,vFit,q,qFit,rows,rowsSimple,allowed,mass,rowsUpper,caps⟩ :=
      regularization_list_output_average_of_rectangle_splits (M := K) paths simple half splits hn hp
        ((le_max_left n p).trans enough) ((le_max_right n p).trans enough) (by omega) le_rfl
    exact ⟨v,vFit,q,qFit,rows,rowsSimple,allowed,ofRetained mass,rowsUpper.trans upper,caps⟩
  obtain ⟨v,vFit,q,qFit,rows,rowsSimple,allowed,mass,rowsUpper,caps⟩ :=
    regularization_list_output_average_of_linear_mass (M := max n p) (k := k) half hn hp
      (le_max_left n p) (le_max_right n p) (by omega)
  exact ⟨v,vFit,q,qFit,rows,rowsSimple,allowed,ofRetained ((le_of_not_ge enough).trans mass),
     rowsUpper.trans (max_le dense long),caps⟩

/-- A supplied sublist repair with unique intersections and the
half-six arrival and return interval tests can retain an arbitrary fixed fraction.
The resulting caps refer to the cleaned family's own averages. -/
theorem regularization_list_output_average_half_six_of_triangle_interval_repair {n p r : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : HalfSixIntervalTrianglesSafe kept)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (retained : (∑ i, (paths i).length)≤r*(∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree : HalfBridgeFree (Before kept) 6 := localOrderAdmissible_of_sublist (half := true) simple sub free
  refine regularization_list_output_average_of_retained_rectangle_splits kept keptSimple true ?_ hn hp dense long
    retained (sum_le_sum (fun i _ => (sub i).length_le))
  intro A B D L
  let quarter := restrictListPaths kept A B
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (keptSimple i.val) A
  have quarterSafe : HalfSixIntervalTrianglesSafe quarter :=
    safe.of_projection (OrderEmbedding.subtype (fun i => i∈B)) Subtype.val
      (fun {i _ _} => restrictListPaths_step (keptSimple i.val))
  exact listRegularizedPaths_halfFree_six_of_triangle_intervals quarterSimple
    (restrictListPaths_halfFree keptSimple keptFree A B)
    (fun {_ _ _ _} => restrictListPaths_unique (fun {_ _ _ _} => unique) A B) quarterSafe D L

/-- The supplied-repair result also applies to distinct nonempty rows.
The repair itself may drop labels before the final witness is formed. -/
theorem regularization_literal_output_average_half_six_of_triangle_interval_repair {n p r : ℕ}
    (paths kept : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : HalfSixIntervalTrianglesSafe kept) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length)
    (retained : (∑ i, (paths i).length)≤r*(∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 392*r)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_triangle_interval_repair paths kept
        (fun i => (valid i).2) free sub (fun {_ _ _ _} => unique) safe hn hp dense long retained)
  rw [← Nat.mul_assoc] at lower
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,lower,upper,caps⟩

/-- An interval-safe erasure after opposite pruning gives output-average cleaning
with the exact remaining mass needed by the repair rule. -/
theorem regularization_list_output_average_half_six_of_interval_safe_pruned_erasure {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (safe : HalfSixIntervalTrianglesSafe (erasePieceIncidences (removeOppositeIntersections paths) deleted))
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      M+r*C≤r*K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  let pruned := removeOppositeIntersections paths
  let K := ∑ i, (pruned i).length
  let C := (pieceIncidences pruned univ ∩ deleted).card
  let kept := erasePieceIncidences pruned deleted
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have mass : (∑ i, (kept i).length)+C=K := erasePieceIncidences_mass_add_loss prunedSimple univ deleted
  have toPruned (i : Fin p) : (kept i).Sublist (pruned i) := erasePieceIncidences_sublist pruned deleted i
  have sub (i : Fin p) : (kept i).Sublist (paths i) := (toPruned i).trans (removeOppositeIntersections_sublist paths i)
  have unique {a b x y} (different : a≠b) (xa : x∈kept a) (xb : x∈kept b) (ya : y∈kept a) (yb : y∈kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) different
      ((toPruned a).subset xa) ((toPruned b).subset xb) ((toPruned a).subset ya) ((toPruned b).subset yb)
  refine regularization_list_output_average_half_six_of_triangle_interval_repair paths kept simple free sub
    (fun {_ _ _ _} => unique) safe hn hp dense long ?_
  change M+r*C≤r*K at charge
  have scaled := congrArg (fun a : ℕ => r*a) mass
  simp only [Nat.mul_add] at scaled
  change M≤r*(∑ i, (kept i).length)
  omega

/-- Row separation suffices for indexed output averages after a repair. -/
theorem regularization_list_output_average_half_six_of_triangle_arrival_repair {n p r : ℕ}
    (paths kept : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : HalfSixArrivalTrianglesSafe kept)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (retained : (∑ i, (paths i).length)≤r*(∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  exact regularization_list_output_average_half_six_of_triangle_interval_repair paths kept simple free sub
    (fun {_ _ _ _} => unique) safe.intervalTrianglesSafe hn hp dense long retained

/-- Row separation also suffices for distinct nonempty output witnesses. -/
theorem regularization_literal_output_average_half_six_of_triangle_arrival_repair {n p r : ℕ}
    (paths kept : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (sub : ∀ i, (kept i).Sublist (paths i))
    (unique : ∀ {a b x y}, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y)
    (safe : HalfSixArrivalTrianglesSafe kept) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length)
    (retained : (∑ i, (paths i).length)≤r*(∑ i, (kept i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  exact regularization_literal_output_average_half_six_of_triangle_interval_repair paths kept distinct valid free sub
    (fun {_ _ _ _} => unique) safe.intervalTrianglesSafe hn hp dense retained

/-- A row-separated erasure gives the exact retained mass bound after opposite pruning. -/
theorem regularization_list_output_average_half_six_of_safe_pruned_erasure {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (safe : HalfSixArrivalTrianglesSafe (erasePieceIncidences (removeOppositeIntersections paths) deleted))
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      M+r*C≤r*K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  exact regularization_list_output_average_half_six_of_interval_safe_pruned_erasure paths simple free hn hp dense long
    deleted safe.intervalTrianglesSafe charge

/-- A cover of mixed triangle pairs gives output-average cleaning when
its exact remaining mass is at least the starting mass divided by `r`. -/
theorem regularization_list_output_average_half_six_of_triangle_incidence_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : FullThreeTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      M+r*C≤r*K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have safe := ((fullThreeTriangleIncidenceCover_iff_erase pruned prunedSimple deleted).mp cover).arrivalTrianglesSafe
  exact regularization_list_output_average_half_six_of_safe_pruned_erasure paths simple free hn hp dense long deleted safe charge

/-- With distinct nonempty simple input, the same cover test preserves
these two constraints on the witness and keeps output-average caps. -/
theorem regularization_literal_output_average_half_six_of_triangle_incidence_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (deleted : Finset (Fin p×Fin n))
    (cover : FullThreeTriangleIncidenceCover (removeOppositeIntersections paths) deleted)
    (charge : let M := ∑ i, (paths i).length
      let pruned := removeOppositeIntersections paths
      let K := ∑ i, (pruned i).length
      let C := (pieceIncidences pruned univ ∩ deleted).card
      M+r*C≤r*K) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 392*r)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_triangle_incidence_cover paths (fun i => (valid i).2)
        free hn hp dense long deleted cover charge)
  rw [← Nat.mul_assoc] at lower
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
