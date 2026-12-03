import OnlineReachabilityPreservers.HalfSixArrivalTriangleCover
import OnlineReachabilityPreservers.HalfSixTriangleRepairBudgets

/-! Erase interval obstructions before pruning opposite intersections. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- An interval cover on the input can be erased first. Opposite pruning
then keeps half the erased mass, with the surviving nonempty-row credit. -/
theorem halfSix_interval_erasure_before_pruning {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (deleted : Finset (Fin p × Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover paths deleted) :
    let erased := erasePieceIncidences paths deleted
    let kept := removeOppositeIntersections erased
    (∀ i, (kept i).Sublist (paths i)) ∧
    (∀ ⦃a b x y⦄, a≠b → x∈kept a → x∈kept b → y∈kept a → y∈kept b → x=y) ∧
    HalfSixIntervalTrianglesSafe kept ∧ nonemptyTriangleRepairRows kept = nonemptyTriangleRepairRows erased ∧
    (∑ i, (paths i).length) + (nonemptyTriangleRepairRows erased).card ≤
      2*(∑ i, (kept i).length) + (pieceIncidences paths univ ∩ deleted).card := by
  let erased := erasePieceIncidences paths deleted
  let kept := removeOppositeIntersections erased
  have erases := erasePieceIncidences_sublist paths deleted
  have erasedSimple (i : Fin p) := (erases i).nodup (simple i)
  have erasedFree : HalfBridgeFree (Before erased) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple erases free
  have erasedSafe := (halfSixIntervalTriangleIncidenceCover_iff_erase paths simple deleted).mp cover
  have lifts {i x y} (step : Before kept i x y) : Before erased i x y :=
    removeOppositeIntersections_before erasedSimple step
  have safe : HalfSixIntervalTrianglesSafe kept := erasedSafe.of_projection (OrderEmbedding.id _) id
    (fun {_ _ _} => lifts)
  have count : nonemptyTriangleRepairRows kept = nonemptyTriangleRepairRows erased := by
    ext i
    simp only [nonemptyTriangleRepairRows,mem_filter,mem_univ,true_and]
    constructor
    · intro nonempty empty
      exact nonempty (List.sublist_nil.mp (empty ▸ removeOppositeIntersections_sublist erased i))
    · intro present
      exact List.ne_nil_of_mem (removeOppositeIntersections_getLast_mem erasedSimple i present)
  have mass := erasePieceIncidences_mass_add_loss simple univ deleted
  have retained := removeOppositeIntersections_mass_with_nonempty_paths erasedSimple erasedFree (by decide : 3≤6)
  refine ⟨fun i => (removeOppositeIntersections_sublist erased i).trans (erases i),?_,safe,count,?_⟩
  · intro a b x y different ax bx ay by'
    exact removeOppositeIntersections_unique erasedSimple erasedFree (by decide) different ax bx ay by'
  · change (∑ i, (erased i).length)+(pieceIncidences paths univ ∩ deleted).card=(∑ i, (paths i).length) at mass
    change (∑ i, (erased i).length)+(nonemptyTriangleRepairRows erased).card≤2*(∑ i, (kept i).length) at retained
    change (∑ i, (paths i).length) + (nonemptyTriangleRepairRows erased).card ≤
      2*(∑ i, (kept i).length) + (pieceIncidences paths univ ∩ deleted).card
    omega

/-- An input interval cover with this charge gives a half-six witness
with caps at the cleaned family's own averages. -/
theorem regularization_list_output_average_half_six_of_pre_pruning_interval_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (deleted : Finset (Fin p × Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover paths deleted)
    (budget : let M := ∑ i, (paths i).length
      let C := (pieceIncidences paths univ ∩ deleted).card
      let q := (nonemptyTriangleRepairRows (erasePieceIncidences paths deleted)).card
      2*M+r*C≤r*(M+q))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨sub,unique,safe,_,mass⟩ := halfSix_interval_erasure_before_pruning paths simple free deleted cover
  apply regularization_list_output_average_half_six_of_triangle_interval_repair
    paths _ simple free sub (fun {_ _ _ _} ne ax bx ay by' => unique ne ax bx ay by') safe hn hp dense long
  have scaled := Nat.mul_le_mul_left r mass
  dsimp only at budget
  rw [Nat.mul_add r] at budget
  rw [Nat.mul_add r, Nat.mul_add r, Nat.mul_left_comm r 2] at scaled
  omega

/-- The pre-pruning charge also yields the indexed original-average
witness with either of the two retained-support tests. -/
theorem regularization_list_frozen_half_six_of_pre_pruning_interval_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (deleted : Finset (Fin p × Fin n))
    (cover : HalfSixIntervalTriangleIncidenceCover paths deleted)
    (budget : let M := ∑ i, (paths i).length
      let C := (pieceIncidences paths univ ∩ deleted).card
      let q := (nonemptyTriangleRepairRows (erasePieceIncidences paths deleted)).card
      M+12*C≤12*q ∨ (2*q≤p ∧ 6*C≤M+6*q))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨sub,unique,safe,nonempty,mass⟩ := halfSix_interval_erasure_before_pruning paths simple free deleted cover
  apply regularization_list_frozen_half_six_of_interval_repair_support
    paths _ simple free sub (fun {_ _ _ _} ne ax bx ay by' => unique ne ax bx ay by') safe hn hp dense long
  dsimp only
  rw [nonempty]
  rcases budget with pays | ⟨few,pays⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨few,by omega⟩

/-- The output-average pre-pruning witness for distinct nonempty input rows. -/
theorem regularization_literal_output_average_half_six_of_pre_pruning_interval_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (deleted : Finset (Fin p × Fin n)) (cover : HalfSixIntervalTriangleIncidenceCover paths deleted)
    (budget : let M := ∑ i, (paths i).length
      let C := (pieceIncidences paths univ ∩ deleted).card
      let q := (nonemptyTriangleRepairRows (erasePieceIncidences paths deleted)).card
      2*M+r*C≤r*(M+q))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (retention := 392*r)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_pre_pruning_interval_cover
        paths (fun i => (valid i).2) free deleted cover budget hn hp dense long)
  rw [← Nat.mul_assoc] at lower
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

/-- The original-average pre-pruning witness for distinct nonempty input rows. -/
theorem regularization_literal_frozen_half_six_of_pre_pruning_interval_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (deleted : Finset (Fin p × Fin n)) (cover : HalfSixIntervalTriangleIncidenceCover paths deleted)
    (budget : let M := ∑ i, (paths i).length
      let C := (pieceIncidences paths univ ∩ deleted).card
      let q := (nonemptyTriangleRepairRows (erasePieceIncidences paths deleted)).card
      M+12*C≤12*q ∨ (2*q≤p ∧ 6*C≤M+6*q))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M≤288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 288)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_six_of_pre_pruning_interval_cover
        paths (fun i => (valid i).2) free deleted cover budget hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

namespace SourceAudit

private def repairOrderRows (i : Fin 6) : List (Fin 6) :=
  ![[0,4],[4,0],[2,4],[1,0,2,3],[3,5],[5,1]] i

private def repairOrderErased (i : Fin 6) : List (Fin 6) :=
  ![[0],[4,0],[2,4],[1,0,2,3],[3,5],[5,1]] i

private def repairOrderPruned (i : Fin 6) : List (Fin 6) :=
  ![[0,4],[0],[2,4],[1,0,2,3],[3,5],[5,1]] i

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 8000000 in
private theorem repairOrderRows_halfFree (cutoff : ℕ) : HalfBridgeFree (Before repairOrderRows) cutoff := by
  have endRows : ∀ (r a : Fin 6) (x y v : Fin 6), a < r →
      Before repairOrderRows r x v → Before repairOrderRows a y v →
      (r=2 ∧ a=0 ∧ x=2 ∧ y=0 ∧ v=4) ∨ (r=3 ∧ a=1 ∧ x=1) := by
    unfold BeforeIn
    decide +kernel
  have startAtTwo : ∀ (a : Fin 6) (v : Fin 6), a ≠ 2 → Before repairOrderRows a 2 v → a=3 := by
    unfold BeforeIn
    decide +kernel
  have startAtOne : ∀ (a : Fin 6) (v : Fin 6), Before repairOrderRows a 1 v → a=3 := by
    unfold BeforeIn
    decide +kernel
  have endAtZero : ∀ (a : Fin 6) (v : Fin 6), Before repairOrderRows a v 0 → a=3 ∨ v=4 := by
    unfold BeforeIn
    decide +kernel
  intro d _ b earlier
  have finish := b.arcStep (Fin.last d)
  rw [Fin.succ_last] at finish
  rcases endRows _ _ _ _ _ earlier b.riverStep finish with
    ⟨river,last,start,beforeEnd,terminal⟩ | ⟨river,_,start⟩
  · have first := startAtTwo _ _ (river ▸ (b.river_ne_arc 0).symm) (start ▸ b.arcStep 0)
    have positive : 0<d := by
      by_contra! zero
      have only : Fin.last d=0 := Fin.ext (by simp; omega)
      rw [only,first] at last
      exact (by decide : (3 : Fin 6) ≠ 0) last
    let penultimate : Fin (d+1) := ⟨d-1,by omega⟩
    have endsHere : penultimate.succ=(Fin.last d).castSucc := Fin.ext (by simp [penultimate]; omega)
    have penStep := b.arcStep penultimate
    rw [endsHere,beforeEnd] at penStep
    rcases endAtZero _ _ penStep with penRow | penValue
    · have same : penultimate=0 := b.distinctArcs (penRow.trans first.symm)
      rw [same,first,Fin.castSucc_zero,start] at penStep
      exact (by unfold BeforeIn; decide : ¬Before repairOrderRows 3 2 0) penStep
    · have same := b.distinctVertices (penValue.trans terminal.symm)
      have indices := congrArg Fin.val same
      simp [penultimate] at indices
  · exact b.river_ne_arc 0 (river.trans (startAtOne _ _ (start ▸ b.arcStep 0)).symm)

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 8000000 in
private theorem repairOrderErased_safe : HalfSixIntervalTrianglesSafe repairOrderErased := by
  have noThree : ∀ (a b r : Fin 6) (x y z : Fin 6), r≠a → r≠b → a≠b →
      Before repairOrderErased a x y → Before repairOrderErased b y z → Before repairOrderErased r x z → False := by
    unfold BeforeIn
    decide +kernel
  have noBridge (b : Bridge (Before repairOrderErased) 1) : False :=
    noThree _ _ _ _ _ _ (b.river_ne_arc 0) (b.river_ne_arc 1)
      (fun eq => (by decide : (0 : Fin 2) ≠ 1) (b.distinctArcs eq)) (b.arcStep 0) (b.arcStep 1) b.riverStep
  exact ⟨fun _ pat => (noBridge pat.triangle).elim,fun b _ _ _ => noBridge b⟩

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 8000000 in
private theorem repairOrderErased_pruning :
    removeOppositeIntersections repairOrderErased = repairOrderErased := by
  have simple : ∀ i, (repairOrderErased i).Nodup := by decide
  have noOpposite : ∀ (i j : Fin 6), j < i → ∀ x y : Fin 6,
      Before repairOrderErased i x y → ¬Before repairOrderErased j y x := by
    unfold BeforeIn
    decide +kernel
  funext i
  refine (removeOppositeIntersections_sublist _ i).eq_of_length_le ((simple i).length_le_of_subset ?_)
  intro x present
  refine (removeOppositeIntersections_mem _ _ _).mpr ⟨present,?_⟩
  rintro ⟨j,earlier,y,outgoing,incoming⟩
  exact noOpposite i j earlier x y outgoing (removeOppositeIntersections_before simple incoming)

set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 8000000 in
private theorem repairOrderRows_pruning :
    removeOppositeIntersections repairOrderRows = repairOrderPruned := by
  have simple : ∀ i, (repairOrderRows i).Nodup := by decide
  have onlyReverse : ∀ (i j : Fin 6), j < i → ∀ x y : Fin 6,
      Before repairOrderRows i x y → Before repairOrderRows j y x → i=1 ∧ x=4 := by
    unfold BeforeIn
    decide +kernel
  have keep {i : Fin 6} {x : Fin 6} (present : x∈repairOrderRows i) (other : i≠1 ∨ x≠4) :
      x∈removeOppositeIntersections repairOrderRows i := by
    refine (removeOppositeIntersections_mem _ _ _).mpr ⟨present,?_⟩
    rintro ⟨j,earlier,y,outgoing,incoming⟩
    obtain ⟨row,vertex⟩ := onlyReverse i j earlier x y outgoing (removeOppositeIntersections_before simple incoming)
    exact other.elim (fun ne => ne row) (fun ne => ne vertex)
  have unchanged {i : Fin 6} (other : i≠1) :
      removeOppositeIntersections repairOrderRows i = repairOrderRows i := by
    refine (removeOppositeIntersections_sublist _ i).eq_of_length_le ((simple i).length_le_of_subset ?_)
    exact fun _ present => keep present (Or.inl other)
  have drops : (4 : Fin 6)∉removeOppositeIntersections repairOrderRows 1 := by
    intro present
    refine ((removeOppositeIntersections_mem _ _ _).mp present).2 ⟨0,by decide,0,by unfold BeforeIn; decide,?_⟩
    have first : removeOppositeIntersections repairOrderRows 0 = repairOrderRows 0 := unchanged (by decide)
    unfold BeforeIn
    rw [first]
    decide
  have second : removeOppositeIntersections repairOrderRows 1 = [0] := by
    have nodup := (removeOppositeIntersections_sublist repairOrderRows 1).nodup (simple 1)
    have live : (0 : Fin 6)∈removeOppositeIntersections repairOrderRows 1 := keep (by decide) (Or.inr (by decide))
    have contained : removeOppositeIntersections repairOrderRows 1 ⊆ ([0] : List (Fin 6)) := by
      intro x present
      have inside : x∈([4,0] : List (Fin 6)) := (removeOppositeIntersections_sublist _ _).subset present
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at inside ⊢
      exact inside.elim (fun eq => (drops (eq ▸ present)).elim) id
    symm
    apply List.Sublist.eq_of_length_le (List.singleton_sublist.mpr live)
    exact nodup.length_le_of_subset contained
  funext i
  by_cases row : i=1
  · subst i
    exact second
  · have same : ∀ j : Fin 6, j≠1 → repairOrderRows j=repairOrderPruned j := by decide
    exact (unchanged row).trans (same i row)

/-- Erasing one occupied incidence before pruning can retain one more
incidence than erasing the same cover after pruning. The input is half-free
at every cutoff and has a return interval obstruction. -/
theorem exists_half_six_interval_erasure_order_gain :
    ∃ paths : Fin 6 → List (Fin 6), ∃ deleted : Finset (Fin 6 × Fin 6),
      (∀ i, (paths i).Nodup) ∧ (∀ cutoff, HalfBridgeFree (Before paths) cutoff) ∧
      ¬HalfSixIntervalTrianglesSafe paths ∧ HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      deleted.card=1 ∧ deleted⊆pieceIncidences paths univ ∧
      (∑ i, (paths i).length)=14 ∧
      (∑ i, (removeOppositeIntersections (erasePieceIncidences paths deleted) i).length)=13 ∧
      (∑ i, (erasePieceIncidences (removeOppositeIntersections paths) deleted i).length)=12 := by
  let deleted : Finset (Fin 6 × Fin 6) := {(0,4)}
  have simple : ∀ i, (repairOrderRows i).Nodup := by decide
  have erased : erasePieceIncidences repairOrderRows deleted = repairOrderErased := by
    funext i
    fin_cases i <;> simp [erasePieceIncidences, repairOrderRows, repairOrderErased, deleted]
  have obstructed : ¬HalfSixIntervalTrianglesSafe repairOrderRows := by
    intro safe
    have first : Before repairOrderRows 3 0 2 := by unfold BeforeIn; decide
    have second : Before repairOrderRows 2 2 4 := by unfold BeforeIn; decide
    have river : Before repairOrderRows 0 0 4 := by unfold BeforeIn; decide
    let bridge := threeListBridge (by decide) (by decide) (by decide) first second river
    let cycle : DirectedRowTriangle repairOrderRows := DirectedRowTriangle.ofSteps
      (a := 3) (b := 4) (c := 5) (x := 1) (y := 3) (z := 5) (by decide) (by decide) (by decide)
      (by unfold BeforeIn; decide) (by unfold BeforeIn; decide) (by unfold BeforeIn; decide)
    exact safe.2 bridge cycle 0 (Or.inl ⟨0,rfl,
      by change Before repairOrderRows 3 1 0; unfold BeforeIn; decide,
      by change Before repairOrderRows 3 2 3; unfold BeforeIn; decide⟩)
  refine ⟨repairOrderRows,deleted,simple,repairOrderRows_halfFree,obstructed,?_,by simp [deleted],?_,by decide,?_,?_⟩
  · apply (halfSixIntervalTriangleIncidenceCover_iff_erase repairOrderRows simple deleted).mpr
    rw [erased]
    exact repairOrderErased_safe
  · intro pair member
    obtain rfl : pair=(0,4) := mem_singleton.mp member
    exact mem_pieceIncidences.mpr ⟨mem_univ _, by decide⟩
  · rw [erased, repairOrderErased_pruning]
    decide
  · rw [repairOrderRows_pruning]
    have exactRows : erasePieceIncidences repairOrderPruned deleted =
        (![[0],[0],[2,4],[1,0,2,3],[3,5],[5,1]] : Fin 6 → List (Fin 6)) := by
      funext i
      fin_cases i <;> simp [erasePieceIncidences, repairOrderPruned, deleted]
    rw [exactRows]
    decide

end SourceAudit

end OnlineReachabilityPreservers
