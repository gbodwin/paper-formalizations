import OnlineReachabilityPreservers.HalfSixArrivalTriangleCover
import OnlineReachabilityPreservers.HalfSixTriangleRepairBudgets
import OnlineReachabilityPreservers.HighGirthSupportTemplate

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

/-- An interval-safe family of subsequences of an obstructed input
strictly reduces the total mass. -/
theorem HalfSixIntervalTrianglesSafe.mass_lt_of_sublist {I V : Type*}
    [LinearOrder I] [DecidableEq V] [Fintype I] {paths kept : I → List V}
    (safe : HalfSixIntervalTrianglesSafe kept) (sub : ∀ i, (kept i).Sublist (paths i))
    (obstructed : ¬HalfSixIntervalTrianglesSafe paths) :
    (∑ i, (kept i).length) < ∑ i, (paths i).length := by
  classical
  have differs : ∃ i, kept i ≠ paths i := by
    by_contra! same
    exact obstructed ((funext same) ▸ safe)
  obtain ⟨i,changed⟩ := differs
  have less : (kept i).length < (paths i).length :=
    lt_of_le_of_ne (sub i).length_le (fun eq => changed ((sub i).eq_of_length_le eq.ge))
  exact sum_lt_sum (fun j _ => (sub j).length_le) ⟨i,mem_univ _,less⟩

/-- A valid cover of an obstructed simple family must delete an occupied
incidence, even if the mask is allowed to name unoccupied cells. -/
theorem HalfSixIntervalTriangleIncidenceCover.mass_lt_of_unsafe {I V : Type*}
    [LinearOrder I] [LinearOrder V] [Fintype I] {paths : I → List V}
    {deleted : Finset (I × V)} (cover : HalfSixIntervalTriangleIncidenceCover paths deleted)
    (simple : ∀ i, (paths i).Nodup) (obstructed : ¬HalfSixIntervalTrianglesSafe paths) :
    (∑ i, (erasePieceIncidences paths deleted i).length) < ∑ i, (paths i).length :=
  ((halfSixIntervalTriangleIncidenceCover_iff_erase paths simple deleted).mp cover).mass_lt_of_sublist
    (erasePieceIncidences_sublist paths deleted) obstructed

/-- A safe family of subsequences must lose an incidence from every
copy of an obstructed template, even when the copies share labels. -/
theorem HalfSixIntervalTrianglesSafe.mass_add_support_count_le {n t : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] {template : Fin t → List U} {embed : Fin n → U ↪ V}
    {kept : Fin (n*t) → List V} (safe : HalfSixIntervalTrianglesSafe kept)
    (simple : ∀ i, (template i).Nodup) (obstructed : ¬HalfSixIntervalTrianglesSafe template)
    (sub : ∀ i, (kept i).Sublist (supportTemplateRows template embed i)) :
    (∑ i, (kept i).length)+n ≤ ∑ i, (supportTemplateRows template embed i).length := by
  let index : Fin n × Fin t ≃ Fin (n*t) := finProdFinEquiv
  have perSupport (g : Fin n) :
      (∑ i : Fin t, (kept (index (g,i))).length)+1 ≤ ∑ i, (template i).length := by
    let mark : Fin t ↪o Fin (n*t) := OrderEmbedding.ofStrictMono (fun i => index (g,i)) (by
      intro a b earlier
      change a.val + t*g.val < b.val + t*g.val
      omega)
    have pulling (i : Fin t) :
        ∃ row : List U, row.Sublist (template i) ∧ kept (mark i) = row.map (embed g) := by
      apply List.sublist_map_iff.mp
      have original := sub (mark i)
      change (kept (mark i)).Sublist
        ((template (index.symm (index (g,i))).2).map (embed (index.symm (index (g,i))).1)) at original
      simpa only [Equiv.symm_apply_apply] using original
    choose rows localSub mapped using pulling
    have lift {i x y} (step : Before rows i x y) : Before kept (mark i) (embed g x) (embed g y) := by
      have nodup := ((localSub i).nodup (simple i)).map (embed g).injective
      simpa only [SourceAudit.BeforeIn,mapped i] using listBefore_map (embed g) nodup step
    have localSafe := safe.of_projection mark (embed g) (fun {_ _ _} => lift)
    have bound := localSafe.mass_lt_of_sublist localSub obstructed
    have sizes (i : Fin t) : (kept (mark i)).length=(rows i).length := by
      rw [mapped i,List.length_map]
    change (∑ i : Fin t, (kept (mark i)).length)+1 ≤ ∑ i, (template i).length
    simpa only [Nat.succ_eq_add_one,← sizes] using Nat.succ_le_of_lt bound
  have sumBySupport : (∑ i, (kept i).length) = ∑ g : Fin n, ∑ j : Fin t, (kept (index (g,j))).length :=
    (Fintype.sum_equiv index.symm (fun i => (kept i).length) (fun pair => (kept (index pair)).length)
      (fun i => (congrArg (fun j => (kept j).length) (index.apply_symm_apply i)).symm)).trans
      (Fintype.sum_prod_type _)
  rw [sumBySupport,supportTemplateRows_total_length]
  calc
    _ = ∑ g : Fin n, ((∑ i : Fin t, (kept (index (g,i))).length)+1) := by rw [sum_add_distrib]; simp
    _ ≤ ∑ _ : Fin n, ∑ i, (template i).length := sum_le_sum fun g _ => perSupport g
    _ = _ := by simp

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

private theorem repairOrder_unsafe {paths : Fin 6 → List (Fin 6)}
    (agrees : ∀ i, i≠1 → paths i=repairOrderRows i) : ¬HalfSixIntervalTrianglesSafe paths := by
  intro safe
  have step {i x y} (other : i≠1) (forward : Before repairOrderRows i x y) : Before paths i x y := by
    simpa only [BeforeIn,agrees i other] using forward
  have first : Before paths 3 0 2 := step (by decide) (by unfold BeforeIn; decide)
  have second : Before paths 2 2 4 := step (by decide) (by unfold BeforeIn; decide)
  have river : Before paths 0 0 4 := step (by decide) (by unfold BeforeIn; decide)
  let bridge := threeListBridge (by decide) (by decide) (by decide) first second river
  let cycle : DirectedRowTriangle paths := DirectedRowTriangle.ofSteps
    (a := 3) (b := 4) (c := 5) (x := 1) (y := 3) (z := 5) (by decide) (by decide) (by decide)
    (step (by decide) (by unfold BeforeIn; decide))
    (step (by decide) (by unfold BeforeIn; decide))
    (step (by decide) (by unfold BeforeIn; decide))
  exact safe.2 bridge cycle 0 (Or.inl ⟨0,rfl,
    by change Before paths 3 1 0; exact step (by decide) (by unfold BeforeIn; decide),
    by change Before paths 3 2 3; exact step (by decide) (by unfold BeforeIn; decide)⟩)

private def repairOrderDeletion : Finset (Fin 6 × Fin 6) := {(0,4)}

private theorem repairOrderRows_erasure :
    erasePieceIncidences repairOrderRows repairOrderDeletion = repairOrderErased := by
  funext i
  fin_cases i <;> simp [erasePieceIncidences, repairOrderRows, repairOrderErased, repairOrderDeletion]

private def repairOrderPrunedErased (i : Fin 6) : List (Fin 6) :=
  ![[0],[0],[2,4],[1,0,2,3],[3,5],[5,1]] i

private theorem repairOrderPruned_erasure :
    erasePieceIncidences repairOrderPruned repairOrderDeletion = repairOrderPrunedErased := by
  funext i
  fin_cases i <;> simp [erasePieceIncidences, repairOrderPruned, repairOrderPrunedErased, repairOrderDeletion]

private theorem repairOrderRows_cover : HalfSixIntervalTriangleIncidenceCover repairOrderRows repairOrderDeletion := by
  apply (halfSixIntervalTriangleIncidenceCover_iff_erase repairOrderRows (by decide) repairOrderDeletion).mpr
  rw [repairOrderRows_erasure]
  exact repairOrderErased_safe

private theorem repairOrderPruned_cover :
    HalfSixIntervalTriangleIncidenceCover repairOrderPruned repairOrderDeletion := by
  apply (halfSixIntervalTriangleIncidenceCover_iff_erase repairOrderPruned (by decide) repairOrderDeletion).mpr
  rw [repairOrderPruned_erasure]
  have sub : ∀ i, (repairOrderPrunedErased i).Sublist (repairOrderErased i) := by
    intro i
    fin_cases i <;> simp [repairOrderPrunedErased, repairOrderErased]
  have simple : ∀ i, (repairOrderErased i).Nodup := by decide
  exact repairOrderErased_safe.of_projection (OrderEmbedding.id _) id (fun {i _ _} =>
    listBefore_of_sublist (simple i) (sub i))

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
  have simple : ∀ i, (repairOrderRows i).Nodup := by decide
  refine ⟨repairOrderRows,repairOrderDeletion,simple,repairOrderRows_halfFree,
    repairOrder_unsafe (fun _ _ => rfl),repairOrderRows_cover,by simp [repairOrderDeletion],?_,by decide,?_,?_⟩
  · intro pair member
    obtain rfl : pair=(0,4) := mem_singleton.mp member
    exact mem_pieceIncidences.mpr ⟨mem_univ _, by decide⟩
  · rw [repairOrderRows_erasure, repairOrderErased_pruning]
    decide
  · rw [repairOrderRows_pruning, repairOrderPruned_erasure]
    decide

/-- Even with independent choices of cover, the best mass here is 13
with erasure first and 12 with pruning first. The same mask attains both. -/
theorem exists_half_six_interval_erasure_order_optima :
    ∃ paths : Fin 6 → List (Fin 6), ∃ deleted : Finset (Fin 6 × Fin 6),
      let pruned := removeOppositeIntersections paths
      (∀ i, (paths i).Nodup) ∧ (∀ cutoff, HalfBridgeFree (Before paths) cutoff) ∧
      HalfSixIntervalTriangleIncidenceCover paths deleted ∧ HalfSixIntervalTriangleIncidenceCover pruned deleted ∧
      (∑ i, (removeOppositeIntersections (erasePieceIncidences paths deleted) i).length)=13 ∧
      (∑ i, (erasePieceIncidences pruned deleted i).length)=12 ∧
      (∀ mask, HalfSixIntervalTriangleIncidenceCover paths mask →
        (∑ i, (removeOppositeIntersections (erasePieceIncidences paths mask) i).length)≤13) ∧
      (∀ mask, HalfSixIntervalTriangleIncidenceCover pruned mask →
        (∑ i, (erasePieceIncidences pruned mask i).length)≤12) := by
  have simple : ∀ i, (repairOrderRows i).Nodup := by decide
  refine ⟨repairOrderRows,repairOrderDeletion,simple,repairOrderRows_halfFree,repairOrderRows_cover,?_,?_,?_,?_,?_⟩
  · rw [repairOrderRows_pruning]
    exact repairOrderPruned_cover
  · rw [repairOrderRows_erasure,repairOrderErased_pruning]
    decide
  · rw [repairOrderRows_pruning,repairOrderPruned_erasure]
    decide
  · intro mask cover
    have loss := cover.mass_lt_of_unsafe simple (repairOrder_unsafe fun _ _ => rfl)
    have mass : (∑ i, (repairOrderRows i).length)=14 := by decide
    have pruning := sum_le_sum (fun i (_ : i∈univ) =>
      (removeOppositeIntersections_sublist (erasePieceIncidences repairOrderRows mask) i).length_le)
    omega
  · rw [repairOrderRows_pruning]
    intro mask cover
    have prunedSimple : ∀ i, (repairOrderPruned i).Nodup := by decide
    have loss := cover.mass_lt_of_unsafe prunedSimple (repairOrder_unsafe (by decide))
    have mass : (∑ i, (repairOrderPruned i).length)=13 := by decide
    omega

end SourceAudit

end OnlineReachabilityPreservers
