import OnlineReachabilityPreservers.MarkedComponentCleaning

namespace OnlineReachabilityPreservers
open Finset SimpleGraph

noncomputable local instance {A : Type*} [Fintype A] (G : SimpleGraph A) :
    Fintype G.ConnectedComponent := by
  classical
  exact inferInstance

/-- After mapping a component injectively and avoiding the removed
vertices, its size is bounded by the surviving part of the target
component. -/
theorem packingComponentVertices_card_le_of_injective_hom_avoiding
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {G : SimpleGraph A} {H : SimpleGraph B} (f : G →g H) (inj : Function.Injective f)
    (deleted : Finset B) (kept : ∀ a, f a ∉ deleted) (c : G.ConnectedComponent) :
    (packingComponentVertices G c).card ≤ (packingComponentVertices H (c.map f) \ deleted).card := by
  refine card_le_card_of_injOn f ?_ (fun _ _ _ _ eq => inj eq)
  intro a on
  have next := congrArg (ConnectedComponent.map f) (mem_packingComponentVertices.mp on)
  exact mem_sdiff.mpr ⟨mem_packingComponentVertices.mpr (by simpa only [ConnectedComponent.map_mk] using next),
    kept a⟩

private def pathIncidenceGraph_sublist_hom {I V : Type*} {paths kept : I → List V}
    (sub : ∀ i, (kept i).Sublist (paths i)) : pathIncidenceGraph kept →g pathIncidenceGraph paths :=
  Hom.ofLE (by
    rintro (a|u) (b|w) adj
    · exact adj
    · exact (sub a).subset adj
    · exact (sub b).subset adj
    · exact adj)

/-- Removing incidences can only remove marks. Map the occupied
row graph for the retained paths into the original one. -/
def markedRowGroupGraph_sublist_hom {I V : Type*} [DecidableEq V]
    {paths kept : I → List V} (sub : ∀ i, (kept i).Sublist (paths i)) (k : ℕ) (i : I) :
    markedRowGroupGraph kept k i →g markedRowGroupGraph paths k i where
  toFun x := ⟨x.val, List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp x.property))⟩
  map_rel' h := by
    refine ⟨fun eq => h.1 (Subtype.ext (congrArg (fun x : (paths i).toFinset => x.val) eq)),?_⟩
    let inc := pathIncidenceGraph_sublist_hom sub
    have inj : Function.Injective inc := fun _ _ eq => eq
    exact h.2.map_of_injective_hom inc inj

/-- Removing incidences can only remove marks. Map the occupied
degree graph for the retained paths into the original one. -/
def markedDegreeGroupGraph_sublist_hom {n p : ℕ}
    {paths kept : Fin p → List (Fin n)} (sub : ∀ i, (kept i).Sublist (paths i))
    (k : ℕ) (v : Fin n) : markedDegreeGroupGraph kept k v →g markedDegreeGroupGraph paths k v where
  toFun i := ⟨i.val, (mem_occurrences (marks := fun j => (paths j).toFinset)).mpr
    (List.mem_toFinset.mpr ((sub i.val).subset (List.mem_toFinset.mp
      ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp i.property))))⟩
  map_rel' h := by
    refine ⟨fun eq => h.1 (Subtype.ext (congrArg (fun x : occurrences (fun j => (paths j).toFinset) v => x.val) eq)),?_⟩
    let inc := pathIncidenceGraph_sublist_hom sub
    have inj : Function.Injective inc := fun _ _ eq => eq
    exact h.2.map_of_injective_hom inc inj


/-- Sum the excess over the target size across all components of a finite graph. -/
noncomputable def packingComponentOverflow {A : Type*} [Fintype A]
    (G : SimpleGraph A) (limit : ℕ) : ℕ :=
  ∑ c, ((packingComponentVertices G c).card - limit)

/-- Select a common set of vertices whose removal leaves at most the
target number of vertices in every original component. -/
theorem exists_packingComponent_overflow_mask {A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) (limit : ℕ) :
    ∃ drop : Finset A, drop.card ≤ packingComponentOverflow G limit ∧
      ∀ c, ((packingComponentVertices G c) \ drop).card ≤ limit := by
  classical
  choose remove removeSub removeCard using fun c : G.ConnectedComponent =>
    exists_subset_card_eq (Nat.sub_le (packingComponentVertices G c).card limit)
  let drop := univ.biUnion remove
  refine ⟨drop, ?_, ?_⟩
  · exact card_biUnion_le.trans_eq (sum_congr rfl (fun c _ => removeCard c))
  · intro c
    have remain : packingComponentVertices G c \ drop ⊆ packingComponentVertices G c \ remove c := by
      intro a ha
      obtain ⟨on, absent⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨on, fun cut => absent (mem_biUnion.mpr ⟨c, mem_univ _, cut⟩)⟩
    apply (card_le_card remain).trans
    rw [card_sdiff_of_subset (removeSub c), removeCard c]
    omega

/-- Charge the excess sizes of the local marked components on both sides.
The limits are sizes of whole components, so they may be smaller than the
degree and length widths used for packing. -/
noncomputable def markedCycleComponentOverflow {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k degreeLimit rowLimit : ℕ) : ℕ :=
  (∑ v, packingComponentOverflow (markedDegreeGroupGraph paths k v) degreeLimit) +
    (∑ i, packingComponentOverflow (markedRowGroupGraph paths k i) rowLimit)

/-- Use one mask of occupied incidences to fit both families of marked
components. The surviving graphs can split original components. -/
theorem exists_erase_marked_cycle_component_overflow {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k degreeLimit rowLimit : ℕ) :
    ∃ deleted : Finset (Fin p × Fin n),
      deleted ⊆ pieceIncidences paths univ ∧
      deleted.card ≤ markedCycleComponentOverflow paths k degreeLimit rowLimit ∧
      (∀ v c, (packingComponentVertices
        (markedDegreeGroupGraph (erasePieceIncidences paths deleted) k v) c).card ≤ degreeLimit) ∧
      (∀ i c, (packingComponentVertices
        (markedRowGroupGraph (erasePieceIncidences paths deleted) k i) c).card ≤ rowLimit) := by
  classical
  choose rowDrop rowLoss rowRoom using fun i : Fin p =>
    exists_packingComponent_overflow_mask (markedRowGroupGraph paths k i) rowLimit
  choose vertDrop vertLoss vertRoom using fun v : Fin n =>
    exists_packingComponent_overflow_mask (markedDegreeGroupGraph paths k v) degreeLimit
  let byRow : Finset (Fin p × Fin n) := univ.biUnion fun i =>
    (rowDrop i).image (fun v => (i, v.val))
  let byVert : Finset (Fin p × Fin n) := univ.biUnion fun v =>
    (vertDrop v).image (fun i => (i.val, v))
  let deleted := byRow ∪ byVert
  let kept := erasePieceIncidences paths deleted
  have count : deleted.card ≤ markedCycleComponentOverflow paths k degreeLimit rowLimit := calc
    _ ≤ byRow.card + byVert.card := card_union_le _ _
    _ ≤ (∑ i, (rowDrop i).card) + ∑ v, (vertDrop v).card :=
      Nat.add_le_add (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
        (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
    _ ≤ (∑ i, packingComponentOverflow (markedRowGroupGraph paths k i) rowLimit) +
          ∑ v, packingComponentOverflow (markedDegreeGroupGraph paths k v) degreeLimit :=
      Nat.add_le_add (sum_le_sum fun i _ => rowLoss i) (sum_le_sum fun v _ => vertLoss v)
    _ = _ := Nat.add_comm _ _
  have occupied : deleted ⊆ pieceIncidences paths univ := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨i, _, present⟩ := mem_biUnion.mp h
      obtain ⟨v, _, rfl⟩ := mem_image.mp present
      exact mem_pieceIncidences.mpr ⟨mem_univ _, List.mem_toFinset.mp v.property⟩
    · obtain ⟨v, _, present⟩ := mem_biUnion.mp h
      obtain ⟨i, _, rfl⟩ := mem_image.mp present
      exact mem_pieceIncidences.mpr ⟨mem_univ _, List.mem_toFinset.mp
        ((mem_occurrences (marks := fun j => (paths j).toFinset)).mp i.property)⟩
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  refine ⟨deleted, occupied, count, ?_, ?_⟩
  · intro v c
    let f := markedDegreeGroupGraph_sublist_hom sub k v
    have inj : Function.Injective f := fun _ _ eq =>
      Subtype.ext (congrArg (fun x : occurrences (fun i => (paths i).toFinset) v => x.val) eq)
    have avoid (j) : f j ∉ vertDrop v := by
      intro erased
      have on : v ∈ kept j.val := List.mem_toFinset.mp
        ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp j.property)
      apply (mem_erasePieceIncidences.mp on).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨v, mem_univ _, mem_image.mpr ⟨f j, erased, rfl⟩⟩)
    exact (packingComponentVertices_card_le_of_injective_hom_avoiding f inj _ avoid c).trans
      (vertRoom v (c.map f))
  · intro i c
    let f := markedRowGroupGraph_sublist_hom sub k i
    have inj : Function.Injective f := fun _ _ eq =>
      Subtype.ext (congrArg (fun x : (paths i).toFinset => x.val) eq)
    have avoid (v) : f v ∉ rowDrop i := by
      intro erased
      have on : v.val ∈ kept i := List.mem_toFinset.mp v.property
      apply (mem_erasePieceIncidences.mp on).2
      exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨f v, erased, rfl⟩⟩)
    exact (packingComponentVertices_card_le_of_injective_hom_avoiding f inj _ avoid c).trans
      (rowRoom i (c.map f))

/-- Charge the excess sizes of the original marked components against
the retained-mass condition at the original input widths. -/
theorem regularization_list_frozen_of_marked_component_overflow {n p k retention : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (charge : let M := ∑ i, (paths i).length
      8*(retention+2)*M + 9*retention*markedCycleComponentOverflow paths k ((4*M/n)/4) ((4*M/p)/4) ≤ 9*retention*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  obtain ⟨deleted, occupied, loss, degreeRoom, pathRoom⟩ :=
    exists_erase_marked_cycle_component_overflow paths k (D/4) (L/4)
  let kept := erasePieceIncidences paths deleted
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree := localOrderAdmissible_of_sublist simple sub allowed
  have mass : (∑ i, (kept i).length) + (pieceIncidences paths univ ∩ deleted).card = M :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  rw [inter_eq_right.mpr occupied] at mass
  change 8*(retention+2)*M +
    9*retention*markedCycleComponentOverflow paths k (D/4) (L/4) ≤ 9*retention*M at charge
  have scaledMass := congrArg (9*retention * ·) mass
  rw [Nat.mul_add] at scaledMass
  have scaledLoss := Nat.mul_le_mul_left (9*retention) loss
  exact regularization_list_frozen_of_small_original_marked_components_of_mass (M := M) kept
    keptSimple keptFree
    hn hp dense long (by omega) (by omega) degreeRoom pathRoom

/-- Small total overflow above one quarter of the input widths permits cleaning
at those same averages. All deletions are charged before trimming. -/
theorem regularization_list_frozen_of_small_marked_component_overflow {n p k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedCycleComponentOverflow paths k ((4*M/n)/4) ((4*M/p)/4) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_of_marked_component_overflow paths simple allowed hn hp dense long ?_
  dsimp only at small ⊢
  omega

/-- Transfer the overflow bound to distinct nonempty input and output
at cutoffs of at least two. -/
theorem regularization_literal_frozen_of_small_marked_component_overflow
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedCycleComponentOverflow paths k ((4*M/n)/4) ((4*M/p)/4) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,free,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 32)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense (by decide)
      (fun long => regularization_list_frozen_of_small_marked_component_overflow
        paths (fun i => (valid i).2) allowed hn hp dense long small)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,free,retained,upper,caps⟩

end OnlineReachabilityPreservers
