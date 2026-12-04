import OnlineReachabilityPreservers.HalfFiveTerminalPacking
import OnlineReachabilityPreservers.FrozenHalfFourConflicts

/-! Trim the marked supports at both widths by one incidence deletion
and then apply protected packing. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Sum the excess marked incidences at the specified degree and
length widths. A cell can contribute to both sides. -/
noncomputable def markedCycleSupportOverflow {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k D L : ℕ) : ℕ :=
  (∑ v, ((markedCycleProtectedVertexRows paths k v).card - D)) +
    (∑ i, ((markedCycleProtectedRowVertices paths k i).card - L))

private theorem mem_markedVertexRows {n p : ℕ} {paths : Fin p → List (Fin n)}
    {k : ℕ} {v : Fin n} {i : Fin p} :
    i ∈ markedCycleProtectedVertexRows paths k v ↔
      v ∈ paths i ∧ ∃ j, RootedCycleEdgePair (pathIncidenceGraph paths) (2*k) (.inr v)
        s(Sum.inr v,Sum.inl i) s(Sum.inr v,Sum.inl j) := by
  classical
  simp only [markedCycleProtectedVertexRows,mem_filter,mem_occurrences,List.mem_toFinset]

private theorem exists_overflow_removal {X : Type*} [DecidableEq X] (s : Finset X) (limit : ℕ) :
    ∃ erased ⊆ s, erased.card = s.card - limit ∧ (s \ erased).card ≤ limit := by
  obtain ⟨erased,sub,card⟩ := exists_subset_card_eq (Nat.sub_le s.card limit)
  refine ⟨erased,sub,card,?_⟩
  rw [card_sdiff_of_subset sub,card]
  omega

/-- A single incidence deletion reduces both marked supports to their
widths. Its size is bounded by the sum of the original overflows. -/
theorem exists_erase_marked_cycle_support_overflow {n p : ℕ}
    (paths : Fin p → List (Fin n)) (k D L : ℕ) :
    ∃ deleted : Finset (Fin p × Fin n),
      deleted.card ≤ markedCycleSupportOverflow paths k D L ∧
      (∀ v, (markedCycleProtectedVertexRows (erasePieceIncidences paths deleted) k v).card ≤ D) ∧
      (∀ i, (markedCycleProtectedRowVertices (erasePieceIncidences paths deleted) k i).card ≤ L) := by
  classical
  choose rowDrop rowSub rowCard rowRoom using
    fun i : Fin p => exists_overflow_removal (markedCycleProtectedRowVertices paths k i) L
  choose vertDrop vertSub vertCard vertRoom using
    fun v : Fin n => exists_overflow_removal (markedCycleProtectedVertexRows paths k v) D
  let byRow : Finset (Fin p × Fin n) := univ.biUnion fun i => (rowDrop i).image (Prod.mk i)
  let byVert : Finset (Fin p × Fin n) := univ.biUnion fun v => (vertDrop v).image fun i => (i,v)
  let deleted := byRow ∪ byVert
  let kept := erasePieceIncidences paths deleted
  have rowLoss : byRow.card ≤ ∑ i, (rowDrop i).card := by
    apply card_biUnion_le.trans
    exact sum_le_sum (fun _ _ => card_image_le)
  have vertLoss : byVert.card ≤ ∑ v, (vertDrop v).card := by
    apply card_biUnion_le.trans
    exact sum_le_sum (fun _ _ => card_image_le)
  have loss : deleted.card ≤ markedCycleSupportOverflow paths k D L := calc
    _ ≤ byRow.card + byVert.card := card_union_le _ _
    _ ≤ (∑ i, (rowDrop i).card) + ∑ v, (vertDrop v).card := Nat.add_le_add rowLoss vertLoss
    _ = _ := by simp [markedCycleSupportOverflow,rowCard,vertCard,Nat.add_comm]
  have incl : pathIncidenceGraph kept ≤ pathIncidenceGraph paths := by
    rintro (i|v) (j|w) h
    · exact h
    · exact (mem_erasePieceIncidences.mp h).1
    · exact (mem_erasePieceIncidences.mp h).1
    · exact h
  let project : pathIncidenceGraph kept →g pathIncidenceGraph paths := Hom.ofLE incl
  have inj : Function.Injective project := fun _ _ eq => eq
  refine ⟨deleted,loss,?_,?_⟩
  · intro v
    refine (card_le_card ?_).trans (vertRoom v)
    intro i on
    obtain ⟨present,j,pair⟩ := mem_markedVertexRows.mp on
    have keptOn := mem_erasePieceIncidences.mp present
    refine mem_sdiff.mpr ⟨mem_markedVertexRows.mpr ⟨keptOn.1,j,?_⟩,?_⟩
    · exact pair.map_of_injective_hom project inj
    · intro no
      apply keptOn.2
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr ⟨i,no,rfl⟩⟩)
  · intro i
    refine (card_le_card ?_).trans (rowRoom i)
    intro v on
    obtain ⟨present,w,pair⟩ := mem_markedCycleProtectedRowVertices.mp on
    have keptOn := mem_erasePieceIncidences.mp present
    refine mem_sdiff.mpr ⟨mem_markedCycleProtectedRowVertices.mpr ⟨keptOn.1,w,?_⟩,?_⟩
    · exact pair.map_of_injective_hom project inj
    · intro no
      apply keptOn.2
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨v,no,rfl⟩⟩)

/-- Charge the total marked overflow against the retained-mass
condition at the widths of the input. -/
theorem regularization_list_frozen_of_marked_overflow {n p k retention : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (charge : let M := ∑ i, (paths i).length
      8*(retention+2)*M + 9*retention*markedCycleSupportOverflow paths k (4*M/n) (4*M/p) ≤ 9*retention*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  obtain ⟨deleted,loss,degreeRoom,pathRoom⟩ :=
    exists_erase_marked_cycle_support_overflow paths k D L
  let kept := erasePieceIncidences paths deleted
  have sub (i : Fin p) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i : Fin p) : (kept i).Nodup := (sub i).nodup (simple i)
  have keptFree := localOrderAdmissible_of_sublist simple sub allowed
  have mass : (∑ i, (kept i).length) + (pieceIncidences paths univ ∩ deleted).card = M :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  have charged : (pieceIncidences paths univ ∩ deleted).card ≤ markedCycleSupportOverflow paths k D L :=
    (card_le_card inter_subset_right).trans loss
  change 8*(retention+2)*M + 9*retention*markedCycleSupportOverflow paths k D L ≤ 9*retention*M at charge
  have scaledMass := congrArg (9*retention * ·) mass
  rw [Nat.mul_add] at scaledMass
  have scaledLoss := Nat.mul_le_mul_left (9*retention) charged
  exact regularization_list_frozen_of_small_marked_supports_of_mass (M := M) keptSimple keptFree
    hn hp dense long (by omega) (by omega) degreeRoom pathRoom

/-- Small total overflow at the widths of the input permits cleaning
at those same averages. All deletions are charged before trimming. -/
theorem regularization_list_frozen_of_small_marked_overflow {n p k : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedCycleSupportOverflow paths k (4*M/n) (4*M/p) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_of_marked_overflow paths simple allowed hn hp dense long ?_
  dsimp only at small ⊢
  omega

/-- Transfer the overflow bound to distinct nonempty input and output
at cutoffs of at least two. -/
theorem regularization_literal_frozen_of_small_marked_overflow
    {n p k : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedCycleSupportOverflow paths k (4*M/n) (4*M/p) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,free,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (retention := 32)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense (by decide)
      (fun long => regularization_list_frozen_of_small_marked_overflow
        paths (fun i => (valid i).2) allowed hn hp dense long small)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,free,retained,upper,caps⟩

end OnlineReachabilityPreservers
