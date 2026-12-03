import OnlineReachabilityPreservers.HalfSixJointPatternCount
import OnlineReachabilityPreservers.ShortReturnSharedClipping

/-! Removing incidence leaves preserves the exact interval obstruction census
and costs at most one occupied cell per initially occupied row or label. -/

namespace OnlineReachabilityPreservers
open Finset

/-- Every occupied cell has a second cell in its row and at its vertex. -/
def HasIncidenceNeighbors {I V : Type*} (cells : Finset (I × V)) : Prop :=
  ∀ a ∈ cells, (∃ v, v ≠ a.2 ∧ (a.1,v) ∈ cells) ∧ (∃ i, i ≠ a.1 ∧ (i,a.2) ∈ cells)

/-- The incidence 2-core contains every subfamily with no occupied leaf.
Every removed cell can be charged to a row or vertex that became empty. -/
theorem exists_incidence_core {I V : Type*} [DecidableEq I] [DecidableEq V]
    (initial : Finset (I × V)) :
    ∃ core ⊆ initial, HasIncidenceNeighbors core ∧
      (∀ stable ⊆ initial, HasIncidenceNeighbors stable → stable ⊆ core) ∧
      initial.card + (core.image Prod.fst).card + (core.image Prod.snd).card ≤
        core.card + (initial.image Prod.fst).card + (initial.image Prod.snd).card := by
  classical
  refine Finset.strongInductionOn initial ?_
  intro cells ih
  by_cases stable : HasIncidenceNeighbors cells
  · exact ⟨cells,Subset.rfl,stable,fun _ inside _ => inside,le_rfl⟩
  obtain ⟨a,occupied,leaf⟩ : ∃ a ∈ cells,
      ¬ ((∃ v, v ≠ a.2 ∧ (a.1,v) ∈ cells) ∧ (∃ i, i ≠ a.1 ∧ (i,a.2) ∈ cells)) := by
    simpa only [HasIncidenceNeighbors, not_forall, not_imp, exists_prop] using stable
  let next := cells.erase a
  obtain ⟨core,inNext,regular,contains,count⟩ := ih next (erase_ssubset occupied)
  have nextSub : next ⊆ cells := erase_subset _ _
  have keepsStable (s : Finset (I × V)) (inside : s ⊆ cells) (good : HasIncidenceNeighbors s) :
      s ⊆ next := by
    intro b on
    refine mem_erase.mpr ⟨?_,inside on⟩
    intro eq
    obtain ⟨⟨v,neV,onV⟩,⟨i,neI,onI⟩⟩ := good a (eq ▸ on)
    exact leaf ⟨⟨v,neV,inside onV⟩,⟨i,neI,inside onI⟩⟩
  refine ⟨core,inNext.trans nextSub,regular,fun s on good => contains s (keepsStable s on good) good,?_⟩
  have rows : next.image Prod.fst ⊆ cells.image Prod.fst := image_subset_image nextSub
  have cols : next.image Prod.snd ⊆ cells.image Prod.snd := image_subset_image nextSub
  have lost : next.card + 1 = cells.card := card_erase_add_one occupied
  rcases not_and_or.mp leaf with row | col
  · have absent : a.1 ∉ next.image Prod.fst := by
      intro on
      obtain ⟨b,onB,same⟩ := mem_image.mp on
      have ne : b.2 ≠ a.2 := fun eq => (mem_erase.mp onB).1 (Prod.ext same eq)
      have inCells : (a.1,b.2) ∈ cells := by
        rw [← same]
        exact nextSub onB
      exact row ⟨b.2,ne,inCells⟩
    have less : (next.image Prod.fst).card < (cells.image Prod.fst).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨rows, fun eq =>
        absent (eq.symm ▸ mem_image_of_mem Prod.fst occupied)⟩)
    have other := card_le_card cols
    omega
  · have absent : a.2 ∉ next.image Prod.snd := by
      intro on
      obtain ⟨b,onB,same⟩ := mem_image.mp on
      have ne : b.1 ≠ a.1 := fun eq => (mem_erase.mp onB).1 (Prod.ext eq same)
      have inCells : (b.1,a.2) ∈ cells := by
        rw [← same]
        exact nextSub onB
      exact col ⟨b.1,ne,inCells⟩
    have less : (next.image Prod.snd).card < (cells.image Prod.snd).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨cols, fun eq =>
        absent (eq.symm ▸ mem_image_of_mem Prod.snd occupied)⟩)
    have other := card_le_card rows
    omega

/-- The incidence 2-core can be kept as ordered subrows. No interval
support pair is lost, and at most one cell is lost per original
row or available vertex label. -/
theorem exists_halfSixInterval_incidenceCore {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) :
    ∃ cut : Fin p → List (Fin n), (∀ i, (cut i).Sublist (paths i)) ∧
      HasIncidenceNeighbors (pieceIncidences cut univ) ∧
      halfSixIntervalRepairPairs cut = halfSixIntervalRepairPairs paths ∧
      (∑ i, (paths i).length) ≤ (∑ i, (cut i).length) + p + n := by
  classical
  let ground := pieceIncidences paths univ
  obtain ⟨core,inside,stable,maximal,bound⟩ := exists_incidence_core ground
  let deleted := ground \ core
  let cut := erasePieceIncidences paths deleted
  have sub := erasePieceIncidences_sublist paths deleted
  have occupied : pieceIncidences cut univ = core := by
    change pieceIncidences (erasePieceIncidences paths deleted) univ = _
    rw [pieceIncidences_erase]
    change ground \ (ground \ core) = core
    ext a
    constructor
    · intro survives
      by_contra absent
      exact (mem_sdiff.mp survives).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp survives).1, absent⟩)
    · intro on
      exact mem_sdiff.mpr ⟨inside on,fun gone => (mem_sdiff.mp gone).2 on⟩
  refine ⟨cut,sub,occupied.symm ▸ stable,?_,?_⟩
  · change halfSixIntervalRepairPairs (erasePieceIncidences paths deleted) = _
    rw [halfSixIntervalRepairPairs_erase paths simple]
    apply filter_eq_self.mpr
    intro pair on
    have insideGround := halfSixIntervalRepairPairs_supported on
    have pattern : pair.1 ∪ pair.2 ∈ halfSixIntervalRepairPatterns paths := by
      rw [halfSixIntervalRepairPatterns_eq_pair_unions]
      exact mem_image_of_mem _ on
    have kept := maximal (pair.1 ∪ pair.2) (union_subset insideGround.2.2.1 insideGround.2.2.2)
      (fun _ cell => halfSixIntervalRepairPatterns_corner_neighbors pattern cell)
    exact Finset.disjoint_left.mpr (fun _ here erased => (mem_sdiff.mp erased).2 (kept here))
  · have simpleCut (i : Fin p) := (sub i).nodup (simple i)
    have mass : ground.card = ∑ i, (paths i).length := by
      exact pieceIncidences_card simple univ
    have retained : core.card = ∑ i, (cut i).length := by
      rw [← occupied, pieceIncidences_card simpleCut univ]
    have rows : (ground.image Prod.fst).card ≤ p := by
      simpa only [Fintype.card_fin] using (card_le_univ (ground.image Prod.fst))
    have vertices : (ground.image Prod.snd).card ≤ n := by
      simpa only [Fintype.card_fin] using (card_le_univ (ground.image Prod.snd))
    rw [mass,retained] at bound
    omega

end OnlineReachabilityPreservers
