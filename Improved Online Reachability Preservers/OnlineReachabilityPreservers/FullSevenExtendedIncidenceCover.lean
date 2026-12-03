import OnlineReachabilityPreservers.FullSevenSequentialRepair

/-! A return extension can be interrupted on either detour row as well as either endpoint row. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

section
variable {I J V : Type*} [DecidableEq J] [LinearOrder V]

/-- The four comparisons of an extended crossed return use eight
piece–vertex incidences. The closing comparison belongs to the fixed
original path and is therefore independent of the mask. -/
def extendedCrossedReturnIncidences (i j a c : J) (u x z y w : V) : Finset (J × V) :=
  {(i,u),(i,x),(a,x),(a,z),(c,z),(c,y),(j,y),(j,w)}

/-- Hit the occupied incidences of every extended crossed return. -/
def ExtendedCrossedReturnIncidenceCover (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (deleted : Finset (J × V)) : Prop :=
  ∀ ⦃i j a c u x z y w⦄, i ≠ j → parent i = parent j →
    parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
    Before pieces i u x → Before pieces a x z → Before pieces c z y →
    Before pieces j y w → Before paths (parent i) w u →
    (extendedCrossedReturnIncidences i j a c u x z y w ∩ deleted).Nonempty

/-- The cover condition is exact for the extended-return test. In
particular, interrupting an interior detour is sufficient. -/
theorem noExtendedCrossedTwoStepReturn_iff_incidence_cover
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (simple : ∀ j, (pieces j).Nodup) (deleted : Finset (J × V)) :
    NoExtendedCrossedTwoStepReturn paths (erasePieceIncidences pieces deleted) parent ↔
      ExtendedCrossedReturnIncidenceCover paths pieces parent deleted := by
  let kept := erasePieceIncidences pieces deleted
  have lift {t x y} (h : Before kept t x y) : Before pieces t x y :=
    listBefore_of_sublist (simple t) (erasePieceIncidences_sublist _ _ _) h
  constructor
  · intro forbid i j a c u x z y w apart same aOther cOther distinct left first last right closes
    by_contra uncovered
    have keep {t v} (on : v ∈ pieces t) (supported : (t,v) ∈ extendedCrossedReturnIncidences i j a c u x z y w) :
        v ∈ kept t := by
      refine mem_erasePieceIncidences.mpr ⟨on,fun h => uncovered ⟨(t,v),mem_inter.mpr ⟨supported,h⟩⟩⟩
    have keepStep {t v z'} (h : Before pieces t v z')
        (l : (t,v) ∈ extendedCrossedReturnIncidences i j a c u x z y w)
        (r : (t,z') ∈ extendedCrossedReturnIncidences i j a c u x z y w) : Before kept t v z' :=
      (listBefore_sublist_iff (simple t) (erasePieceIncidences_sublist _ _ _)
        (keep h.1 l) (keep h.2.1 r)).mpr h
    exact forbid apart same aOther cOther distinct
      (keepStep left (by simp [extendedCrossedReturnIncidences]) (by simp [extendedCrossedReturnIncidences]))
      (keepStep first (by simp [extendedCrossedReturnIncidences]) (by simp [extendedCrossedReturnIncidences]))
      (keepStep last (by simp [extendedCrossedReturnIncidences]) (by simp [extendedCrossedReturnIncidences]))
      (keepStep right (by simp [extendedCrossedReturnIncidences]) (by simp [extendedCrossedReturnIncidences]))
      closes
  · intro covers i j a c u x z y w apart same aOther cOther distinct left first last right closes
    obtain ⟨mark,h⟩ := covers apart same aOther cOther distinct
      (lift left) (lift first) (lift last) (lift right) closes
    obtain ⟨supported,deletedMark⟩ := mem_inter.mp h
    simp only [extendedCrossedReturnIncidences,mem_insert,mem_singleton] at supported
    rcases supported with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (mem_erasePieceIncidences.mp left.1).2 deletedMark
    · exact (mem_erasePieceIncidences.mp left.2.1).2 deletedMark
    · exact (mem_erasePieceIncidences.mp first.1).2 deletedMark
    · exact (mem_erasePieceIncidences.mp first.2.1).2 deletedMark
    · exact (mem_erasePieceIncidences.mp last.1).2 deletedMark
    · exact (mem_erasePieceIncidences.mp last.2.1).2 deletedMark
    · exact (mem_erasePieceIncidences.mp right.1).2 deletedMark
    · exact (mem_erasePieceIncidences.mp right.2.1).2 deletedMark

/-- The two incidence cover conditions suffice on separated pieces,
where nestings cannot occur. The same deletion may serve both covers. -/
theorem fullSevenReturnErasureSafe_of_incidence_covers
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (simple : ∀ j, (pieces j).Nodup)
    (separated : ∀ ⦃i j⦄, i ≠ j → parent i = parent j →
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) x y) ∨
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) y x))
    (deleted : Finset (J × V))
    (opposite : CrossedOppositeIncidenceCover paths pieces parent deleted)
    (extension : ExtendedCrossedReturnIncidenceCover paths pieces parent deleted) :
    FullSevenReturnErasureSafe paths pieces parent deleted := by
  refine ⟨(noCrossedParentReturnUpTo_one_iff_incidence_cover simple deleted).mpr opposite,
    (noExtendedCrossedTwoStepReturn_iff_incidence_cover simple deleted).mpr extension,?_⟩
  intro i j a c u s t v z apart same _ _ _ arc river first last _
  have original {b x y} (h : Before (erasePieceIncidences pieces deleted) b x y) : Before pieces b x y :=
    listBefore_of_sublist (simple b) (erasePieceIncidences_sublist _ _ _) h
  rcases separated apart same with earlier | later
  · exact lt_asymm (earlier (original arc).2.1 (original river).2.1).2.2 last.2.2
  · exact lt_asymm (later (original arc).1 (original river).1).2.2 first.2.2

end

/-- An occupied mask that hits both kinds of returns at the original
width gives a full-seven witness within the two original budgets and caps. -/
theorem regularization_list_frozen_full_seven_of_contiguous_incidence_covers {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (budget : let M := ∑ i, (paths i).length
      let pieces := splitListPaths paths (4*M/p)
      ∃ deleted : Finset (_ × Fin n),
        CrossedOppositeIncidenceCover paths pieces Sigma.fst deleted ∧
        ExtendedCrossedReturnIncidenceCover paths pieces Sigma.fst deleted ∧
        (pieceIncidences pieces univ ∩ deleted).card ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_full_seven_of_contiguous_erasure paths simple free hn hp dense long ?_
  let width := 4*(∑ i, (paths i).length)/p
  let pieces := splitListPaths paths width
  let J := ListBlockIndex paths width
  obtain ⟨deleted,opposite,extension,paid⟩ := budget
  have simplePieces (i : J) : (pieces i).Nodup := List.filter_sublist.nodup (simple i.fst)
  have safe := fullSevenReturnErasureSafe_of_incidence_covers simplePieces
    (fun {_ _} apart same => (listBlocks_ordered paths width apart same).imp id
      (fun backward {_ _} x y => backward y x)) deleted opposite extension
  have repaired := fullBridgeFree_after_seven_return_erasure (fun i : J => i.fst) simplePieces
    (fun {_ _ _} => splitPath_step simple) (fun {_ _ _} => splitListPaths_disjoint) free deleted safe
  exact ⟨deleted,repaired,paid⟩

/-- The same joint cover also yields a distinct nonempty witness. -/
theorem regularization_literal_frozen_full_seven_of_contiguous_incidence_covers {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i ≠ [])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) 7)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (budget : let M := ∑ i, (paths i).length
      let pieces := splitListPaths paths (4*M/p)
      ∃ deleted : Finset (_ × Fin n),
        CrossedOppositeIncidenceCover paths pieces Sigma.fst deleted ∧
        ExtendedCrossedReturnIncidenceCover paths pieces Sigma.fst deleted ∧
        (pieceIncidences pieces univ ∩ deleted).card ≤ M/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_contiguous_incidence_covers paths simple free hn hp dense long budget

end OnlineReachabilityPreservers
