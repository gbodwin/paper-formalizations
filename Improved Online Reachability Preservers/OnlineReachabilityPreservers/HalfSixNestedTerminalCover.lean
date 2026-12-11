import OnlineReachabilityPreservers.CyclicSplits
import OnlineReachabilityPreservers.MarkedComponentQuarterOutput

/-! Erase the river terminals exposed by the earlier right-return test. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

section

variable {I J V : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder V] [Fintype J] [Fintype V]

/-- The river piece and the earlier final arc of a nested right return
both occupy its terminal. Either incidence can break the return. -/
def EarlierNestedReturnTerminalPair (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (j c : J) (t : V) : Prop :=
  ∃ (i a : J) (u s v z : V), i ≠ j ∧ parent i = parent j ∧
    parent i ≠ parent a ∧ parent i ≠ parent c ∧ parent a ≠ parent c ∧
    Before pieces i u v ∧ Before pieces j s t ∧
    Before paths (parent i) u s ∧ Before paths (parent i) t v ∧
    Before pieces a v z ∧ Before pieces c z t ∧ c < j

/-- A terminal that can be hit in its river piece. -/
def EarlierNestedRiverTerminal (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (j : J) (t : V) : Prop :=
  ∃ c, EarlierNestedReturnTerminalPair paths pieces parent j c t

/-- The outer path starts at its first vertex, and the inner start is
the immediate predecessor of the proposed river terminal. -/
def EarlierNestedReturnTerminalPairAtBoundaryRanks
    (paths : I → List V) (pieces : J → List V) (parent : J → I) (j c : J) (t : V) : Prop :=
  ∃ (i a : J) (u s v z : V), i ≠ j ∧ parent i = parent j ∧
    parent i ≠ parent a ∧ parent i ≠ parent c ∧ parent a ≠ parent c ∧
    (pieces i)[0]? = some u ∧ (pieces j)[(pieces j).idxOf t - 1]? = some s ∧
    Before pieces i u v ∧ Before pieces j s t ∧
    Before paths (parent i) u s ∧ Before paths (parent i) t v ∧
    Before pieces a v z ∧ Before pieces c z t ∧ c < j

omit [LinearOrder I] [Fintype J] [Fintype V] in
/-- There is no need to search over both left endpoints. For fixed right
ends, moving the outer start earlier and the inner start later keeps
the strict nesting comparison in the parent. -/
theorem earlierNestedReturnTerminalPair_iff_boundary_ranks
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (j c : J) (t : V) :
    EarlierNestedReturnTerminalPair paths pieces parent j c t ↔
      EarlierNestedReturnTerminalPairAtBoundaryRanks paths pieces parent j c t := by
  constructor
  · rintro ⟨i,a,u,s,v,z,apart,same,ia,ic,ac,outer,inner,start,stop,first,last,earlier⟩
    have headBound : 0 < (pieces i).length :=
      Nat.zero_lt_of_lt (List.idxOf_lt_length_of_mem outer.2.1)
    have tBound : (pieces j).idxOf t < (pieces j).length := List.idxOf_lt_length_of_mem inner.2.1
    have predBound : (pieces j).idxOf t - 1 < (pieces j).length := by omega
    let u₀ := (pieces i)[0]'headBound
    let s₁ := (pieces j)[(pieces j).idxOf t - 1]'predBound
    have headMem : u₀ ∈ pieces i := List.getElem_mem headBound
    have predMem : s₁ ∈ pieces j := List.getElem_mem predBound
    have headRank : (pieces i).idxOf u₀ = 0 := (simple i).idxOf_getElem _ headBound
    have predRank : (pieces j).idxOf s₁ = (pieces j).idxOf t - 1 :=
      (simple j).idxOf_getElem _ predBound
    have outerStep : Before pieces i u₀ v :=
      ⟨headMem,outer.2.1,by rw [headRank]; exact Nat.zero_lt_of_lt outer.2.2⟩
    have innerStep : Before pieces j s₁ t :=
      ⟨predMem,inner.2.1,by rw [predRank]; have := inner.2.2; omega⟩
    have firstAdjust : Before paths (parent i) u₀ s := by
      rcases Nat.eq_zero_or_pos ((pieces i).idxOf u) with zero | pos
      · have equal : u₀ = u := (List.idxOf_inj headMem).mp (headRank.trans zero.symm)
        exact equal.symm ▸ start
      · have headToU : Before pieces i u₀ u := ⟨headMem,outer.1,by rwa [headRank]⟩
        have proj := steps headToU
        exact ⟨proj.1,start.2.1,proj.2.2.trans start.2.2⟩
    have startAdjust : Before paths (parent i) u₀ s₁ := by
      rcases le_iff_lt_or_eq.mp (show (pieces j).idxOf s ≤ (pieces j).idxOf s₁ by
        rw [predRank]; have := inner.2.2; omega) with before | equal
      · have sToPred : Before pieces j s s₁ := ⟨inner.1,predMem,before⟩
        have proj : Before paths (parent i) s s₁ := same.symm ▸ steps sToPred
        exact ⟨firstAdjust.1,proj.2.1,firstAdjust.2.2.trans proj.2.2⟩
      · have equal' : s = s₁ := (List.idxOf_inj inner.1).mp equal
        exact equal' ▸ firstAdjust
    exact ⟨i,a,u₀,s₁,v,z,apart,same,ia,ic,ac,
      List.getElem?_eq_getElem headBound, List.getElem?_eq_getElem predBound,
      outerStep,innerStep,startAdjust,stop,first,last,earlier⟩
  · rintro ⟨i,a,u,s,v,z,apart,same,ia,ic,ac,_,_,outer,inner,start,stop,first,last,earlier⟩
    exact ⟨i,a,u,s,v,z,apart,same,ia,ic,ac,outer,inner,start,stop,first,last,earlier⟩

/-- Count an exposed terminal once even if it supports more than one return. -/
noncomputable def earlierNestedRiverTerminals (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Finset (J × V) := by
  classical
  exact (pieceIncidences pieces univ).filter fun x => EarlierNestedRiverTerminal paths pieces parent x.1 x.2

/-- A terminal that can be hit on the last arc of the return. -/
noncomputable def earlierNestedReturnArcTerminals (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Finset (J × V) := by
  classical
  exact (pieceIncidences pieces univ).filter fun x =>
    ∃ j, EarlierNestedReturnTerminalPair paths pieces parent j x.1 x.2

omit [LinearOrder I] in
/-- All exposed river incidences form a cover. -/
theorem earlierNestedRiverTerminals_cover (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (j c : J) (t : V) (edge : EarlierNestedReturnTerminalPair paths pieces parent j c t) :
    (j,t) ∈ earlierNestedRiverTerminals paths pieces parent := by
  classical
  obtain ⟨i,a,u,s,v,z,apart,same,ia,ic,ac,outer,inner,start,stop,first,last,earlier⟩ := edge
  exact mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ j,inner.2.1⟩,
    ⟨c,i,a,u,s,v,z,apart,same,ia,ic,ac,outer,inner,start,stop,first,last,earlier⟩⟩

omit [LinearOrder I] in
/-- All exposed final-return incidences also form a cover. Several
different river pieces can charge the same final incidence. -/
theorem earlierNestedReturnArcTerminals_cover (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (j c : J) (t : V) (edge : EarlierNestedReturnTerminalPair paths pieces parent j c t) :
    (c,t) ∈ earlierNestedReturnArcTerminals paths pieces parent := by
  classical
  obtain ⟨i,a,u,s,v,z,apart,same,ia,ic,ac,outer,inner,start,stop,first,last,earlier⟩ := edge
  exact mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ c,last.2.1⟩,
    ⟨j,i,a,u,s,v,z,apart,same,ia,ic,ac,outer,inner,start,stop,first,last,earlier⟩⟩

omit [LinearOrder I] in
theorem mem_earlierNestedReturnArcTerminals {paths : I → List V} {pieces : J → List V}
    {parent : J → I} {c : J} {t : V} :
    (c,t) ∈ earlierNestedReturnArcTerminals paths pieces parent ↔
      ∃ j, EarlierNestedReturnTerminalPair paths pieces parent j c t := by
  classical
  constructor
  · intro on
    exact (mem_filter.mp on).2
  · rintro ⟨j,edge⟩
    exact earlierNestedReturnArcTerminals_cover paths pieces parent j c t edge

omit [LinearOrder I] in
/-- Using the cheaper of the two endpoint sets gives a valid cover
supported on actual incidences. -/
theorem exists_earlier_nested_terminal_cover (paths : I → List V) (pieces : J → List V)
    (parent : J → I) :
    ∃ deleted ⊆ pieceIncidences pieces univ,
      deleted.card = min (earlierNestedRiverTerminals paths pieces parent).card
        (earlierNestedReturnArcTerminals paths pieces parent).card ∧
      ∀ j c t, EarlierNestedReturnTerminalPair paths pieces parent j c t →
        (j,t) ∈ deleted ∨ (c,t) ∈ deleted := by
  classical
  rcases le_total (earlierNestedRiverTerminals paths pieces parent).card
      (earlierNestedReturnArcTerminals paths pieces parent).card with left | right
  · exact ⟨_,filter_subset _ _,(min_eq_left left).symm,
      fun j c t edge => Or.inl (earlierNestedRiverTerminals_cover paths pieces parent j c t edge)⟩
  · exact ⟨_,filter_subset _ _,(min_eq_right right).symm,
      fun j c t edge => Or.inr (earlierNestedReturnArcTerminals_cover paths pieces parent j c t edge)⟩

/-- A terminal cover only needs cohabitation of the original corner
pairs whose incidences survive its erasure. -/
theorem halfSix_erase_nested_terminal_cover_of_surviving_three_bridge_corners {paths : I → List V} {pieces : J → List V}
    (parent : J → I) (mono : Monotone parent) (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      Before paths (parent i) x y → Before pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (Before paths) 6)
    (deleted : Finset (J × V))
    (cohabit : ∀ (old : Bridge (Before paths) 1) ⦃i j : J⦄, parent i = parent j →
      ((parent i = old.river ∧ old.vertex 0 ∈ erasePieceIncidences pieces deleted i ∧ old.vertex 2 ∈ erasePieceIncidences pieces deleted j) ∨
        (parent i = old.arc 0 ∧ old.vertex 0 ∈ erasePieceIncidences pieces deleted i ∧ old.vertex 1 ∈ erasePieceIncidences pieces deleted j) ∨
        (parent i = old.arc 1 ∧ old.arc 1 < old.arc 0 ∧
          old.vertex 1 ∈ erasePieceIncidences pieces deleted i ∧ old.vertex 2 ∈ erasePieceIncidences pieces deleted j)) →
      i = j)
    (cover : ∀ j c t, EarlierNestedReturnTerminalPair paths pieces parent j c t →
      (j,t) ∈ deleted ∨ (c,t) ∈ deleted) :
    let kept := erasePieceIncidences pieces deleted
    HalfBridgeFree (Before kept) 6 ∧
      (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card = ∑ i, (pieces i).length := by
  classical
  dsimp only
  let kept := erasePieceIncidences pieces deleted
  have sub (i : J) : (kept i).Sublist (pieces i) := erasePieceIncidences_sublist pieces deleted i
  have lift {i x y} (step : Before kept i x y) : Before pieces i x y :=
    listBefore_of_sublist (simple i) (sub i) step
  refine ⟨?_, ?_⟩
  · refine halfSixFree_of_cohabiting_three_bridge_corners_and_earlier_nested_right_return_test parent mono
      (fun {_ _ _} h => steps (lift h))
      (fun {_ _ _} apart same left right => disjoint apart same ((sub _).subset left) ((sub _).subset right))
      (fun {_ _ _ _ _} same diff forward back left right =>
        together same diff forward (lift back) ((sub _).subset left) ((sub _).subset right))
      half cohabit ?_
    intro i j a c u s t v z apart same ia ic ac outer inner start stop first last earlier
    have edge : EarlierNestedReturnTerminalPair paths pieces parent j c t :=
      ⟨i,a,u,s,v,z,apart,same,ia,ic,ac,lift outer,lift inner,start,stop,lift first,lift last,earlier⟩
    rcases cover j c t edge with atRiver | atReturn
    · exact (mem_erasePieceIncidences.mp inner.2.1).2 atRiver
    · exact (mem_erasePieceIncidences.mp last.2.1).2 atReturn
  · exact erasePieceIncidences_mass_add_loss simple univ deleted

/-- Terminal cover erasure preserves half-six exclusion when siblings
keep the relevant original three-bridge corner pairs together. -/
theorem halfSix_erase_nested_terminal_cover_of_cohabiting_three_bridge_corners {paths : I → List V} {pieces : J → List V}
    (parent : J → I) (mono : Monotone parent) (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      Before paths (parent i) x y → Before pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (Before paths) 6)
    (cohabit : ∀ (old : Bridge (Before paths) 1) ⦃i j : J⦄, parent i = parent j →
      ((parent i = old.river ∧ old.vertex 0 ∈ pieces i ∧ old.vertex 2 ∈ pieces j) ∨
        (parent i = old.arc 0 ∧ old.vertex 0 ∈ pieces i ∧ old.vertex 1 ∈ pieces j) ∨
        (parent i = old.arc 1 ∧ old.arc 1 < old.arc 0 ∧
          old.vertex 1 ∈ pieces i ∧ old.vertex 2 ∈ pieces j)) →
      i = j)
    (deleted : Finset (J × V))
    (cover : ∀ j c t, EarlierNestedReturnTerminalPair paths pieces parent j c t →
      (j,t) ∈ deleted ∨ (c,t) ∈ deleted) :
    let kept := erasePieceIncidences pieces deleted
    HalfBridgeFree (Before kept) 6 ∧
      (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card = ∑ i, (pieces i).length := by
  refine halfSix_erase_nested_terminal_cover_of_surviving_three_bridge_corners parent mono simple
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together)
    half deleted ?_ cover
  intro old i j same role
  apply cohabit old same
  rcases role with ⟨r,x,z⟩ | ⟨a,x,y⟩ | ⟨a,early,y,z⟩
  · exact Or.inl ⟨r,(mem_erasePieceIncidences.mp x).1,(mem_erasePieceIncidences.mp z).1⟩
  · exact Or.inr (Or.inl ⟨a,(mem_erasePieceIncidences.mp x).1,(mem_erasePieceIncidences.mp y).1⟩)
  · exact Or.inr (Or.inr ⟨a,early,(mem_erasePieceIncidences.mp y).1,(mem_erasePieceIncidences.mp z).1⟩)

/-- A terminal cover preserves half-six exclusion when the split keeps
each old river, first arc, and earlier final arc in at most one piece. -/
theorem halfSix_erase_nested_terminal_cover_of_intact_three_bridge_roles {paths : I → List V} {pieces : J → List V}
    (parent : J → I) (mono : Monotone parent) (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      Before paths (parent i) x y → Before pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (Before paths) 6)
    (intact : ∀ (old : Bridge (Before paths) 1) ⦃i j : J⦄,
      parent i = parent j → (parent i = old.river ∨ parent i = old.arc 0 ∨
        (parent i = old.arc 1 ∧ old.arc 1 < old.arc 0)) →
      pieces i ≠ [] → pieces j ≠ [] → i = j)
    (deleted : Finset (J × V))
    (cover : ∀ j c t, EarlierNestedReturnTerminalPair paths pieces parent j c t →
      (j,t) ∈ deleted ∨ (c,t) ∈ deleted) :
    let kept := erasePieceIncidences pieces deleted
    HalfBridgeFree (Before kept) 6 ∧
      (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card = ∑ i, (pieces i).length := by
  refine halfSix_erase_nested_terminal_cover_of_cohabiting_three_bridge_corners parent mono simple
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half ?_ deleted cover
  intro old i j same role
  rcases role with ⟨r,x,z⟩ | ⟨a,x,y⟩ | ⟨a,earlier,y,z⟩
  · exact intact old same (Or.inl r) (List.ne_nil_of_mem x) (List.ne_nil_of_mem z)
  · exact intact old same (Or.inr (Or.inl a)) (List.ne_nil_of_mem x) (List.ne_nil_of_mem y)
  · exact intact old same (Or.inr (Or.inr ⟨a,earlier⟩)) (List.ne_nil_of_mem y) (List.ne_nil_of_mem z)

/-- For an opposite-safe split of half-six-free paths with at most one nonempty
piece per full-three participant, a terminal cover preserves exclusion after erasure. -/
theorem halfSix_erase_nested_terminal_cover_of_intact_three_bridge_rows {paths : I → List V} {pieces : J → List V}
    (parent : J → I) (mono : Monotone parent) (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      Before paths (parent i) x y → Before pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (Before paths) 6)
    (intact : ∀ (old : Bridge (Before paths) 1) ⦃i j : J⦄,
      parent i = parent j → (parent i = old.river ∨ ∃ a, parent i = old.arc a) →
      pieces i ≠ [] → pieces j ≠ [] → i = j)
    (deleted : Finset (J × V))
    (cover : ∀ j c t, EarlierNestedReturnTerminalPair paths pieces parent j c t →
      (j,t) ∈ deleted ∨ (c,t) ∈ deleted) :
    let kept := erasePieceIncidences pieces deleted
    HalfBridgeFree (Before kept) 6 ∧
      (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card = ∑ i, (pieces i).length := by
  refine halfSix_erase_nested_terminal_cover_of_intact_three_bridge_roles parent mono simple
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half
    (fun old {_ _} same role left right => intact old same ?_ left right) deleted cover
  rcases role with river | first | ⟨last, _⟩
  · exact Or.inl river
  · exact Or.inr ⟨0, first⟩
  · exact Or.inr ⟨1, last⟩

/-- Full-three exclusion in the parents makes the intact-row test
automatic. A terminal cover then restores half-six exclusion. -/
theorem halfSix_erase_nested_terminal_cover {paths : I → List V} {pieces : J → List V}
    (parent : J → I) (mono : Monotone parent) (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      Before paths (parent i) x y → Before pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (Before paths) 6) (three : BridgeFree (Before paths) 3)
    (deleted : Finset (J × V))
    (cover : ∀ j c t, EarlierNestedReturnTerminalPair paths pieces parent j c t →
      (j,t) ∈ deleted ∨ (c,t) ∈ deleted) :
    let kept := erasePieceIncidences pieces deleted
    HalfBridgeFree (Before kept) 6 ∧
      (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card = ∑ i, (pieces i).length :=
  halfSix_erase_nested_terminal_cover_of_intact_three_bridge_rows parent mono simple
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half
    (fun old {_ _} _ _ _ _ => ((three (by decide)).false old).elim) deleted cover

/-- When the supplied pieces fit the original budgets, upper widths and
available mass, charge their actual nested terminals and the quarter-width
peeling costs. The resulting caps refer to the witness's own averages. -/
theorem regularization_list_output_average_half_six_of_nested_terminal_cover
    {paths : I → List V} (pieces : J → List V) (parent : J → I)
    (mono : Monotone parent) (simple : ∀ i, (pieces i).Nodup)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      Before paths (parent i) x y → Before pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (Before paths) 6) (three : BridgeFree (Before paths) 3)
    (deleted : Finset (J × V)) (cover : ∀ j c t, EarlierNestedReturnTerminalPair paths pieces parent j c t →
      (j,t) ∈ deleted ∨ (c,t) ∈ deleted)
    {n p D L M R : ℕ} (nFit : Fintype.card V ≤ n) (pFit : Fintype.card J ≤ p)
    (width : ∀ i, (pieces i).length ≤ L)
    (degree : ∀ v, (occurrences (fun i => (pieces i).toFinset) v).card ≤ D)
    (upper : (∑ i, (pieces i).length) ≤ M)
    (paid : (M:ℝ) + (R:ℝ)*((pieceIncidences pieces univ ∩ deleted).card +
      (D:ℝ)/4 * Fintype.card V + (L:ℝ)/4 * Fintype.card J) ≤ (R:ℝ)*(∑ i, (pieces i).length : ℕ)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ R*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let E := (pieceIncidences pieces univ ∩ deleted).card
  let kept := erasePieceIncidences pieces deleted
  have sub (i : J) : (kept i).Sublist (pieces i) := erasePieceIncidences_sublist pieces deleted i
  have keptSimple (i : J) : (kept i).Nodup := (sub i).nodup (simple i)
  obtain ⟨safe, mass⟩ := halfSix_erase_nested_terminal_cover parent mono simple
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half three deleted cover
  have keptDegree (v : V) : (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    apply le_trans (card_le_card (show occurrences (fun i => (kept i).toFinset) v ⊆
      occurrences (fun i => (pieces i).toFinset) v from ?_)) (degree v)
    intro i on
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp
      ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp on))))
  obtain ⟨v, vf, q, qf, clean, valid, allowed, retained, within, caps⟩ :=
    regularization_list_output_average_peel_charge_after_caps (half := true) (k := 6)
      kept keptSimple safe nFit pFit (fun i => (sub i).length_le.trans (width i)) keptDegree
  have total : (∑ i, (kept i).length : ℕ) + E = ∑ i, (pieces i).length := mass
  have totalReal : ((∑ i, (kept i).length : ℕ) : ℝ) + (E:ℝ) =
      (∑ i, (pieces i).length : ℕ) := by exact_mod_cast total
  have scaled := mul_le_mul_of_nonneg_left retained (show (0:ℝ) ≤ R by positivity)
  have multiplied := congrArg ((R:ℝ)*·) totalReal
  change (M:ℝ) + (R:ℝ)*((E:ℝ) + (D:ℝ)/4 * Fintype.card V + (L:ℝ)/4 * Fintype.card J) ≤
    (R:ℝ)*(∑ i, (pieces i).length : ℕ) at paid
  have enough : M ≤ R*(∑ i, (clean i).length) := by
    exact_mod_cast (show (M:ℝ) ≤ (R:ℝ)*(∑ i, (clean i).length : ℕ) by
      linarith only [scaled, multiplied, paid])
  exact ⟨v,vf,q,qf,clean,valid,allowed,enough,by omega,caps⟩

end

end OnlineReachabilityPreservers
