import OnlineReachabilityPreservers.HalfFiveLocalPartnerCleaning
import OnlineReachabilityPreservers.HalfSixNestedTerminalCover

/-! Keep short full-three supporting rows intact and repair the remaining nested returns. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- Mark the two corners required on each original full-three river
and first arc, and on each final arc earlier than its first arc. -/
def ThreeBridgeCornersMarked {n p : ℕ} (rows : Fin p → List (Fin n))
    (marked : Fin p → Finset (Fin n)) : Prop :=
  ∀ b : Bridge (Before rows) 1,
    (b.vertex 0 ∈ marked b.river ∧ b.vertex 2 ∈ marked b.river) ∧
    (b.vertex 0 ∈ marked (b.arc 0) ∧ b.vertex 1 ∈ marked (b.arc 0)) ∧
    (b.arc 1 < b.arc 0 →
      b.vertex 1 ∈ marked (b.arc 1) ∧ b.vertex 2 ∈ marked (b.arc 1))

/-- The corner pairs may fit together even on overlong original rows.
Saturating their marks under the aligned chunks yields a packing with
an exact terminal-cover erasure guarantee. -/
theorem exists_halfSix_packing_with_terminal_cover_of_protected_three_bridge_corners {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L)
    (marked : Fin p → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows L i (marked i)).card ≤ L)
    (protects : ThreeBridgeCornersMarked rows marked) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p ∧
      ∀ (deleted : Finset ((Σₗ i : Fin p, Fin (sizes i)) × Fin n)),
        (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
          (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
        let kept := erasePieceIncidences pieces deleted
        HalfBridgeFree (Before kept) 6 ∧
          (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
            ∑ i, (rows i).length := by
  obtain ⟨sizes, pieces, proper, aligned, steps, apart, intact, cohabit, width, mass, degrees, remainder⟩ :=
    split_of_local_opposite_partners_with_protected_vertices rows simple
      (fun _ size => half (size.trans (by decide))) unique positive marked fits
  let J := Σₗ i : Fin p, Fin (sizes i)
  have mono : Monotone (fun i : J => i.fst) := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with hlt | ⟨eq, _⟩
    · exact hlt.le
    · exact eq.le
  have together {i j q : J} {x y : Fin n} (same : i.fst = j.fst) (_other : i.fst ≠ q.fst)
      (forward : Before rows i.fst x y) (backward : Before pieces q y x)
      (left : x ∈ pieces i) (right : y ∈ pieces j) : i = j := by
    obtain ⟨k, kp, first, last⟩ := (aligned forward (steps backward)).mpr
      ⟨q,rfl,backward.2.1,backward.1⟩
    have ik : i = k := by
      by_contra different
      exact apart different kp.symm left first
    have kj : k = j := by
      by_contra different
      exact apart different (kp.trans same) last right
    exact ik.trans kj
  have keepThree (b : Bridge (Before rows) 1) {i j : J} (same : i.fst = j.fst)
      (involved : (i.fst = b.river ∧ b.vertex 0 ∈ pieces i ∧ b.vertex 2 ∈ pieces j) ∨
        (i.fst = b.arc 0 ∧ b.vertex 0 ∈ pieces i ∧ b.vertex 1 ∈ pieces j) ∨
        (i.fst = b.arc 1 ∧ b.arc 1 < b.arc 0 ∧ b.vertex 1 ∈ pieces i ∧ b.vertex 2 ∈ pieces j)) :
      i = j := by
    obtain ⟨r, a, z⟩ := protects b
    rcases involved with ⟨river,x,y⟩ | ⟨first,x,y⟩ | ⟨last,early,x,y⟩
    · exact cohabit same x y (river.symm ▸ r.1) (river.symm ▸ r.2)
    · exact cohabit same x y (first.symm ▸ a.1) (first.symm ▸ a.2)
    · exact cohabit same x y (last.symm ▸ (z early).1) (last.symm ▸ (z early).2)
  refine ⟨sizes, pieces, proper, width, fun {i x y} => @steps i x y,
    fun {i j x} => @apart i j x, fun {i j} => @intact i j,
    mass, degrees, remainder, ?_⟩
  intro deleted cover
  obtain ⟨free, tally⟩ := halfSix_erase_nested_terminal_cover_of_cohabiting_three_bridge_corners (fun i : J => i.fst)
    mono proper (fun {i x y} => @steps i x y) (fun {i j x} => @apart i j x)
    (fun {_ _ _ _ _} => together) half (fun b {_ _} => keepThree b) deleted cover
  exact ⟨free,tally.trans mass⟩

/-- Align opposite comparisons and keep short rows intact. The rows
required to fit before the split are each old full-three river, first
arc, and any final arc that precedes its first arc. -/
theorem exists_halfSix_packing_with_terminal_cover_of_short_three_bridge_roles {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L)
    (short : ∀ b : Bridge (Before rows) 1, (rows b.river).length ≤ L ∧
      (rows (b.arc 0)).length ≤ L ∧
      (b.arc 1 < b.arc 0 → (rows (b.arc 1)).length ≤ L)) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p ∧
      ∀ (deleted : Finset ((Σₗ i : Fin p, Fin (sizes i)) × Fin n)),
        (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
          (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
        let kept := erasePieceIncidences pieces deleted
        HalfBridgeFree (Before kept) 6 ∧
          (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
            ∑ i, (rows i).length := by
  classical
  let marked (i : Fin p) := if (rows i).length ≤ L then (rows i).toFinset else ∅
  have fits : ∀ i, (protectedAlignedPathVertices rows L i (marked i)).card ≤ L := by
    intro i
    by_cases shortRow : (rows i).length ≤ L
    · exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans shortRow)
    · simp [protectedAlignedPathVertices, marked, shortRow]
  have marks {i : Fin p} {x : Fin n} (on : x ∈ rows i) (shortRow : (rows i).length ≤ L) :
      x ∈ marked i := by
    simpa [marked, shortRow] using on
  have protects : ThreeBridgeCornersMarked rows marked := by
    intro b
    obtain ⟨river, first, final⟩ := short b
    exact ⟨⟨marks b.riverStep.1 river,marks b.riverStep.2.1 river⟩,
      ⟨marks (b.arcStep 0).1 first,marks (b.arcStep 0).2.1 first⟩,
      fun early => ⟨marks (b.arcStep 1).1 (final early),marks (b.arcStep 1).2.1 (final early)⟩⟩
  exact exists_halfSix_packing_with_terminal_cover_of_protected_three_bridge_corners
    rows simple half unique positive marked fits protects

/-- If the original full three-bridge rows fit the width already, align
the opposite comparisons without cutting those rows. A cover of the
remaining terminal conflicts gives an exact half-six incidence erasure. -/
theorem exists_halfSix_packing_with_terminal_cover_keeping_short_rows_intact {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L)
    (short : ∀ b : Bridge (Before rows) 1, (rows b.river).length ≤ L ∧
      ∀ a, (rows (b.arc a)).length ≤ L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p ∧
      ∀ (deleted : Finset ((Σₗ i : Fin p, Fin (sizes i)) × Fin n)),
        (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
          (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
        let kept := erasePieceIncidences pieces deleted
        HalfBridgeFree (Before kept) 6 ∧
          (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
            ∑ i, (rows i).length :=
  exists_halfSix_packing_with_terminal_cover_of_short_three_bridge_roles rows simple half unique positive
    (fun b => ⟨(short b).1, (short b).2 0, fun _ => (short b).2 1⟩)

/-- The packing and its cover erasure also follow without recording
which other short rows keep one piece. -/
theorem exists_halfSix_packing_with_terminal_cover_of_short_three_bridge_rows {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L)
    (short : ∀ b : Bridge (Before rows) 1, (rows b.river).length ≤ L ∧
      ∀ a, (rows (b.arc a)).length ≤ L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p ∧
      ∀ (deleted : Finset ((Σₗ i : Fin p, Fin (sizes i)) × Fin n)),
        (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
          (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
        let kept := erasePieceIncidences pieces deleted
        HalfBridgeFree (Before kept) 6 ∧
          (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
            ∑ i, (rows i).length := by
  obtain ⟨sizes, pieces, valid, width, steps, apart, _, mass, degrees, remainder, repair⟩ :=
    exists_halfSix_packing_with_terminal_cover_keeping_short_rows_intact rows simple half unique positive short
  exact ⟨sizes, pieces, valid, width, fun {i x y} => @steps i x y,
    fun {i j x} => @apart i j x, mass, degrees, remainder, repair⟩

/-- The corner pair that needs protection on one supporting row of
an original full three-bridge. -/
def ThreeBridgeCornerPairOn {n p : ℕ} (rows : Fin p → List (Fin n))
    (i : Fin p) (x y : Fin n) : Prop :=
  ∃ b : Bridge (Before rows) 1,
    (i = b.river ∧ x = b.vertex 0 ∧ y = b.vertex 2) ∨
    (i = b.arc 0 ∧ x = b.vertex 0 ∧ y = b.vertex 1) ∨
    (i = b.arc 1 ∧ b.arc 1 < b.arc 0 ∧ x = b.vertex 1 ∧ y = b.vertex 2)

/-- A corner pair needs to stay together only when neither of its
original incidences is scheduled for erasure. -/
def unmaskedThreeBridgeCornerPairOn {n p : ℕ} (rows : Fin p → List (Fin n))
    (seed : Finset (Fin p × Fin n)) (i : Fin p) (x y : Fin n) : Prop :=
  ThreeBridgeCornerPairOn rows i x y ∧ (i,x) ∉ seed ∧ (i,y) ∉ seed

/-- Pack the surviving corner components. The final erasure must
include the seed incidences and cover the nested terminal pairs. -/
theorem exists_halfSix_packing_with_terminal_cover_of_small_unmasked_corner_components {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L) (seed : Finset (Fin p × Fin n))
    (fits : ∀ i x, x ∈ rows i →
      (linkedAlignedPathVertices rows L (unmaskedThreeBridgeCornerPairOn rows seed) i x).card ≤ L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p ∧
      ∀ (deleted : Finset ((Σₗ i : Fin p, Fin (sizes i)) × Fin n)),
        (∀ i x, x ∈ pieces i → (i.fst,x) ∈ seed → (i,x) ∈ deleted) →
        (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
          (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
        let kept := erasePieceIncidences pieces deleted
        HalfBridgeFree (Before kept) 6 ∧
          (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
            ∑ i, (rows i).length := by
  obtain ⟨sizes, pieces, proper, aligned, steps, apart, intact, cohabit, width, mass, degrees, remainder⟩ :=
    split_of_local_opposite_partners_with_linked_vertices rows simple
      (fun _ size => half (size.trans (by decide))) unique positive (unmaskedThreeBridgeCornerPairOn rows seed) fits
  let J := Σₗ i : Fin p, Fin (sizes i)
  have mono : Monotone (fun i : J => i.fst) := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with hlt | ⟨eq, _⟩
    · exact hlt.le
    · exact eq.le
  have together {i j q : J} {x y : Fin n} (same : i.fst = j.fst) (_other : i.fst ≠ q.fst)
      (forward : Before rows i.fst x y) (backward : Before pieces q y x)
      (left : x ∈ pieces i) (right : y ∈ pieces j) : i = j := by
    obtain ⟨k, kp, first, last⟩ := (aligned forward (steps backward)).mpr
      ⟨q,rfl,backward.2.1,backward.1⟩
    have ik : i = k := by
      by_contra different
      exact apart different kp.symm left first
    have kj : k = j := by
      by_contra different
      exact apart different (kp.trans same) last right
    exact ik.trans kj
  refine ⟨sizes, pieces, proper, width, fun {i x y} => @steps i x y,
    fun {i j x} => @apart i j x, fun {i j} => @intact i j,
    mass, degrees, remainder, ?_⟩
  intro deleted liftSeed cover
  let kept := erasePieceIncidences pieces deleted
  have unmasked {i : J} {x : Fin n} (on : x ∈ kept i) : (i.fst,x) ∉ seed :=
    fun h => (mem_erasePieceIncidences.mp on).2 (liftSeed i x (mem_erasePieceIncidences.mp on).1 h)
  have joint {i j : J} {x y : Fin n} (same : i.fst = j.fst)
      (left : x ∈ kept i) (right : y ∈ kept j) (corner : ThreeBridgeCornerPairOn rows i.fst x y) : i = j :=
    cohabit same (mem_erasePieceIncidences.mp left).1 (mem_erasePieceIncidences.mp right).1
      ⟨corner,unmasked left,same.symm ▸ unmasked right⟩
  have keepThree (b : Bridge (Before rows) 1) {i j : J} (same : i.fst = j.fst)
      (involved : (i.fst = b.river ∧ b.vertex 0 ∈ kept i ∧ b.vertex 2 ∈ kept j) ∨
        (i.fst = b.arc 0 ∧ b.vertex 0 ∈ kept i ∧ b.vertex 1 ∈ kept j) ∨
        (i.fst = b.arc 1 ∧ b.arc 1 < b.arc 0 ∧ b.vertex 1 ∈ kept i ∧ b.vertex 2 ∈ kept j)) :
      i = j := by
    rcases involved with ⟨river,x,y⟩ | ⟨first,x,y⟩ | ⟨last,early,x,y⟩
    · exact joint same x y ⟨b,Or.inl ⟨river,rfl,rfl⟩⟩
    · exact joint same x y ⟨b,Or.inr (Or.inl ⟨first,rfl,rfl⟩)⟩
    · exact joint same x y ⟨b,Or.inr (Or.inr ⟨last,early,rfl,rfl⟩)⟩
  obtain ⟨free, tally⟩ := halfSix_erase_nested_terminal_cover_of_surviving_three_bridge_corners (fun i : J => i.fst)
    mono proper (fun {i x y} => @steps i x y) (fun {i j x} => @apart i j x)
    (fun {_ _ _ _ _} => together) half deleted (fun b {_ _} => keepThree b) cover
  exact ⟨free,tally.trans mass⟩

/-- The required corner pairs only need to fit within their respective
components together with the whole aligned opposite chunks. -/
theorem exists_halfSix_packing_with_terminal_cover_of_small_corner_components {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L)
    (fits : ∀ i x, x ∈ rows i →
      (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p ∧
      ∀ (deleted : Finset ((Σₗ i : Fin p, Fin (sizes i)) × Fin n)),
        (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
          (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
        let kept := erasePieceIncidences pieces deleted
        HalfBridgeFree (Before kept) 6 ∧
          (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
            ∑ i, (rows i).length := by
  have noMask : unmaskedThreeBridgeCornerPairOn rows ∅ = ThreeBridgeCornerPairOn rows := by
    funext i x y
    simp [unmaskedThreeBridgeCornerPairOn]
  obtain ⟨sizes,pieces,valid,width,steps,apart,intact,mass,degrees,remainder,repair⟩ :=
    exists_halfSix_packing_with_terminal_cover_of_small_unmasked_corner_components rows simple half unique positive ∅
      (by rwa [noMask])
  exact ⟨sizes,pieces,valid,width,fun {i x y} => @steps i x y,fun {i j x} => @apart i j x,
    fun {i j} => @intact i j,mass,degrees,remainder,fun deleted cover =>
      repair deleted (fun _ _ _ h => (notMem_empty _ h).elim) cover⟩

end OnlineReachabilityPreservers
