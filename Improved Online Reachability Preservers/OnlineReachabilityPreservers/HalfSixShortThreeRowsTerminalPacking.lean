import OnlineReachabilityPreservers.HalfFiveLocalPartnerCleaning
import OnlineReachabilityPreservers.HalfSixNestedTerminalCover

/-! Keep short full-three supporting rows intact and repair the remaining nested returns. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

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
            ∑ i, (rows i).length := by
  obtain ⟨sizes, pieces, proper, aligned, steps, apart, intact, width, mass, degrees, remainder⟩ :=
    split_of_local_opposite_partners_keeping_short_rows_intact rows simple
      (fun _ size => half (size.trans (by decide))) unique positive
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
      (involved : i.fst = b.river ∨ ∃ a, i.fst = b.arc a)
      (left : pieces i ≠ []) (right : pieces j ≠ []) : i = j := by
    apply intact same _ left right
    rcases involved with eq | ⟨a, eq⟩
    · exact eq.symm ▸ (short b).1
    · exact eq.symm ▸ (short b).2 a
  refine ⟨sizes, pieces, proper, width, fun {i x y} => @steps i x y,
    fun {i j x} => @apart i j x, fun {i j} => @intact i j,
    mass, degrees, remainder, ?_⟩
  intro deleted cover
  obtain ⟨free, tally⟩ := halfSix_erase_nested_terminal_cover_of_intact_three_bridge_rows (fun i : J => i.fst)
    mono proper (fun {i x y} => @steps i x y) (fun {i j x} => @apart i j x)
    (fun {_ _ _ _ _} => together) half (fun b {_ _} => keepThree b) deleted cover
  exact ⟨free,tally.trans mass⟩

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

end OnlineReachabilityPreservers
