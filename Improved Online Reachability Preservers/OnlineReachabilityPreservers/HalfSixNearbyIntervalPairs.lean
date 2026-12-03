import OnlineReachabilityPreservers.HalfSixLinearIntervalObstructions

/-! Bounds from nearby occupied incidences within a row or within the
arrival order of the occurrences of one vertex. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sym2

private def CloseRanks {G L : Type*}
    (fiber : G → L) (rank : G → ℕ) (D : ℕ) (a b : G) : Prop :=
  fiber a = fiber b ∧ rank a < rank b ∧ rank b ≤ rank a + D

private noncomputable def closeRankPairs {G L : Type*} [Fintype G] [DecidableEq G]
    (fiber : G → L) (rank : G → ℕ) (D : ℕ) : Finset (Sym2 G) := by
  classical
  exact ((univ : Finset (G × G)).filter (fun e => CloseRanks fiber rank D e.1 e.2)).image
    (fun e => s(e.1,e.2))

private theorem closeRankPairs_card_le {G L : Type*} [Fintype G] [DecidableEq G]
    (fiber : G → L) (rank : G → ℕ) (D : ℕ)
    (unique : ∀ a b, fiber a = fiber b → rank a = rank b → a = b) :
    (closeRankPairs fiber rank D).card ≤ Fintype.card G * D := by
  classical
  let orient := (univ : Finset (G × G)).filter (fun e => CloseRanks fiber rank D e.1 e.2)
  have on (e : G × G) : e ∈ orient ↔ CloseRanks fiber rank D e.1 e.2 := by simp [orient]
  have bound : orient.card ≤ (univ ×ˢ range D : Finset (G × ℕ)).card := by
    apply card_le_card_of_injOn (fun e => (e.1, rank e.2 - (rank e.1 + 1)))
    · intro e mem
      have near := (on e).mp mem
      exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (by
        change rank e.2 - (rank e.1 + 1) < D
        have earlier := near.2.1
        have close := near.2.2
        omega)⟩
    · intro a aMem b bMem equal
      have fst : a.1 = b.1 := congrArg (fun e : G × ℕ => e.1) equal
      have offsets := congrArg Prod.snd equal
      change rank a.2 - (rank a.1 + 1) = rank b.2 - (rank b.1 + 1) at offsets
      have nearA := (on a).mp aMem
      have nearB := (on b).mp bMem
      have sameFiber : fiber a.2 = fiber b.2 := nearA.1.symm.trans ((congrArg fiber fst).trans nearB.1)
      have earlierA := nearA.2.1
      have earlierB := nearB.2.1
      have equality := congrArg rank fst
      exact Prod.ext fst (unique _ _ sameFiber (by omega))
  simpa only [closeRankPairs, card_product, card_univ, card_range] using card_image_le.trans bound

private theorem mem_closeRankPairs_iff {G L : Type*} [Fintype G] [DecidableEq G]
    {fiber : G → L} {rank : G → ℕ} {D : ℕ} {a b : G} :
    s(a,b) ∈ closeRankPairs fiber rank D ↔ CloseRanks fiber rank D a b ∨ CloseRanks fiber rank D b a := by
  classical
  unfold closeRankPairs
  constructor
  · intro mem
    obtain ⟨⟨x,y⟩, on, same⟩ := mem_image.mp mem
    have close := (mem_filter.mp on).2
    rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl close
    · exact Or.inr close
  · rintro (close | close)
    · exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_univ _, close⟩, rfl⟩
    · exact mem_image.mpr ⟨(b,a), mem_filter.mpr ⟨mem_univ _, close⟩,
        Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩

abbrev OccupiedPathCell {n p : ℕ} (paths : Fin p → List (Fin n)) :=
  ↥(pieceIncidences paths univ)

private def cellRow {n p : ℕ} {paths : Fin p → List (Fin n)} (a : OccupiedPathCell paths) : Fin p :=
  a.val.1

private def cellVertex {n p : ℕ} {paths : Fin p → List (Fin n)} (a : OccupiedPathCell paths) : Fin n :=
  a.val.2

private theorem cell_vertex_mem {n p : ℕ} {paths : Fin p → List (Fin n)} (a : OccupiedPathCell paths) :
    cellVertex a ∈ paths (cellRow a) :=
  (mem_pieceIncidences.mp a.property).2

/-- The position of an occupied cell in its row. -/
def cellRowRank {n p : ℕ} {paths : Fin p → List (Fin n)} (a : OccupiedPathCell paths) : ℕ :=
  (paths (cellRow a)).idxOf (cellVertex a)

private noncomputable def vertexRows {n p : ℕ} (paths : Fin p → List (Fin n)) (v : Fin n) :
    Finset (Fin p) :=
  occurrences (fun i => (paths i).toFinset) v

private theorem cell_row_mem {n p : ℕ} {paths : Fin p → List (Fin n)} (a : OccupiedPathCell paths) :
    cellRow a ∈ vertexRows paths (cellVertex a) :=
  mem_occurrences.mpr (List.mem_toFinset.mpr (cell_vertex_mem a))

/-- The position of a cell's row among all rows containing its vertex,
ordered by arrival. Rows omitting the vertex do not affect the rank. -/
noncomputable def cellOccurrenceRank {n p : ℕ} {paths : Fin p → List (Fin n)}
    (a : OccupiedPathCell paths) : ℕ :=
  ((vertexRows paths (cellVertex a)).sort).idxOf (cellRow a)

private theorem cellRowRank_injective_on_row {n p : ℕ} {paths : Fin p → List (Fin n)}
    (a b : OccupiedPathCell paths) (sameRow : cellRow a = cellRow b)
    (rank : cellRowRank a = cellRowRank b) : a = b := by
  unfold cellRowRank at rank
  rw [← sameRow] at rank
  exact Subtype.ext (Prod.ext sameRow ((List.idxOf_inj (cell_vertex_mem a)).mp rank))

private theorem cellOccurrenceRank_injective_on_vertex {n p : ℕ} {paths : Fin p → List (Fin n)}
    (a b : OccupiedPathCell paths) (sameVertex : cellVertex a = cellVertex b)
    (rank : cellOccurrenceRank a = cellOccurrenceRank b) : a = b := by
  unfold cellOccurrenceRank at rank
  rw [← sameVertex] at rank
  have on : cellRow a ∈ (vertexRows paths (cellVertex a)).sort := by
    simpa using cell_row_mem a
  exact Subtype.ext (Prod.ext ((List.idxOf_inj on).mp rank) sameVertex)

/-- Two occupied cells in forward order within (R) row positions or
within (C) occurrences of the same vertex. -/
def NearbyOccupiedCells {n p : ℕ} {paths : Fin p → List (Fin n)}
    (R C : ℕ) (a b : OccupiedPathCell paths) : Prop :=
  (a.val.1 = b.val.1 ∧ cellRowRank a < cellRowRank b ∧ cellRowRank b ≤ cellRowRank a + R) ∨
  (a.val.2 = b.val.2 ∧ cellOccurrenceRank a < cellOccurrenceRank b ∧
    cellOccurrenceRank b ≤ cellOccurrenceRank a + C)

theorem NearbyOccupiedCells.ne {n p R C : ℕ} {paths : Fin p → List (Fin n)}
    {a b : OccupiedPathCell paths} (close : NearbyOccupiedCells R C a b) : a ≠ b := by
  rintro rfl
  rcases close with h | h <;> exact (lt_irrefl _ h.2.1)

/-- All pairs in a bounded row or occurrence window. No choice of one
pair per obstruction is required to define this family. -/
noncomputable def nearbyOccupiedPairs {n p : ℕ} (paths : Fin p → List (Fin n))
    (R C : ℕ) : Finset (Sym2 (OccupiedPathCell paths)) :=
  closeRankPairs cellRow cellRowRank R ∪ closeRankPairs cellVertex cellOccurrenceRank C

theorem nearbyOccupiedPairs_card_le {n p : ℕ} (paths : Fin p → List (Fin n)) (R C : ℕ) :
    (nearbyOccupiedPairs paths R C).card ≤ (R + C) * (pieceIncidences paths univ).card := by
  unfold nearbyOccupiedPairs
  apply (card_union_le _ _).trans
  have rows := closeRankPairs_card_le cellRow cellRowRank R
    (cellRowRank_injective_on_row (paths := paths))
  have cols := closeRankPairs_card_le cellVertex cellOccurrenceRank C
    (cellOccurrenceRank_injective_on_vertex (paths := paths))
  simpa only [Fintype.card_coe, Nat.mul_comm (R + C), Nat.mul_add] using Nat.add_le_add rows cols

theorem mem_nearbyOccupiedPairs_iff {n p R C : ℕ} {paths : Fin p → List (Fin n)}
    {a b : OccupiedPathCell paths} :
    s(a,b) ∈ nearbyOccupiedPairs paths R C ↔ NearbyOccupiedCells R C a b ∨ NearbyOccupiedCells R C b a := by
  simp only [nearbyOccupiedPairs, mem_union, mem_closeRankPairs_iff, NearbyOccupiedCells,
    CloseRanks, cellRow, cellVertex]
  tauto

theorem NearbyOccupiedCells.mem_nearbyOccupiedPairs {n p R C : ℕ} {paths : Fin p → List (Fin n)}
    {a b : OccupiedPathCell paths} (close : NearbyOccupiedCells R C a b) :
    s(a,b) ∈ nearbyOccupiedPairs paths R C :=
  mem_nearbyOccupiedPairs_iff.mpr (Or.inl close)

/-- Each actual interval obstruction contains a pair in the
specified row or occurrence window. -/
def HalfSixIntervalNearbyPairs {n p : ℕ} (paths : Fin p → List (Fin n)) (R C : ℕ) : Prop :=
  ∀ cells ∈ halfSixIntervalRepairPatterns paths,
    ∃ a b : OccupiedPathCell paths, a.val ∈ cells ∧ b.val ∈ cells ∧ NearbyOccupiedCells R C a b

theorem HalfSixIntervalNearbyPairs.cellPairCover {n p R C : ℕ} {paths : Fin p → List (Fin n)}
    (locality : HalfSixIntervalNearbyPairs paths R C) :
    HalfSixIntervalCellPairCover paths (nearbyOccupiedPairs paths R C) := by
  intro cells on
  obtain ⟨a,b,inA,inB,close⟩ := locality cells on
  exact ⟨a,b,inA,inB,close.ne,close.mem_nearbyOccupiedPairs⟩

local notation "Before" => SourceAudit.BeforeIn

/-- Nearby occupied pairs give the indexed half-six output-average bound. -/
theorem regularization_list_output_average_half_six_of_nearby_pairs
    {n p R C : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (locality : HalfSixIntervalNearbyPairs paths R C)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * (R + C) + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * r) * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_linear_cell_pairs paths simple
    (nearbyOccupiedPairs paths R C) locality.cellPairCover
    (by simpa only [pieceIncidences_card simple univ] using nearbyOccupiedPairs_card_le paths R C)
    free hn hp dense long

/-- Nearby occupied pairs give the distinct nonempty half-six output-average bound. -/
theorem regularization_literal_output_average_half_six_of_nearby_pairs
    {n p R C : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (locality : HalfSixIntervalNearbyPairs paths R C)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    let r := 2 * (2 * (R + C) + 1)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (7056 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_literal_output_average_half_six_of_linear_cell_pairs paths distinct valid
    (nearbyOccupiedPairs paths R C) locality.cellPairCover
    (by
      have simple (i : Fin p) := (valid i).2
      simpa only [pieceIncidences_card simple univ] using nearbyOccupiedPairs_card_le paths R C)
    free hn hp dense

end OnlineReachabilityPreservers
