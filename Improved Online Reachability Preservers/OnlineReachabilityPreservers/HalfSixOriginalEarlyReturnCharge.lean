import OnlineReachabilityPreservers.HalfSixShortThreeRowsTerminalPacking
import OnlineReachabilityPreservers.MarkedComponentQuarterOutput

/-! Charge nested returns to original incidences and fit the output-average caps. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- The two-step return ends on row `c`, earlier than the row of the
comparison `t → v` that completes the directed triangle. -/
def OriginalEarlierReturnArcTerminal {I V : Type*} [LinearOrder I] [DecidableEq V]
    (rows : I → List V) (c : I) (t : V) : Prop :=
  ∃ (r a : I) (v z : V), c < r ∧ r ≠ a ∧ a ≠ c ∧
    Before rows r t v ∧ Before rows a v z ∧ Before rows c z t

/-- This charge depends only on original comparisons and arrival order. -/
noncomputable def originalEarlierReturnArcTerminals {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
    (rows : I → List V) : Finset (I × V) := by
  classical
  exact (pieceIncidences rows univ).filter fun x => OriginalEarlierReturnArcTerminal rows x.1 x.2

/-- Use only triangles whose closing row is eligible to be split. -/
noncomputable def originalEarlierReturnArcTerminalsOn {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
    (rows : I → List V) (eligible : I → Prop) : Finset (I × V) := by
  classical
  exact (pieceIncidences rows univ).filter fun cell =>
    ∃ (r a : I) (v z : V), eligible r ∧ cell.1 < r ∧ r ≠ a ∧ a ≠ cell.1 ∧
      Before rows r cell.2 v ∧ Before rows a v z ∧ Before rows cell.1 z cell.2

theorem originalEarlierReturnArcTerminalsOn_subset {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
    (rows : I → List V) (eligible : I → Prop) :
    originalEarlierReturnArcTerminalsOn rows eligible ⊆ originalEarlierReturnArcTerminals rows := by
  classical
  intro cell on
  obtain ⟨occupied,r,a,v,z,_,tail⟩ := mem_filter.mp on
  exact mem_filter.mpr ⟨occupied,r,a,v,z,tail⟩

/-- A return with two original predecessors of its closing step.
This records both of the terminal incidences available for erasure. -/
def OriginalEarlierInteriorReturnTerminalPair {I V : Type*} [LinearOrder I] [DecidableEq V]
    (rows : I → List V) (r c : I) (t : V) : Prop :=
  ∃ (a : I) (u s v z : V), c < r ∧ r ≠ a ∧ a ≠ c ∧
    Before rows r u s ∧ Before rows r s t ∧ Before rows r t v ∧
    Before rows a v z ∧ Before rows c z t

theorem EarlierNestedReturnTerminalPair.projects_interior {I J V : Type*}
    [LinearOrder I] [LinearOrder J] [LinearOrder V]
    {rows : I → List V} {pieces : J → List V} {parent : J → I} {j c : J} {t : V}
    (h : EarlierNestedReturnTerminalPair rows pieces parent j c t) (mono : Monotone parent)
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y) :
    OriginalEarlierInteriorReturnTerminalPair rows (parent j) (parent c) t := by
  obtain ⟨i,a,u,s,v,z,apart,same,ia,ic,ac,outer,inner,enter,leave,first,last,earlier⟩ := h
  have early : parent c < parent j :=
    (mono earlier.le).lt_of_ne (fun equal => ic (same.trans equal.symm))
  exact ⟨parent a,u,s,v,z,early,fun eq => ia (same.trans eq),ac,
    same ▸ enter,steps inner,same ▸ leave,steps first,steps last⟩

/-- Original closing rows of interior returns with the fixed terminal. -/
noncomputable def originalInteriorClosingRowsAt {I V : Type*}
    [Fintype I] [LinearOrder I] [DecidableEq V]
    (rows : I → List V) (eligible : I → Prop) (t : V) : Finset I := by
  classical
  exact univ.filter fun r => eligible r ∧ ∃ c, OriginalEarlierInteriorReturnTerminalPair rows r c t

/-- Original final rows of interior returns with the fixed terminal. -/
noncomputable def originalInteriorFinalRowsAt {I V : Type*}
    [Fintype I] [LinearOrder I] [DecidableEq V]
    (rows : I → List V) (eligible : I → Prop) (t : V) : Finset I := by
  classical
  exact univ.filter fun c => ∃ r, eligible r ∧ OriginalEarlierInteriorReturnTerminalPair rows r c t

/-- Choose the smaller endpoint set separately at each original terminal.
Choices made at one vertex cover every return at that vertex. -/
theorem exists_original_interior_cover_of_terminal_minima {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
    (rows : I → List V) (eligible : I → Prop) :
    ∃ original : Finset (I × V),
      original.card =
        ∑ t, min (originalInteriorClosingRowsAt rows eligible t).card
          (originalInteriorFinalRowsAt rows eligible t).card ∧
      ∀ r c t, eligible r → OriginalEarlierInteriorReturnTerminalPair rows r c t →
        (r,t) ∈ original ∨ (c,t) ∈ original := by
  classical
  let closing := originalInteriorClosingRowsAt rows eligible
  let final := originalInteriorFinalRowsAt rows eligible
  let selected (t : V) := if (closing t).card ≤ (final t).card then closing t else final t
  let cells (t : V) := (selected t).map ⟨(·,t), fun _ _ eq => (Prod.mk.inj eq).1⟩
  have disjoint : ((univ : Finset V) : Set V).PairwiseDisjoint cells := by
    intro t _ u _ apart
    simp only [Function.onFun, disjoint_left, cells, mem_map]
    rintro _ ⟨i,_,left⟩ ⟨j,_,right⟩
    exact apart (congrArg Prod.snd (left.trans right.symm))
  refine ⟨univ.biUnion cells, ?_, ?_⟩
  · rw [card_biUnion disjoint]
    apply sum_congr rfl
    intro t _
    simp only [cells, card_map, selected]
    split
    · rename_i smaller
      exact (min_eq_left smaller).symm
    · rename_i larger
      exact (min_eq_right (le_of_not_ge larger)).symm
  · intro r c t allowed edge
    have rHit : r ∈ closing t := by
      simp only [closing, originalInteriorClosingRowsAt, mem_filter, mem_univ, true_and]
      exact ⟨allowed,c,edge⟩
    have cHit : c ∈ final t := by
      simp only [final, originalInteriorFinalRowsAt, mem_filter, mem_univ, true_and]
      exact ⟨r,allowed,edge⟩
    by_cases smaller : (closing t).card ≤ (final t).card
    · apply Or.inl
      exact mem_biUnion.mpr ⟨t,mem_univ _,mem_map.mpr ⟨r,by simpa [selected,smaller] using rHit,rfl⟩⟩
    · apply Or.inr
      exact mem_biUnion.mpr ⟨t,mem_univ _,mem_map.mpr ⟨c,by simpa [selected,smaller] using cHit,rfl⟩⟩

private theorem pieceTerminalProject_injOn {I J V : Type*}
    [Fintype J] [Fintype V] [DecidableEq V]
    {pieces : J → List V} {parent : J → I}
    (apart : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    Set.InjOn (fun cell : J × V => (parent cell.1, cell.2)) (↑(pieceIncidences pieces univ) : Set (J × V)) := by
  rintro ⟨j,t⟩ jm ⟨c,s⟩ cm equal
  obtain ⟨parents, labels⟩ := Prod.mk.inj equal
  change t = s at labels
  subst s
  have same : j = c := by
    by_contra different
    exact apart different parents (mem_pieceIncidences.mp jm).2 (mem_pieceIncidences.mp cm).2
  exact congrArg (·,t) same

/-- Pull back a mask to occupied piece incidences. Disjoint siblings
give at most one occupied preimage for each original incidence. -/
theorem exists_occupied_lift_of_original_incidence_mask {I J V : Type*}
    [DecidableEq I] [Fintype J] [Fintype V] [DecidableEq V]
    {pieces : J → List V} (parent : J → I) (original : Finset (I × V))
    (apart : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      ∀ i x, (i,x) ∈ deleted ↔ x ∈ pieces i ∧ (parent i,x) ∈ original := by
  classical
  let project (cell : J × V) : I × V := (parent cell.1, cell.2)
  let deleted := (pieceIncidences pieces univ).filter fun cell => project cell ∈ original
  have injective : Set.InjOn project (↑deleted : Set (J × V)) :=
    (pieceTerminalProject_injOn (parent := parent) (fun {_ _ _} => apart)).mono (filter_subset _ _)
  refine ⟨deleted,filter_subset _ _,card_le_card_of_injOn project
    (fun _ h => (mem_filter.mp h).2) injective,?_⟩
  intro i x
  simp [deleted,project,mem_pieceIncidences]

/-- Pull back an original incidence mask. The pullback covers the
nested terminals and erases each occupied incidence marked by the
mask, at a charge of at most one per original incidence. -/
theorem exists_lifted_nested_terminal_cover_of_original_interior_cover {I J V : Type*}
    [LinearOrder I] [LinearOrder J] [Fintype J] [Fintype V] [LinearOrder V]
    {rows : I → List V} {pieces : J → List V} (parent : J → I) (mono : Monotone parent)
    (eligible : I → Prop) (original : Finset (I × V))
    (covers : ∀ r c t, eligible r → OriginalEarlierInteriorReturnTerminalPair rows r c t →
      (r,t) ∈ original ∨ (c,t) ∈ original)
    (splitParent : ∀ {i j}, i ≠ j → parent i = parent j → pieces i ≠ [] → pieces j ≠ [] →
      eligible (parent i))
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y)
    (apart : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      (∀ i x, x ∈ pieces i → (parent i,x) ∈ original → (i,x) ∈ deleted) ∧
      ∀ j c t, EarlierNestedReturnTerminalPair rows pieces parent j c t →
        (j,t) ∈ deleted ∨ (c,t) ∈ deleted := by
  obtain ⟨deleted,inside,cost,marked⟩ :=
    exists_occupied_lift_of_original_incidence_mask parent original (fun {_ _ _} => apart)
  refine ⟨deleted,inside,cost,fun i x occupied on => (marked i x).mpr ⟨occupied,on⟩,?_⟩
  intro j c t edge
  have projected := edge.projects_interior mono (fun {_ _ _} => steps)
  obtain ⟨i,a,u,s,v,z,different,same,_,_,_,outer,inner,_,_,_,last,_⟩ := edge
  have allowed : eligible (parent j) := same ▸
    splitParent different same (List.ne_nil_of_mem outer.1) (List.ne_nil_of_mem inner.1)
  rcases covers (parent j) (parent c) t allowed projected with onRiver | onReturn
  · exact Or.inl ((marked j t).mpr ⟨inner.2.1,onRiver⟩)
  · exact Or.inr ((marked c t).mpr ⟨last.2.1,onReturn⟩)

/-- Lift a cover of original interior-return pairs into a cover on the
actual pieces. Disjoint siblings charge each original incidence at most once. -/
theorem exists_nested_terminal_cover_of_original_interior_cover {I J V : Type*}
    [LinearOrder I] [LinearOrder J] [Fintype J] [Fintype V] [LinearOrder V]
    {rows : I → List V} {pieces : J → List V} (parent : J → I) (mono : Monotone parent)
    (eligible : I → Prop) (original : Finset (I × V))
    (covers : ∀ r c t, eligible r → OriginalEarlierInteriorReturnTerminalPair rows r c t →
      (r,t) ∈ original ∨ (c,t) ∈ original)
    (splitParent : ∀ {i j}, i ≠ j → parent i = parent j → pieces i ≠ [] → pieces j ≠ [] →
      eligible (parent i))
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y)
    (apart : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      ∀ j c t, EarlierNestedReturnTerminalPair rows pieces parent j c t →
        (j,t) ∈ deleted ∨ (c,t) ∈ deleted := by
  obtain ⟨deleted,inside,cost,_,cover⟩ :=
    exists_lifted_nested_terminal_cover_of_original_interior_cover parent mono eligible original covers
      (fun {_ _} => splitParent) (fun {_ _ _} => steps) (fun {_ _ _} => apart)
  exact ⟨deleted,inside,cost,cover⟩

/-- The closing comparison of a nested return starts at the third
of four ordered vertices in its original row. Count only original
terminal incidences that have the two required predecessors. -/
noncomputable def originalEarlierInteriorReturnArcTerminalsOn {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
    (rows : I → List V) (eligible : I → Prop) : Finset (I × V) := by
  classical
  exact (pieceIncidences rows univ).filter fun cell =>
    ∃ (r a : I) (u s v z : V), eligible r ∧ cell.1 < r ∧ r ≠ a ∧ a ≠ cell.1 ∧
      Before rows r u s ∧ Before rows r s cell.2 ∧ Before rows r cell.2 v ∧
      Before rows a v z ∧ Before rows cell.1 z cell.2

theorem originalEarlierInteriorReturnArcTerminalsOn_subset {I V : Type*}
    [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
    (rows : I → List V) (eligible : I → Prop) :
    originalEarlierInteriorReturnArcTerminalsOn rows eligible ⊆ originalEarlierReturnArcTerminalsOn rows eligible := by
  classical
  intro cell on
  obtain ⟨occupied,r,a,u,s,v,z,allowed,earlier,ra,ac,_,_,middle,first,last⟩ := mem_filter.mp on
  exact mem_filter.mpr ⟨occupied,r,a,v,z,allowed,earlier,ra,ac,middle,first,last⟩

/-- Disjoint siblings ensure that an original final-arc incidence can
be charged by at most one final-arc piece. -/
theorem earlierNestedReturnArcTerminals_card_le_original_interior_on {I J V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J] [LinearOrder V] [Fintype V]
    {rows : I → List V} {pieces : J → List V} (parent : J → I) (mono : Monotone parent)
    (eligible : I → Prop)
    (splitParent : ∀ {i j}, i ≠ j → parent i = parent j → pieces i ≠ [] → pieces j ≠ [] →
      eligible (parent i))
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y)
    (apart : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    (earlierNestedReturnArcTerminals rows pieces parent).card ≤ (originalEarlierInteriorReturnArcTerminalsOn rows eligible).card := by
  classical
  let project (cell : J × V) : I × V := (parent cell.1, cell.2)
  have goes : Set.MapsTo project (earlierNestedReturnArcTerminals rows pieces parent)
      (originalEarlierInteriorReturnArcTerminalsOn rows eligible) := by
    rintro ⟨c,t⟩ on
    obtain ⟨j,i,a,u,s,v,z,distinct,same,ia,ic,ac,outer,inner,enter,leave,first,last,earlier⟩ :=
      mem_earlierNestedReturnArcTerminals.mp on
    have earlyJ : parent c < parent j :=
      (mono earlier.le).lt_of_ne (fun equal => ic (same.trans equal.symm))
    have early : parent c < parent i := same.symm ▸ earlyJ
    have originalLast := steps last
    refine mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,originalLast.2.1⟩, ?_⟩
    exact ⟨parent i,parent a,u,s,v,z,splitParent distinct same (List.ne_nil_of_mem outer.1)
        (List.ne_nil_of_mem inner.1),early,ia,ac,enter,same.symm ▸ steps inner,leave,steps first,originalLast⟩
  have unique : Set.InjOn project (earlierNestedReturnArcTerminals rows pieces parent) :=
    (pieceTerminalProject_injOn (parent := parent) (fun {_ _ _} => apart)).mono (filter_subset _ _)
  exact card_le_card_of_injOn project goes unique

/-- Disjoint siblings ensure that an original final-arc incidence can
be charged by at most one final-arc piece. -/
theorem earlierNestedReturnArcTerminals_card_le_original_on {I J V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J] [LinearOrder V] [Fintype V]
    {rows : I → List V} {pieces : J → List V} (parent : J → I) (mono : Monotone parent)
    (eligible : I → Prop)
    (splitParent : ∀ {i j}, i ≠ j → parent i = parent j → pieces i ≠ [] → pieces j ≠ [] →
      eligible (parent i))
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y)
    (apart : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    (earlierNestedReturnArcTerminals rows pieces parent).card ≤ (originalEarlierReturnArcTerminalsOn rows eligible).card := by
  apply (earlierNestedReturnArcTerminals_card_le_original_interior_on parent mono eligible
    (fun {_ _} => splitParent) (fun {_ _ _} => steps) (fun {_ _ _} => apart)).trans
  exact card_le_card (originalEarlierInteriorReturnArcTerminalsOn_subset rows eligible)

/-- The projection also bounds the charge when all closing rows are eligible. -/
theorem earlierNestedReturnArcTerminals_card_le_original {I J V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J] [LinearOrder V] [Fintype V]
    {rows : I → List V} {pieces : J → List V} (parent : J → I) (mono : Monotone parent)
    (steps : ∀ {i x y}, Before pieces i x y → Before rows (parent i) x y)
    (apart : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    (earlierNestedReturnArcTerminals rows pieces parent).card ≤ (originalEarlierReturnArcTerminals rows).card := by
  have restricted := earlierNestedReturnArcTerminals_card_le_original_on parent mono
    (fun _ => True) (fun {_ _} _ _ _ _ => True.intro)
    (fun {_ _ _} => steps) (fun {_ _ _} => apart)
  exact restricted.trans (card_le_card (originalEarlierReturnArcTerminalsOn_subset rows _))

/-- Count nonempty pieces after allowing one incidence for each short piece. -/
def occupiedPackingPieceBound (r M L : ℕ) : ℕ :=
  let B := min r M
  B + (M-B)/(L/2+1)

/-- Use one original mask both to omit corner constraints and to
cover nested terminal pairs. -/
private theorem regularization_list_output_average_half_six_of_masked_packing_and_cover
    {n p r D L : ℕ} (rows : Fin r → List (Fin n))
    (rowFit : occupiedPackingPieceBound r (∑ i, (rows i).length) L ≤ p)
    (vertices : Finset (Fin n)) (vertexSupport : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (packing :
      ∃ (sizes : Fin r → ℕ) (pieces : (Σₗ i : Fin r, Fin (sizes i)) → List (Fin n)),
        (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
        (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
        (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
        (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
        (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
        (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
          (occurrences (fun i => (rows i).toFinset) v).card) ∧
        ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin r, Fin (sizes i))).card ≤ r ∧
        ∀ (deleted : Finset ((Σₗ i : Fin r, Fin (sizes i)) × Fin n)),
          (∀ i x, x ∈ pieces i → (i.fst,x) ∈ original → (i,x) ∈ deleted) →
          (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
            (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
          let kept := erasePieceIncidences pieces deleted
          HalfBridgeFree (Before kept) 6 ∧
            (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
              ∑ i, (rows i).length)
    (covers : ∀ i c t, L < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  classical
  let M := ∑ i, (rows i).length
  let C := L/2+1
  obtain ⟨sizes, pieces, proper, width, step, apart, intact, mass, degrees, remainder, repair⟩ :=
    packing
  let J := Σₗ i : Fin r, Fin (sizes i)
  let parent : J → Fin r := Sigma.fst
  let alive : Finset J := univ.filter fun i => pieces i ≠ []
  let full : Finset J := alive.filter fun i => L/2 < (pieces i).length
  let short : Finset J := alive \ full
  have shortCount : short.card ≤ r := by
    apply (card_le_card (show short ⊆ ({i ∈ univ | (pieces i).length ≤ L/2} : Finset J) from ?_)).trans remainder
    intro i on
    obtain ⟨live,small⟩ := mem_sdiff.mp on
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_of_not_gt (fun h => small (mem_filter.mpr ⟨live,h⟩))⟩
  have fullSubset : full ⊆ alive := filter_subset _ _
  have counted : short.card + full.card = alive.card := card_sdiff_add_card_eq_card fullSubset
  have shortFee : short.card ≤ ∑ i ∈ short, (pieces i).length := calc
    _ = ∑ _ ∈ short, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun i on =>
      Nat.pos_of_ne_zero (fun h => ((mem_filter.mp (mem_sdiff.mp on).1).2) (List.length_eq_zero_iff.mp h))
  have fullFee : C*full.card ≤ ∑ i ∈ full, (pieces i).length := calc
    _ = ∑ _ ∈ full, C := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun i h => Nat.succ_le_of_lt (mem_filter.mp h).2
  have splitMass : short.card + C*full.card ≤ M := calc
    _ ≤ (∑ i ∈ short, (pieces i).length) + ∑ i ∈ full, (pieces i).length :=
      Nat.add_le_add shortFee fullFee
    _ = ∑ i ∈ alive, (pieces i).length := sum_sdiff fullSubset
    _ ≤ ∑ i : J, (pieces i).length := sum_le_sum_of_subset (subset_univ alive)
    _ = M := mass
  let B := min r M
  have shortLe : short.card ≤ B := le_min shortCount (Nat.le_trans (Nat.le_add_right _ _) splitMass)
  have cPos : 0 < C := Nat.succ_pos _
  have pieceCount : alive.card ≤ occupiedPackingPieceBound r M L := by
    change alive.card ≤ B + (M-B)/C
    by_cases count : alive.card ≤ B
    · exact count.trans (Nat.le_add_right _ _)
    have parts : (alive.card-B) + (B-short.card) = full.card := by omega
    have shortPart : (B-short.card) + short.card = B := by omega
    have bill : C*(alive.card-B)+B ≤ M := calc
      _ = C*(alive.card-B)+((B-short.card)+short.card) := by rw [shortPart]
      _ ≤ C*(alive.card-B)+(C*(B-short.card)+short.card) := by
        exact Nat.add_le_add_left
          (Nat.add_le_add_right (by
            simpa only [Nat.one_mul] using Nat.mul_le_mul_right (B-short.card) cPos) _) _
      _ = short.card + C*((alive.card-B)+(B-short.card)) := by ring
      _ = short.card + C*full.card := by rw [parts]
      _ ≤ M := splitMass
    have sub : alive.card-B ≤ (M-B)/C :=
      (Nat.le_div_iff_mul_le cPos).2 (by
        have bound : C*(alive.card-B) ≤ M-B := by omega
        exact Nat.mul_comm _ _ ▸ bound)
    omega
  have mono : Monotone parent := by
    intro i j on
    rcases Sigma.Lex.le_def.mp on with ord | ⟨same, _⟩
    · exact ord.le
    · exact same.le
  obtain ⟨T, included, hit, liftMask, terminalCover⟩ :=
    exists_lifted_nested_terminal_cover_of_original_interior_cover parent mono
      (fun i => L < (rows i).length) original covers
      (fun {_ _} apart same left right => by
        by_contra! shortRow
        exact apart (intact same shortRow left right))
      (fun {i x y} => @step i x y) (fun {i j x} => @apart i j x)
  have charged : 64*T.card + 16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*M :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hit) _).trans chargeBudget
  obtain ⟨safe, ledger⟩ := repair T liftMask terminalCover
  let kept := erasePieceIncidences pieces T
  rw [inter_eq_right.mpr included] at ledger
  have sub (i : J) : (kept i).Sublist (pieces i) := erasePieceIncidences_sublist pieces T i
  have keptDegree (v : Fin n) : (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    apply le_trans (card_le_card (show occurrences (fun i => (kept i).toFinset) v ⊆
      occurrences (fun i => (pieces i).toFinset) v from ?_)) ((degrees v).trans_le (degree v))
    intro i on
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp
      ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp on))))
  have supported (i : J) (v : Fin n) (on : v ∈ kept i) : v ∈ vertices := by
    have inPieces := (sub i).subset on
    have appears : i ∈ occurrences (fun j => (pieces j).toFinset) v :=
      mem_occurrences.mpr (List.mem_toFinset.mpr inPieces)
    have originalOn : 0 < (occurrences (fun j => (rows j).toFinset) v).card := by
      rw [← degrees v]
      exact Finset.card_pos.mpr ⟨i,appears⟩
    obtain ⟨j,on⟩ := Finset.card_pos.mp originalOn
    exact vertexSupport j v (List.mem_toFinset.mp ((mem_occurrences
      (marks := fun j => (rows j).toFinset)).mp on))
  obtain ⟨v,vf,q,qf,clean,valid,allowed,retained,within,caps⟩ :=
    regularization_list_output_average_peel_charge_after_caps_on_support (half := true) (k := 6) (n := n) (p := p)
      kept (fun i => (sub i).nodup (proper i)) safe vertices alive
      (by simpa using card_le_univ vertices) (pieceCount.trans rowFit) supported
      (fun i live => mem_filter.mpr ⟨mem_univ _,fun empty =>
        live (List.sublist_nil.mp (empty ▸ sub i))⟩)
      (fun i => (sub i).length_le.trans (width i)) keptDegree
  have countReal : ((∑ i, (kept i).length : ℕ):ℝ) + T.card = M := by exact_mod_cast ledger
  have lReal : (alive.card:ℝ) ≤ occupiedPackingPieceBound r M L := by exact_mod_cast pieceCount
  have rowReal : (L:ℝ)*alive.card ≤ L*occupiedPackingPieceBound r M L :=
    mul_le_mul_of_nonneg_left lReal (by positivity)
  have eReal : (64:ℝ)*T.card + 16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*(M:ℝ) := by
    exact_mod_cast charged
  have enough : M ≤ 64*(∑ i, (clean i).length) := by
    exact_mod_cast (show (M:ℝ) ≤ 64*((∑ i, (clean i).length : ℕ):ℝ) by
      linarith only [countReal,rowReal,eReal,retained])
  have after : (∑ i, (kept i).length) + T.card = M := ledger
  exact ⟨v,vf,q,qf,clean,valid,allowed,enough,within.trans (by omega),caps⟩

/-- Charge the occupied rectangle. Each nonempty short piece consumes
one incidence before the remaining mass pays for the long pieces. -/
private theorem regularization_list_output_average_half_six_of_occupied_packing_and_cover
    {n p r D L : ℕ} (rows : Fin r → List (Fin n))
    (rowFit : occupiedPackingPieceBound r (∑ i, (rows i).length) L ≤ p)
    (vertices : Finset (Fin n)) (vertexSupport : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (packing :
      ∃ (sizes : Fin r → ℕ) (pieces : (Σₗ i : Fin r, Fin (sizes i)) → List (Fin n)),
        (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
        (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
        (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
        (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
        (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
        (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
          (occurrences (fun i => (rows i).toFinset) v).card) ∧
        ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin r, Fin (sizes i))).card ≤ r ∧
        ∀ (deleted : Finset ((Σₗ i : Fin r, Fin (sizes i)) × Fin n)),
          (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
            (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
          let kept := erasePieceIncidences pieces deleted
          HalfBridgeFree (Before kept) 6 ∧
            (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
              ∑ i, (rows i).length)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i c t, L < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨sizes,pieces,proper,width,step,apart,intact,mass,degrees,remainder,repair⟩ := packing
  exact regularization_list_output_average_half_six_of_masked_packing_and_cover
    rows rowFit vertices vertexSupport degree original
    ⟨sizes,pieces,proper,width,fun {i x y} => @step i x y,fun {i j x} => @apart i j x,
      fun {i j} => @intact i j,mass,degrees,remainder,fun deleted _ => repair deleted⟩
    covers chargeBudget

/-- The actual row count fits whenever the short remainders and the
mass bound on the longer pieces fit together. -/
private theorem regularization_list_output_average_half_six_of_packing_width_and_cover
    {n p r D L : ℕ} (rows : Fin r → List (Fin n))
    (rowFit : r + (∑ i, (rows i).length)/(L/2+1) ≤ p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (packing :
      ∃ (sizes : Fin r → ℕ) (pieces : (Σₗ i : Fin r, Fin (sizes i)) → List (Fin n)),
        (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
        (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
        (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
        (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
        (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
        (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
          (occurrences (fun i => (rows i).toFinset) v).card) ∧
        ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin r, Fin (sizes i))).card ≤ r ∧
        ∀ (deleted : Finset ((Σₗ i : Fin r, Fin (sizes i)) × Fin n)),
          (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
            (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
          let kept := erasePieceIncidences pieces deleted
          HalfBridgeFree (Before kept) 6 ∧
            (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
              ∑ i, (rows i).length)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i c t, L < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*n + L*r) ≤ 31*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let B := min r M
  let C := L/2+1
  let Q := occupiedPackingPieceBound r M L
  have b0 : B ≤ r := min_le_left _ _
  have cap : Q ≤ r + M/C := Nat.add_le_add b0 (Nat.div_le_div_right (Nat.sub_le _ _))
  have rowBill : L*Q ≤ L*r+2*M := calc
    _ ≤ L*(r+M/C) := Nat.mul_le_mul_left _ cap
    _ = L*r+L*(M/C) := Nat.mul_add _ _ _
    _ ≤ _ := Nat.add_le_add_left (by
      calc
        L*(M/C) ≤ (2*C)*(M/C) := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
        _ = 2*((M/C)*C) := by ring
        _ ≤ 2*M := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _
  apply regularization_list_output_average_half_six_of_occupied_packing_and_cover
    rows (cap.trans rowFit) univ (fun _ _ _ => mem_univ _) degree packing original covers
  simp only [card_univ,Fintype.card_fin]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left rowBill _)) _).trans (by
    change 64*original.card + 16*(D*n + (L*r+2*M)) ≤ 63*M
    omega)

/-- The combined degree, row, and cover cost can be charged before
packing. The original row count contributes its actual width cost. -/
private theorem regularization_list_output_average_half_six_of_third_rows_and_packing_cover
    {n p r D : ℕ} (rows : Fin r → List (Fin n))
    (hp : 0 < p) (few : 3*r ≤ p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (packing : let L := 3*(∑ i, (rows i).length)/p
      ∃ (sizes : Fin r → ℕ) (pieces : (Σₗ i : Fin r, Fin (sizes i)) → List (Fin n)),
        (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
        (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
        (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
        (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
        (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
        (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
          (occurrences (fun i => (rows i).toFinset) v).card) ∧
        ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin r, Fin (sizes i))).card ≤ r ∧
        ∀ (deleted : Finset ((Σₗ i : Fin r, Fin (sizes i)) × Fin n)),
          (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
            (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
          let kept := erasePieceIncidences pieces deleted
          HalfBridgeFree (Before kept) 6 ∧
            (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
              ∑ i, (rows i).length)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i c t, 3*(∑ j, (rows j).length)/p < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      let L := 3*M/p
      64*original.card + 16*(D*n + L*r) ≤ 31*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let L := 3*M/p
  let C := L/2+1
  have rounded : 3*M < (L+1)*p := (Nat.lt_mul_div_succ (3*M) hp).trans_eq (Nat.mul_comm _ _)
  have size : L+1 ≤ 2*C := by dsimp [C]; omega
  have widthCount : 3*(M/C) ≤ 2*p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < C from Nat.succ_pos (L/2))
    calc
      (3*(M/C))*C = 3*((M/C)*C) := by ring
      _ ≤ 3*M := Nat.mul_le_mul_left _ (Nat.div_mul_le_self M C)
      _ ≤ (L+1)*p := rounded.le
      _ ≤ (2*p)*C := by
        rw [show (2*p)*C = (2*C)*p by ring]
        exact Nat.mul_le_mul_right _ size
  exact regularization_list_output_average_half_six_of_packing_width_and_cover rows
    (show r+M/C ≤ p by omega) degree packing original covers chargeBudget

/-- Fit an unchanged-mass terminal packing and charge its long returns. -/
private theorem regularization_list_output_average_half_six_of_quarter_rows_and_packing_cover
    {n p r D : ℕ} (rows : Fin r → List (Fin n))
    (hp : 0 < p) (few : 4*r ≤ p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (packing : let L := 3*(∑ i, (rows i).length)/p
      ∃ (sizes : Fin r → ℕ) (pieces : (Σₗ i : Fin r, Fin (sizes i)) → List (Fin n)),
        (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
        (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
        (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
        (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
        (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
        (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
          (occurrences (fun i => (rows i).toFinset) v).card) ∧
        ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin r, Fin (sizes i))).card ≤ r ∧
        ∀ (deleted : Finset ((Σₗ i : Fin r, Fin (sizes i)) × Fin n)),
          (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
            (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
          let kept := erasePieceIncidences pieces deleted
          HalfBridgeFree (Before kept) 6 ∧
            (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
              ∑ i, (rows i).length)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i c t, 3*(∑ j, (rows j).length)/p < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (returnBudget : 64*original.card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let L := 3*M/p
  have rowCharge : 4*(L*r) ≤ 3*M := calc
    _ = L*(4*r) := by ring
    _ ≤ L*p := Nat.mul_le_mul_left _ few
    _ ≤ _ := Nat.div_mul_le_self _ _
  exact regularization_list_output_average_half_six_of_third_rows_and_packing_cover rows hp (by omega) degree packing original covers
    (show 64*original.card + 16*(D*n + L*r) ≤ 31*M by omega)

/-- Fit an unchanged-mass terminal packing and charge its long returns. -/
private theorem regularization_list_output_average_half_six_of_quarter_rows_and_packing
    {n p r D : ℕ} (rows : Fin r → List (Fin n))
    (hp : 0 < p) (few : 4*r ≤ p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (packing : let L := 3*(∑ i, (rows i).length)/p
      ∃ (sizes : Fin r → ℕ) (pieces : (Σₗ i : Fin r, Fin (sizes i)) → List (Fin n)),
        (∀ i, (pieces i).Nodup) ∧ (∀ i, (pieces i).length ≤ L) ∧
        (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
        (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
        (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
        (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
        (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
          (occurrences (fun i => (rows i).toFinset) v).card) ∧
        ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin r, Fin (sizes i))).card ≤ r ∧
        ∀ (deleted : Finset ((Σₗ i : Fin r, Fin (sizes i)) × Fin n)),
          (∀ j c t, EarlierNestedReturnTerminalPair rows pieces (fun i => i.fst) j c t →
            (j,t) ∈ deleted ∨ (c,t) ∈ deleted) →
          let kept := erasePieceIncidences pieces deleted
          HalfBridgeFree (Before kept) 6 ∧
            (∑ i, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
              ∑ i, (rows i).length)
    (returnBudget : 64*(originalEarlierInteriorReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  classical
  refine regularization_list_output_average_half_six_of_quarter_rows_and_packing_cover rows hp few degree degreeBudget packing
    (originalEarlierInteriorReturnArcTerminalsOn rows _) ?_ returnBudget
  intro i c t wide edge
  obtain ⟨a,u,s,v,z,early,ia,ac,enter,inner,exit,first,last⟩ := edge
  apply Or.inr
  simp only [originalEarlierInteriorReturnArcTerminalsOn, mem_filter]
  exact ⟨mem_pieceIncidences.mpr ⟨mem_univ _,last.2.1⟩,
    i,a,u,s,v,z,wide,early,ia,ac,enter,inner,exit,first,last⟩

/-- The original return charge fits output-average caps when each old
full-three river, first arc, and earlier final arc fits the split width.
The partner-unique input uses a quarter of the row budget and the
witness retains at least `M/64`. -/
theorem regularization_list_output_average_half_six_of_quarter_rows_and_short_three_bridge_roles
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 4*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (short : ∀ b : Bridge (Before rows) 1,
      (rows b.river).length ≤ 3*(∑ i, (rows i).length)/p ∧
      (rows (b.arc 0)).length ≤ 3*(∑ i, (rows i).length)/p ∧
      (b.arc 1 < b.arc 0 → (rows (b.arc 1)).length ≤ 3*(∑ i, (rows i).length)/p))
    (returnBudget : 64*(originalEarlierReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have widthPos : 0 < 3*(∑ i, (rows i).length)/p :=
    (Nat.le_div_iff_mul_le hp).2 (by omega)
  exact regularization_list_output_average_half_six_of_quarter_rows_and_packing rows hp few degree degreeBudget
    (exists_halfSix_packing_with_terminal_cover_of_short_three_bridge_roles rows simple half unique widthPos short)
    ((Nat.mul_le_mul_left _ (card_le_card (originalEarlierInteriorReturnArcTerminalsOn_subset rows _))).trans
      returnBudget)

/-- With protected corner packing, only original return terminals
whose overlong closing rows contain the two earlier corners are charged. -/
theorem regularization_list_output_average_half_six_of_quarter_rows_and_interior_returns
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 4*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (marked : Fin r → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows (3*(∑ j, (rows j).length)/p) i (marked i)).card ≤
      3*(∑ j, (rows j).length)/p)
    (protects : ThreeBridgeCornersMarked rows marked)
    (returnBudget : 64*(originalEarlierInteriorReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have widthPos : 0 < 3*(∑ i, (rows i).length)/p :=
    (Nat.le_div_iff_mul_le hp).2 (by omega)
  exact regularization_list_output_average_half_six_of_quarter_rows_and_packing rows hp few degree degreeBudget
    (exists_halfSix_packing_with_terminal_cover_of_protected_three_bridge_corners
      rows simple half unique widthPos marked fits protects)
    returnBudget

/-- A mixed cover of original nested return terminals can charge either
endpoint, before the protected corner packing is chosen. -/
theorem regularization_list_output_average_half_six_of_quarter_rows_and_original_interior_cover
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 4*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (marked : Fin r → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows (3*(∑ j, (rows j).length)/p) i (marked i)).card ≤
      3*(∑ j, (rows j).length)/p)
    (protects : ThreeBridgeCornersMarked rows marked)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i c t, 3*(∑ j, (rows j).length)/p < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (returnBudget : 64*original.card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have widthPos : 0 < 3*(∑ i, (rows i).length)/p :=
    (Nat.le_div_iff_mul_le hp).2 (by omega)
  exact regularization_list_output_average_half_six_of_quarter_rows_and_packing_cover rows hp few degree degreeBudget
    (exists_halfSix_packing_with_terminal_cover_of_protected_three_bridge_corners
      rows simple half unique widthPos marked fits protects)
    original covers returnBudget

/-- The sum of the per-terminal endpoint minima bounds the original cover. -/
theorem regularization_list_output_average_half_six_of_quarter_rows_and_terminal_minima
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 4*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (marked : Fin r → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows (3*(∑ j, (rows j).length)/p) i (marked i)).card ≤
      3*(∑ j, (rows j).length)/p)
    (protects : ThreeBridgeCornersMarked rows marked)
    (returnBudget : let overlong := fun i => 3*(∑ j, (rows j).length)/p < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨original, card, covers⟩ := exists_original_interior_cover_of_terminal_minima rows
    (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)
  exact regularization_list_output_average_half_six_of_quarter_rows_and_original_interior_cover
    rows simple half unique hp few dense degree degreeBudget marked fits protects original covers
    (card.symm ▸ returnBudget)

/-- Fit the paired corner components and use the per-terminal
cover allowance to retain at least M/64. -/
theorem regularization_list_output_average_half_six_of_quarter_rows_and_linked_corner_components
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 4*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (fits : let L := 3*(∑ j, (rows j).length)/p
      ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (returnBudget : let overlong := fun i => 3*(∑ j, (rows j).length)/p < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have widthPos : 0 < 3*(∑ i, (rows i).length)/p :=
    (Nat.le_div_iff_mul_le hp).2 (by omega)
  obtain ⟨original, card, covers⟩ := exists_original_interior_cover_of_terminal_minima rows
    (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)
  exact regularization_list_output_average_half_six_of_quarter_rows_and_packing_cover
    rows hp few degree degreeBudget
    (exists_halfSix_packing_with_terminal_cover_of_small_corner_components rows simple half unique widthPos fits)
    original covers (card.symm ▸ returnBudget)

/-- Fit up to one third of the row budget under the combined cover and cap charge. -/
theorem regularization_list_output_average_half_six_of_third_rows_and_combined_linked_corner_charge
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 3*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (fits : let L := 3*(∑ j, (rows j).length)/p
      ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (chargeBudget : let M := ∑ i, (rows i).length
      let L := 3*M/p
      let overlong := fun i => L < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) + 16*(D*n + L*r) ≤ 31*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have widthPos : 0 < 3*(∑ i, (rows i).length)/p :=
    (Nat.le_div_iff_mul_le hp).2 (by omega)
  obtain ⟨original, card, covers⟩ := exists_original_interior_cover_of_terminal_minima rows
    (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)
  exact regularization_list_output_average_half_six_of_third_rows_and_packing_cover
    rows hp few degree
    (exists_halfSix_packing_with_terminal_cover_of_small_corner_components rows simple half unique widthPos fits)
    original covers (card.symm ▸ chargeBudget)

/-- Use a chosen positive width when both the piece count and
the combined cover and cap charges fit. -/
theorem regularization_list_output_average_half_six_of_linked_corner_packing_charge
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (widthPos : 0 < L)
    (rowFit : r + (∑ i, (rows i).length)/(L/2+1) ≤ p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (fits : ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (chargeBudget : let M := ∑ i, (rows i).length
      let overlong := fun i => L < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) + 16*(D*n + L*r) ≤ 31*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨original, card, covers⟩ := exists_original_interior_cover_of_terminal_minima rows
    (fun i => L < (rows i).length)
  exact regularization_list_output_average_half_six_of_packing_width_and_cover
    rows rowFit degree
    (exists_halfSix_packing_with_terminal_cover_of_small_corner_components rows simple half unique widthPos fits)
    original covers (card.symm ▸ chargeBudget)

/-- A supplied cover and the occupied support control the loss at a
chosen width. The budget counts only nonempty pieces. -/
theorem regularization_list_output_average_half_six_of_occupied_linked_packing_cover
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (widthPos : 0 < L)
    (rowFit : occupiedPackingPieceBound r (∑ i, (rows i).length) L ≤ p)
    (vertices : Finset (Fin n)) (vertexSupport : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (fits : ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i c t, L < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  exact regularization_list_output_average_half_six_of_occupied_packing_and_cover
    rows rowFit vertices vertexSupport degree
    (exists_halfSix_packing_with_terminal_cover_of_small_corner_components rows simple half unique widthPos fits)
    original covers chargeBudget

/-- Charge one mask that erases unwanted corner incidences and covers
overlong interior returns. Only corner pairs outside that mask need to
fit within their linked components. -/
theorem regularization_list_output_average_half_six_of_masked_linked_packing_cover
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (widthPos : 0 < L)
    (rowFit : occupiedPackingPieceBound r (∑ i, (rows i).length) L ≤ p)
    (vertices : Finset (Fin n)) (vertexSupport : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (fits : ∀ i x, x ∈ rows i →
      (linkedAlignedPathVertices rows L (unmaskedThreeBridgeCornerPairOn rows original) i x).card ≤ L)
    (covers : ∀ i c t, L < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  exact regularization_list_output_average_half_six_of_masked_packing_and_cover
    rows rowFit vertices vertexSupport degree original
    (exists_halfSix_packing_with_terminal_cover_of_small_unmasked_corner_components
      rows simple half unique widthPos original fits)
    covers chargeBudget

/-- Use only the supplied occupied support in the degree charge and
the incidence-funded bound on nonempty pieces in the row charge. -/
theorem regularization_list_output_average_half_six_of_occupied_linked_packing_charge
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (widthPos : 0 < L)
    (rowFit : occupiedPackingPieceBound r (∑ i, (rows i).length) L ≤ p)
    (vertices : Finset (Fin n)) (vertexSupport : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (fits : ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (chargeBudget : let M := ∑ i, (rows i).length
      let overlong := fun i => L < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) +
        16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨original, card, covers⟩ := exists_original_interior_cover_of_terminal_minima rows
    (fun i => L < (rows i).length)
  exact regularization_list_output_average_half_six_of_occupied_linked_packing_cover
    rows simple half unique widthPos rowFit vertices vertexSupport degree fits
    original covers (card.symm ▸ chargeBudget)

/-- The half-six packing and original return charge only require
the marked three-bridge corners and their whole aligned chunks to fit.
The witness keeps both budgets and at least `M/64` with output averages. -/
theorem regularization_list_output_average_half_six_of_quarter_rows_and_protected_three_bridge_corners
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 4*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (marked : Fin r → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows (3*(∑ j, (rows j).length)/p) i (marked i)).card ≤
      3*(∑ j, (rows j).length)/p)
    (protects : ThreeBridgeCornersMarked rows marked)
    (returnBudget : 64*(originalEarlierReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_quarter_rows_and_interior_returns rows simple half unique hp few dense degree degreeBudget marked fits protects
    ((Nat.mul_le_mul_left _ (card_le_card (originalEarlierInteriorReturnArcTerminalsOn_subset rows _))).trans
      returnBudget)

/-- A quarter of the original row budget, a degree cap close to the
mean, and short original full-three rows give an output-average
half-six witness if few earlier returns close on an overlong row.
The retained input is partner-unique and the witness keeps `M/64`. -/
theorem regularization_list_output_average_half_six_of_quarter_rows_and_long_original_returns
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 4*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (short : ∀ b : Bridge (Before rows) 1,
      (rows b.river).length ≤ 3*(∑ i, (rows i).length)/p ∧
      ∀ a, (rows (b.arc a)).length ≤ 3*(∑ i, (rows i).length)/p)
    (returnBudget : 64*(originalEarlierReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_quarter_rows_and_short_three_bridge_roles
    rows simple half unique hp few dense degree degreeBudget
    (fun b => ⟨(short b).1, (short b).2 0, fun _ => (short b).2 1⟩) returnBudget

/-- Bounding the charge for all original closing rows also suffices. -/
theorem regularization_list_output_average_half_six_of_quarter_rows_and_original_returns
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (few : 4*r ≤ p) (dense : p ≤ ∑ i, (rows i).length)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (short : ∀ b : Bridge (Before rows) 1,
      (rows b.river).length ≤ 3*(∑ i, (rows i).length)/p ∧
      ∀ a, (rows (b.arc a)).length ≤ 3*(∑ i, (rows i).length)/p)
    (returnBudget : 64*(originalEarlierReturnArcTerminals rows).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_quarter_rows_and_long_original_returns
    rows simple half unique hp few dense degree degreeBudget short
  exact (Nat.mul_le_mul_left _ (card_le_card (originalEarlierReturnArcTerminalsOn_subset rows _))).trans
    returnBudget

/-- With room for distinct endpoint pairs, the role-specific criterion
gives distinct nonempty rows and retains at least `M/1152`. -/
theorem regularization_literal_output_average_half_six_of_quarter_rows_and_short_three_bridge_roles
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 4*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (short : ∀ b : Bridge (Before rows) 1,
      (rows b.river).length ≤ 3*(∑ i, (rows i).length)/p ∧
      (rows (b.arc 0)).length ≤ 3*(∑ i, (rows i).length)/p ∧
      (b.arc 1 < b.arc 0 → (rows (b.arc 1)).length ≤ 3*(∑ i, (rows i).length)/p))
    (returnBudget : 64*(originalEarlierReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_quarter_rows_and_short_three_bridge_roles
        rows simple half unique hp few dense degree degreeBudget short returnBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- Protected corner packing gives a distinct nonempty output-average
witness retaining at least `M/1152` when the literal budgets fit. -/
theorem regularization_literal_output_average_half_six_of_quarter_rows_and_protected_three_bridge_corners
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 4*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (marked : Fin r → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows (3*(∑ j, (rows j).length)/p) i (marked i)).card ≤
      3*(∑ j, (rows j).length)/p)
    (protects : ThreeBridgeCornersMarked rows marked)
    (returnBudget : 64*(originalEarlierReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_quarter_rows_and_protected_three_bridge_corners
        rows simple half unique hp few dense degree degreeBudget marked fits protects returnBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The interior-return budget also gives the distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_quarter_rows_and_interior_returns
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 4*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (marked : Fin r → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows (3*(∑ j, (rows j).length)/p) i (marked i)).card ≤
      3*(∑ j, (rows j).length)/p)
    (protects : ThreeBridgeCornersMarked rows marked)
    (returnBudget : 64*(originalEarlierInteriorReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_quarter_rows_and_interior_returns
        rows simple half unique hp few dense degree degreeBudget marked fits protects returnBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The mixed original cover gives the distinct nonempty output
under the same literal budget guard. -/
theorem regularization_literal_output_average_half_six_of_quarter_rows_and_original_interior_cover
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 4*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (marked : Fin r → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows (3*(∑ j, (rows j).length)/p) i (marked i)).card ≤
      3*(∑ j, (rows j).length)/p)
    (protects : ThreeBridgeCornersMarked rows marked)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i c t, 3*(∑ j, (rows j).length)/p < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (returnBudget : 64*original.card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_quarter_rows_and_original_interior_cover
        rows simple half unique hp few dense degree degreeBudget marked fits protects original covers returnBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The per-terminal endpoint count gives the distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_quarter_rows_and_terminal_minima
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 4*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (marked : Fin r → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows (3*(∑ j, (rows j).length)/p) i (marked i)).card ≤
      3*(∑ j, (rows j).length)/p)
    (protects : ThreeBridgeCornersMarked rows marked)
    (returnBudget : let overlong := fun i => 3*(∑ j, (rows j).length)/p < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨original, card, covers⟩ := exists_original_interior_cover_of_terminal_minima rows
    (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)
  exact regularization_literal_output_average_half_six_of_quarter_rows_and_original_interior_cover
    rows simple half unique hn hp few vertexMass dense pCap degree degreeBudget marked fits protects original covers
    (card.symm ▸ returnBudget)

/-- The component criterion also gives the distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_quarter_rows_and_linked_corner_components
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 4*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (fits : let L := 3*(∑ j, (rows j).length)/p
      ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (returnBudget : let overlong := fun i => 3*(∑ j, (rows j).length)/p < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_quarter_rows_and_linked_corner_components
        rows simple half unique hp few dense degree degreeBudget fits returnBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- Fit up to one third of the row budget under the combined cover and cap charge. -/
theorem regularization_literal_output_average_half_six_of_third_rows_and_combined_linked_corner_charge
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 3*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (fits : let L := 3*(∑ j, (rows j).length)/p
      ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (chargeBudget : let M := ∑ i, (rows i).length
      let L := 3*M/p
      let overlong := fun i => L < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) + 16*(D*n + L*r) ≤ 31*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_third_rows_and_combined_linked_corner_charge
        rows simple half unique hp few dense degree fits chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- Use a chosen positive width when both the piece count and
the combined cover and cap charges fit. -/
theorem regularization_literal_output_average_half_six_of_linked_corner_packing_charge
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (widthPos : 0 < L)
    (rowFit : r + (∑ i, (rows i).length)/(L/2+1) ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (fits : ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (chargeBudget : let M := ∑ i, (rows i).length
      let overlong := fun i => L < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) + 16*(D*n + L*r) ≤ 31*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_linked_corner_packing_charge
        rows simple half unique widthPos rowFit degree fits chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The occupied-support charge also gives a distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_occupied_linked_packing_charge
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (widthPos : 0 < L)
    (rowFit : occupiedPackingPieceBound r (∑ i, (rows i).length) L ≤ p)
    (vertices : Finset (Fin n)) (vertexSupport : ∀ i v, v ∈ rows i → v ∈ vertices)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (fits : ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L (ThreeBridgeCornerPairOn rows) i x).card ≤ L)
    (chargeBudget : let M := ∑ i, (rows i).length
      let overlong := fun i => L < (rows i).length
      64*(∑ t, min (originalInteriorClosingRowsAt rows overlong t).card
        (originalInteriorFinalRowsAt rows overlong t).card) +
        16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_occupied_linked_packing_charge
        rows simple half unique widthPos rowFit vertices vertexSupport degree fits chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The single-mask charge also gives distinct nonempty output. -/
theorem regularization_literal_output_average_half_six_of_masked_linked_packing_cover
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (widthPos : 0 < L)
    (rowFit : occupiedPackingPieceBound r (∑ i, (rows i).length) L ≤ p)
    (vertices : Finset (Fin n)) (vertexSupport : ∀ i v, v ∈ rows i → v ∈ vertices)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (fits : ∀ i x, x ∈ rows i →
      (linkedAlignedPathVertices rows L (unmaskedThreeBridgeCornerPairOn rows original) i x).card ≤ L)
    (covers : ∀ i c t, L < (rows i).length →
      OriginalEarlierInteriorReturnTerminalPair rows i c t → (i,t) ∈ original ∨ (c,t) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedPackingPieceBound r M L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_masked_linked_packing_cover
        rows simple half unique widthPos rowFit vertices vertexSupport degree original fits covers chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The same original-return criterion gives a distinct nonempty
output when the ambient budgets admit distinct endpoint pairs. -/
theorem regularization_literal_output_average_half_six_of_quarter_rows_and_long_original_returns
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 4*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (short : ∀ b : Bridge (Before rows) 1,
      (rows b.river).length ≤ 3*(∑ i, (rows i).length)/p ∧
      ∀ a, (rows (b.arc a)).length ≤ 3*(∑ i, (rows i).length)/p)
    (returnBudget : 64*(originalEarlierReturnArcTerminalsOn rows
      (fun i => 3*(∑ j, (rows j).length)/p < (rows i).length)).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_literal_output_average_half_six_of_quarter_rows_and_short_three_bridge_roles
    rows simple half unique hn hp few vertexMass dense pCap degree degreeBudget
    (fun b => ⟨(short b).1, (short b).2 0, fun _ => (short b).2 1⟩) returnBudget

/-- The distinct nonempty witness also follows from a bound that counts
all closing rows. -/
theorem regularization_literal_output_average_half_six_of_quarter_rows_and_original_returns
    {n p r D : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (few : 4*r ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (degreeBudget : 8*(D*n) ≤ 9*(∑ i, (rows i).length))
    (short : ∀ b : Bridge (Before rows) 1,
      (rows b.river).length ≤ 3*(∑ i, (rows i).length)/p ∧
      ∀ a, (rows (b.arc a)).length ≤ 3*(∑ i, (rows i).length)/p)
    (returnBudget : 64*(originalEarlierReturnArcTerminals rows).card ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_literal_output_average_half_six_of_quarter_rows_and_long_original_returns
    rows simple half unique hn hp few vertexMass dense pCap degree degreeBudget short
  exact (Nat.mul_le_mul_left _ (card_le_card (originalEarlierReturnArcTerminalsOn_subset rows _))).trans
    returnBudget

/-- Cover a crossing opposite comparison at any of its four original
incidences. Only comparisons lying in one block on the reverse row can
remain after the consecutive split. -/
def ContiguousOppositeCover {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ)
    (original : Finset (Fin r × Fin n)) : Prop :=
  ∀ i q x y, i ≠ q → Before rows i x y → Before rows q y x →
    (rows i).idxOf x/L ≠ (rows i).idxOf y/L →
    (rows q).idxOf y/L = (rows q).idxOf x/L →
    (i,x) ∈ original ∨ (i,y) ∈ original ∨ (q,y) ∈ original ∨ (q,x) ∈ original

private theorem contiguousOppositeCover_of_unique {n r L : ℕ} {rows : Fin r → List (Fin n)}
    {original : Finset (Fin r × Fin n)}
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) :
    ContiguousOppositeCover rows L original := by
  intro i q x y different forward back _ _
  exact (listBefore_ne forward (unique different forward.1 back.2.1 forward.2.1 back.1)).elim

/-- For separated sibling blocks, the crossing tests depend only on
their original block labels and surviving incidences. The erased
cells are precisely the occupied copies of the marked source cells. -/
theorem halfSix_erase_separated_blocks_of_crossing_covers_with_marks
    {n r : ℕ} {J : Type*} [LinearOrder J] [Fintype J]
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (pieces : J → List (Fin n)) (parent : J → Fin r) (mono : Monotone parent)
    (tag : Fin r → Fin n → ℕ) (label : J → ℕ)
    (membership : ∀ j x, x ∈ pieces j ↔ x ∈ rows (parent j) ∧ tag (parent j) x = label j)
    (originalSub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (separated : ∀ ⦃i j⦄, i ≠ j → parent i = parent j →
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before rows (parent i) x y) ∨
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before rows (parent i) y x))
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ∀ i q x y, i ≠ q → Before rows i x y → Before rows q y x →
      tag i x ≠ tag i y → tag q y = tag q x →
      (i,x) ∈ original ∨ (i,y) ∈ original ∨ (q,y) ∈ original ∨ (q,x) ∈ original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y → tag i x ≠ tag i y →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      (∀ j x, (j,x) ∈ deleted ↔ x ∈ pieces j ∧ (parent j,x) ∈ original) ∧
      HalfBridgeFree (Before (erasePieceIncidences pieces deleted)) 6 ∧
      (∑ j, (erasePieceIncidences pieces deleted j).length) + deleted.card = ∑ j, (pieces j).length := by
  have simplePieces (j : J) : (pieces j).Nodup := (originalSub j).nodup (simple (parent j))
  have steps {i : J} {x y : Fin n} (h : Before pieces i x y) : Before rows (parent i) x y :=
    listBefore_of_sublist (paths := fun j : J => rows (parent j)) (simple (parent i)) (originalSub i) h
  obtain ⟨deleted,inside,card,marked⟩ := exists_occupied_lift_of_original_incidence_mask (pieces := pieces)
    parent original (fun {i j x} => @apart i j x)
  let kept := erasePieceIncidences pieces deleted
  have sub (i : J) : (kept i).Sublist (pieces i) := erasePieceIncidences_sublist pieces deleted i
  have lift {i x y} (h : Before kept i x y) : Before pieces i x y :=
    listBefore_of_sublist (simplePieces i) (sub i) h
  have unmarked {i : J} {x : Fin n} (on : x ∈ kept i) : (parent i,x) ∉ original := by
    intro hit
    exact (mem_erasePieceIncidences.mp on).2 ((marked i x).mpr ⟨(sub i).subset on,hit⟩)
  have sameBlock {i j : J} {x y : Fin n} (same : parent i = parent j)
      (first : x ∈ kept i) (last : y ∈ kept j)
      (agree : tag (parent i) x = tag (parent i) y) : i = j := by
    have firstOn := (sub i).subset first
    have dataX := (membership i x).mp firstOn
    have dataY := (membership j y).mp ((sub j).subset last)
    have cross : x ∈ pieces j := by
      refine (membership j x).mpr ⟨same ▸ dataX.1,?_⟩
      exact (congrArg (fun k => tag k x) same.symm).trans
        (agree.trans ((congrArg (fun k => tag k y) same).trans dataY.2))
    by_contra different
    exact apart different same firstOn cross
  have opposite {i j q : J} {x y : Fin n} (same : parent i = parent j) (different : parent i ≠ parent q)
      (forward : Before rows (parent i) x y) (backward : Before kept q y x)
      (left : x ∈ kept i) (right : y ∈ kept j) : i = j := by
    apply sameBlock same left right
    by_contra crossing
    have yBlock := ((membership q y).mp ((sub q).subset backward.1)).2
    have xBlock := ((membership q x).mp ((sub q).subset backward.2.1)).2
    rcases oppositeCover (parent i) (parent q) x y different forward (steps (lift backward)) crossing
        (yBlock.trans xBlock.symm) with hit | hit | hit | hit
    · exact unmarked left hit
    · exact unmarked right (same ▸ hit)
    · exact unmarked backward.1 hit
    · exact unmarked backward.2.1 hit
  have cornerTogether {i j : J} {x y : Fin n} (same : parent i = parent j)
      (first : x ∈ kept i) (last : y ∈ kept j)
      (corner : ThreeBridgeCornerPairOn rows (parent i) x y) : i = j := by
    apply sameBlock same first last
    by_contra crossing
    rcases covers (parent i) x y corner crossing with hit | hit
    · exact unmarked first hit
    · exact unmarked last (same ▸ hit)
  have cornerSafe := fun (old : Bridge (Before rows) 1) (i j : J)
      (same : parent i = parent j)
      (role : (parent i = old.river ∧ old.vertex 0 ∈ kept i ∧ old.vertex 2 ∈ kept j) ∨
        (parent i = old.arc 0 ∧ old.vertex 0 ∈ kept i ∧ old.vertex 1 ∈ kept j) ∨
        (parent i = old.arc 1 ∧ old.arc 1 < old.arc 0 ∧
          old.vertex 1 ∈ kept i ∧ old.vertex 2 ∈ kept j)) => show i = j from by
    rcases role with ⟨r,x,z⟩ | ⟨a,x,y⟩ | ⟨a,early,x,y⟩
    · exact cornerTogether same x z ⟨old,Or.inl ⟨r,rfl,rfl⟩⟩
    · exact cornerTogether same x y ⟨old,Or.inr (Or.inl ⟨a,rfl,rfl⟩)⟩
    · exact cornerTogether same x y ⟨old,Or.inr (Or.inr ⟨a,early,rfl,rfl⟩)⟩
  have safe : HalfBridgeFree (Before kept) 6 := by
    refine halfSixFree_of_cohabiting_three_bridge_corners_and_earlier_nested_right_return_test parent mono
      (fun {_ _ _} h => steps (lift h))
      (fun {_ _ _} different same left right =>
        apart different same ((sub _).subset left) ((sub _).subset right))
      (fun {i j q x y} => @opposite i j q x y) half (fun old {i j} => cornerSafe old i j) ?_
    intro i j a c u v t w z different same _ _ _ outer inner start stop _ _ _
    obtain forward | reverse :=
      separated different same
    · exact (forward ((lift outer).2.1) ((lift inner).2.1)).2.2.asymm stop.2.2
    · exact (reverse ((lift outer).1) ((lift inner).1)).2.2.asymm start.2.2
  have tally := erasePieceIncidences_mass_add_loss simplePieces univ deleted
  change (∑ i : J, (kept i).length) + (pieceIncidences pieces univ ∩ deleted).card =
    ∑ i : J, (pieces i).length at tally
  rw [inter_eq_right.mpr inside] at tally
  exact ⟨deleted,inside,card,marked,safe,tally⟩

/-- For separated sibling blocks, the crossing tests depend only on
their original block labels and surviving incidences. -/
theorem halfSix_erase_separated_blocks_of_crossing_covers
    {n r : ℕ} {J : Type*} [LinearOrder J] [Fintype J]
    (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (pieces : J → List (Fin n)) (parent : J → Fin r) (mono : Monotone parent)
    (tag : Fin r → Fin n → ℕ) (label : J → ℕ)
    (membership : ∀ j x, x ∈ pieces j ↔ x ∈ rows (parent j) ∧ tag (parent j) x = label j)
    (originalSub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (apart : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (separated : ∀ ⦃i j⦄, i ≠ j → parent i = parent j →
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before rows (parent i) x y) ∨
      (∀ ⦃x y⦄, x ∈ pieces i → y ∈ pieces j → Before rows (parent i) y x))
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ∀ i q x y, i ≠ q → Before rows i x y → Before rows q y x →
      tag i x ≠ tag i y → tag q y = tag q x →
      (i,x) ∈ original ∨ (i,y) ∈ original ∨ (q,y) ∈ original ∨ (q,x) ∈ original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y → tag i x ≠ tag i y →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      HalfBridgeFree (Before (erasePieceIncidences pieces deleted)) 6 ∧
      (∑ j, (erasePieceIncidences pieces deleted j).length) + deleted.card = ∑ j, (pieces j).length := by
  obtain ⟨deleted,inside,card,_,safe,tally⟩ :=
    halfSix_erase_separated_blocks_of_crossing_covers_with_marks
      rows simple half pieces parent mono tag label membership originalSub
      (fun {i j x} => @apart i j x) (fun {i j} => @separated i j) original oppositeCover covers
  exact ⟨deleted,inside,card,safe,tally⟩

/-- A consecutive split cannot form a nested return on two sibling pieces.
A mask can also repair the crossing corner pairs and the opposite
comparisons that would otherwise survive the split. -/
theorem halfSix_erase_contiguous_of_crossing_corner_cover_and_opposites
    {n r L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ContiguousOppositeCover rows L original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf x / L ≠ (rows i).idxOf y / L →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    let pieces := splitListPaths rows L
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      HalfBridgeFree (Before (erasePieceIncidences pieces deleted)) 6 ∧
      (∑ j, (erasePieceIncidences pieces deleted j).length) + deleted.card = ∑ i, (rows i).length := by
  let J := ListBlockIndex rows L
  let pieces := splitListPaths rows L
  let parent (j : J) := j.fst
  have mono : Monotone parent := by
    intro i j le
    rcases Sigma.Lex.le_def.mp le with h | ⟨h,_⟩
    · exact h.le
    · exact h.le
  obtain ⟨deleted,inside,card,safe,tally⟩ :=
    halfSix_erase_separated_blocks_of_crossing_covers rows simple half pieces parent mono
      (fun i x => (rows i).idxOf x/L) (fun j => j.snd.val)
      (fun _ _ => mem_localPathBlock) (fun _ => List.filter_sublist)
      (fun {_ _ _} => splitListPaths_disjoint)
      (fun {_ _} => contiguousBlocks_separated (paths := rows) (width := L))
      original oppositeCover covers
  exact ⟨deleted,inside,card,safe,tally.trans (splitListPaths_size rows simple L)⟩

/-- A consecutive split cannot form a nested return on two sibling pieces.
With unique intersections, a mask meeting every corner pair cut by that
split suffices to keep the half-six exclusion after erasure. -/
theorem halfSix_erase_contiguous_of_crossing_corner_cover
    {n r L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf x / L ≠ (rows i).idxOf y / L →
      (i,x) ∈ original ∨ (i,y) ∈ original) :
    let pieces := splitListPaths rows L
    ∃ deleted ⊆ pieceIncidences pieces univ, deleted.card ≤ original.card ∧
      HalfBridgeFree (Before (erasePieceIncidences pieces deleted)) 6 ∧
      (∑ j, (erasePieceIncidences pieces deleted j).length) + deleted.card = ∑ i, (rows i).length :=
  halfSix_erase_contiguous_of_crossing_corner_cover_and_opposites rows simple half original
    (contiguousOppositeCover_of_unique (fun {i j x y} => @unique i j x y)) covers

/-- Count the nonempty blocks of the ordinary consecutive split. -/
def occupiedContiguousPieceCount {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ) : ℕ :=
  (univ.filter fun j : ListBlockIndex rows L => splitListPaths rows L j ≠ []).card

/-- For consecutive blocks, one mask covers crossing corner links and
surviving opposite comparisons. Charge the covering support
and the nonempty block count to obtain the output-average caps. -/
theorem regularization_list_output_average_half_six_of_contiguous_corner_cover_and_opposites
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (rowFit : occupiedContiguousPieceCount rows L ≤ p)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ContiguousOppositeCover rows L original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf x / L ≠ (rows i).idxOf y / L →
      (i,x) ∈ original ∨ (i,y) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedContiguousPieceCount rows L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let J := ListBlockIndex rows L
  let pieces := splitListPaths rows L
  obtain ⟨deleted,_,cost,safe,ledger⟩ :=
    halfSix_erase_contiguous_of_crossing_corner_cover_and_opposites rows simple half original oppositeCover covers
  let kept := erasePieceIncidences pieces deleted
  have sub (i : J) : (kept i).Sublist (pieces i) := erasePieceIncidences_sublist pieces deleted i
  have occupied (i : J) (v : Fin n) (on : v ∈ kept i) : v ∈ vertices :=
    support i.fst v (mem_localPathBlock.mp ((sub i).subset on)).1
  have keptDegree (v : Fin n) : (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    apply le_trans (card_le_card (show occurrences (fun i => (kept i).toFinset) v ⊆
      occurrences (fun i => (pieces i).toFinset) v from ?_)) ((splitListPaths_degree rows L v).trans (degree v))
    intro i on
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp
      ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp on))))
  let active : Finset J := univ.filter fun j => pieces j ≠ []
  have count : active.card = occupiedContiguousPieceCount rows L := rfl
  obtain ⟨v,vf,q,qf,clean,valid,allowed,retained,within,caps⟩ :=
    regularization_list_output_average_peel_charge_after_caps_on_support (half := true) (k := 6)
      kept (fun i => (sub i).nodup (List.filter_sublist.nodup (simple i.fst))) safe
      vertices active (by simpa using card_le_univ vertices)
      (count.le.trans rowFit) occupied
      (fun i live => mem_filter.mpr ⟨mem_univ _,fun empty =>
        live (List.sublist_nil.mp (empty ▸ sub i))⟩)
      (fun i => (sub i).length_le.trans (localPathBlock_length _ (simple i.fst) positive i.snd.val)) keptDegree
  have charged : 64*deleted.card+16*(D*vertices.card+L*active.card) ≤ 63*M :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _).trans (count.symm ▸ chargeBudget)
  have chargeReal : (64:ℝ)*deleted.card+16*(D*vertices.card+L*active.card) ≤ 63*(M:ℝ) := by
    exact_mod_cast charged
  have massReal : (↑(∑ j, (kept j).length) : ℝ) + deleted.card = M := by exact_mod_cast ledger
  have enough : M ≤ 64*(∑ i, (clean i).length) := by
    exact_mod_cast (show (M:ℝ) ≤ 64*((∑ i, (clean i).length : ℕ):ℝ) by
      linarith only [chargeReal,massReal,retained])
  have after : (∑ j, (kept j).length) + deleted.card = M := ledger
  exact ⟨v,vf,q,qf,clean,valid,allowed,enough,within.trans (by omega),caps⟩

/-- For unique intersections, consecutive blocks need only a cover of
the corner links cut by their boundaries. Charge the covering support
and the nonempty block count to obtain the output-average caps. -/
theorem regularization_list_output_average_half_six_of_contiguous_corner_cover
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (positive : 0 < L) (rowFit : occupiedContiguousPieceCount rows L ≤ p)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf x / L ≠ (rows i).idxOf y / L →
      (i,x) ∈ original ∨ (i,y) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedContiguousPieceCount rows L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_contiguous_corner_cover_and_opposites rows simple half positive rowFit
    vertices support degree original
    (contiguousOppositeCover_of_unique (fun {i j x y} => @unique i j x y)) covers chargeBudget

/-- The combined consecutive cover gives a distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_contiguous_corner_cover_and_opposites
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (rowFit : occupiedContiguousPieceCount rows L ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (oppositeCover : ContiguousOppositeCover rows L original)
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf x / L ≠ (rows i).idxOf y / L →
      (i,x) ∈ original ∨ (i,y) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedContiguousPieceCount rows L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_contiguous_corner_cover_and_opposites
        rows simple half positive rowFit vertices support degree original oppositeCover covers chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

/-- The consecutive corner cover gives a distinct nonempty witness. -/
theorem regularization_literal_output_average_half_six_of_contiguous_corner_cover
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (rowFit : occupiedContiguousPieceCount rows L ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (original : Finset (Fin r × Fin n))
    (covers : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf x / L ≠ (rows i).idxOf y / L →
      (i,x) ∈ original ∨ (i,y) ∈ original)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*original.card + 16*(D*vertices.card + L*occupiedContiguousPieceCount rows L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_literal_output_average_half_six_of_contiguous_corner_cover_and_opposites rows simple half hn hp positive rowFit vertexMass dense pCap
    vertices support degree original
    (contiguousOppositeCover_of_unique (fun {i j x y} => @unique i j x y)) covers chargeBudget

/-- Mark the last positions before each occupied successor block,
using a separate band width for each source row. -/
noncomputable def rowCornerBoundaryBands {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ)
    (span : Fin r → ℕ) : Finset (Fin r × Fin n) :=
  (pieceIncidences rows univ).filter fun cell =>
    L-span cell.1 ≤ (rows cell.1).idxOf cell.2 % L ∧
      L*((rows cell.1).idxOf cell.2 / L+1) < (rows cell.1).length

/-- Mark the last positions before each boundary that has an occupied
block on its right. The final block needs no mark. -/
noncomputable def cornerBoundaryBand {n r : ℕ} (rows : Fin r → List (Fin n)) (L span : ℕ) :
    Finset (Fin r × Fin n) :=
  rowCornerBoundaryBands rows L (fun _ => span)

private theorem next_block_boundary_le_rank {a b L : ℕ}
    (earlier : a < b) (crossing : a/L ≠ b/L) : L*(a/L+1) ≤ b := by
  have diff := (Nat.div_le_div_right earlier.le).lt_of_ne crossing
  exact (Nat.mul_le_mul_left L (Nat.succ_le_of_lt diff)).trans (Nat.mul_div_le b L)

private theorem mem_rowCornerBoundaryBands_of_crossing {n r L : ℕ} {rows : Fin r → List (Fin n)}
    {span : Fin r → ℕ} {i : Fin r} {x y : Fin n} (step : Before rows i x y)
    (crossing : (rows i).idxOf x/L ≠ (rows i).idxOf y/L)
    (width : L-span i ≤ (rows i).idxOf x % L) :
    (i,x) ∈ rowCornerBoundaryBands rows L span := by
  have border := next_block_boundary_le_rank step.2.2 crossing
  exact mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,step.1⟩,
    width,border.trans_lt (List.idxOf_lt_length_of_mem step.2.1)⟩

/-- The protected corner pairs are directed forward on their supporting row. -/
theorem ThreeBridgeCornerPairOn.before {n r : ℕ} {rows : Fin r → List (Fin n)}
    {i : Fin r} {x y : Fin n} (corner : ThreeBridgeCornerPairOn rows i x y) : Before rows i x y := by
  obtain ⟨b, ⟨r,x,y⟩ | ⟨a,x,y⟩ | ⟨a,_,x,y⟩⟩ := corner
  · exact r.symm ▸ x.symm ▸ y.symm ▸ b.riverStep
  · exact a.symm ▸ x.symm ▸ y.symm ▸ b.arcStep 0
  · exact a.symm ▸ x.symm ▸ y.symm ▸ b.arcStep 1

/-- A forward corner pair of bounded span can cross a boundary only
from the marked band immediately to its left. -/
theorem cornerBoundaryBand_covers_crossing {n r L span : ℕ} (rows : Fin r → List (Fin n))
    (near : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y ≤ (rows i).idxOf x+span)
    {i : Fin r} {x y : Fin n} (corner : ThreeBridgeCornerPairOn rows i x y)
    (crossing : (rows i).idxOf x/L ≠ (rows i).idxOf y/L) :
    (i,x) ∈ cornerBoundaryBand rows L span := by
  have step := corner.before
  let a := (rows i).idxOf x
  let b := (rows i).idxOf y
  have border : L*(a/L+1) ≤ b := next_block_boundary_le_rank step.2.2 crossing
  have data := Nat.mod_add_div a L
  have bound := near i x y corner
  change b ≤ a+span at bound
  have width : L-span ≤ a % L := by
    rw [Nat.mul_add, Nat.mul_one] at border
    omega
  exact mem_rowCornerBoundaryBands_of_crossing step crossing width

/-- Every marked incidence is charged to a boundary with an occupied
successor block and an offset within the band. -/
theorem rowCornerBoundaryBands_card_le {n r L : ℕ} (rows : Fin r → List (Fin n))
    (span : Fin r → ℕ) (positive : 0 < L) (spanFit : ∀ i, span i ≤ L) :
    (rowCornerBoundaryBands rows L span).card ≤ ∑ i, span i*(((rows i).length-1)/L) := by
  classical
  let mask := rowCornerBoundaryBands rows L span
  let Charges := Σ i : Fin r, Fin (((rows i).length-1)/L) × Fin (span i)
  let charge (cell : mask) : Charges := by
    let i := cell.val.1
    let rank := (rows i).idxOf cell.val.2
    have marked := (mem_filter.mp cell.property).2
    have follows : L*(rank/L+1) < (rows i).length := marked.2
    have bound : rank/L < ((rows i).length-1)/L := by
      apply Nat.lt_of_succ_le
      apply (Nat.le_div_iff_mul_le positive).2
      change (rank/L+1)*L ≤ (rows i).length-1
      rw [Nat.mul_comm]
      omega
    have lo : L-span i ≤ rank % L := marked.1
    have hi : rank % L < L := Nat.mod_lt _ positive
    have fit := spanFit i
    exact ⟨i,⟨⟨rank/L,bound⟩,⟨rank%L-(L-span i),by omega⟩⟩⟩
  have inj : Function.Injective charge := by
    rintro ⟨⟨i,x⟩,markedX⟩ ⟨⟨j,y⟩,markedY⟩ equal
    have sameRow := congrArg (fun k : Charges => k.fst) equal
    change i = j at sameRow
    subst j
    have sameBlock := congrArg (fun k : Charges => k.snd.1.val) equal
    have sameOffset := congrArg (fun k : Charges => k.snd.2.val) equal
    change (rows i).idxOf x/L = (rows i).idxOf y/L at sameBlock
    change (rows i).idxOf x%L-(L-span i) = (rows i).idxOf y%L-(L-span i) at sameOffset
    have loX : L-span i ≤ (rows i).idxOf x%L := (mem_filter.mp markedX).2.1
    have loY : L-span i ≤ (rows i).idxOf y%L := (mem_filter.mp markedY).2.1
    have onX : x ∈ rows i := (mem_pieceIncidences.mp (mem_filter.mp markedX).1).2
    have dx := Nat.mod_add_div ((rows i).idxOf x) L
    have dy := Nat.mod_add_div ((rows i).idxOf y) L
    have xy := (List.idxOf_inj onX).mp (show (rows i).idxOf x = (rows i).idxOf y by
      rw [sameBlock] at dx
      omega)
    exact Subtype.ext (Prod.ext rfl xy)
  have bound := Fintype.card_le_of_injective charge inj
  simpa only [mask,Charges,Fintype.card_coe,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,
    Nat.mul_comm] using bound

/-- Every marked incidence is charged to a boundary with an occupied
successor block and an offset within the band. -/
theorem cornerBoundaryBand_card_le {n r L span : ℕ} (rows : Fin r → List (Fin n))
    (positive : 0 < L) (spanFit : span ≤ L) :
    (cornerBoundaryBand rows L span).card ≤ span*(∑ i, ((rows i).length-1)/L) := by
  simpa only [cornerBoundaryBand, Finset.mul_sum] using
    rowCornerBoundaryBands_card_le rows (fun _ => span) positive (fun _ => spanFit)

/-- The boundary band supplies a deterministic incidence charge for the
indexed half-six output. -/
theorem regularization_list_output_average_half_six_of_corner_boundary_band
    {n p r D L span : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (positive : 0 < L) (rowFit : occupiedContiguousPieceCount rows L ≤ p)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (spanFit : span ≤ L)
    (near : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y ≤ (rows i).idxOf x+span)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*(span*(∑ i, ((rows i).length-1)/L)) + 16*(D*vertices.card + L*occupiedContiguousPieceCount rows L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_contiguous_corner_cover
    rows simple half (fun {i j x y} => @unique i j x y) positive rowFit
    vertices support degree (cornerBoundaryBand rows L span)
  · intro i x y corner crossing
    exact Or.inl (cornerBoundaryBand_covers_crossing rows near corner crossing)
  · exact (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (cornerBoundaryBand_card_le rows positive spanFit)) _).trans chargeBudget

/-- The boundary band supplies a deterministic incidence charge for the
distinct nonempty half-six output. -/
theorem regularization_literal_output_average_half_six_of_corner_boundary_band
    {n p r D L span : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (rowFit : occupiedContiguousPieceCount rows L ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (spanFit : span ≤ L)
    (near : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y ≤ (rows i).idxOf x+span)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*(span*(∑ i, ((rows i).length-1)/L)) + 16*(D*vertices.card + L*occupiedContiguousPieceCount rows L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_literal_output_average_half_six_of_contiguous_corner_cover
    rows simple half (fun {i j x y} => @unique i j x y) hn hp positive rowFit vertexMass dense pCap
    vertices support degree (cornerBoundaryBand rows L span)
  · intro i x y corner crossing
    exact Or.inl (cornerBoundaryBand_covers_crossing rows near corner crossing)
  · exact (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (cornerBoundaryBand_card_le rows positive spanFit)) _).trans chargeBudget
/-- A separate boundary width for each row charges crossing corners and
opposite comparisons for the indexed half-six output. -/
theorem regularization_list_output_average_half_six_of_row_corner_boundary_bands
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (rowFit : occupiedContiguousPieceCount rows L ≤ p)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (span : Fin r → ℕ) (spanFit : ∀ i, span i ≤ L)
    (oppositeBand : ∀ i q x y, i ≠ q → Before rows i x y → Before rows q y x →
      (rows i).idxOf x/L ≠ (rows i).idxOf y/L →
      (rows q).idxOf y/L = (rows q).idxOf x/L →
      L-span i ≤ (rows i).idxOf x % L)
    (cornerBand : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf x/L ≠ (rows i).idxOf y/L →
      L-span i ≤ (rows i).idxOf x % L)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*(∑ i, span i*(((rows i).length-1)/L)) + 16*(D*vertices.card + L*occupiedContiguousPieceCount rows L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_contiguous_corner_cover_and_opposites
    rows simple half positive rowFit
    vertices support degree (rowCornerBoundaryBands rows L span)
  · intro i q x y different forward reverse crossing together
    exact Or.inl (mem_rowCornerBoundaryBands_of_crossing forward crossing
      (oppositeBand i q x y different forward reverse crossing together))
  · intro i x y corner crossing
    exact Or.inl (mem_rowCornerBoundaryBands_of_crossing corner.before crossing
      (cornerBand i x y corner crossing))
  · exact (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (rowCornerBoundaryBands_card_le rows span positive spanFit)) _).trans chargeBudget

/-- A separate boundary width for each row charges crossing corners and
opposite comparisons for the distinct nonempty half-six output. -/
theorem regularization_literal_output_average_half_six_of_row_corner_boundary_bands
    {n p r D L : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (rowFit : occupiedContiguousPieceCount rows L ≤ p)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (span : Fin r → ℕ) (spanFit : ∀ i, span i ≤ L)
    (oppositeBand : ∀ i q x y, i ≠ q → Before rows i x y → Before rows q y x →
      (rows i).idxOf x/L ≠ (rows i).idxOf y/L →
      (rows q).idxOf y/L = (rows q).idxOf x/L →
      L-span i ≤ (rows i).idxOf x % L)
    (cornerBand : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf x/L ≠ (rows i).idxOf y/L →
      L-span i ≤ (rows i).idxOf x % L)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*(∑ i, span i*(((rows i).length-1)/L)) + 16*(D*vertices.card + L*occupiedContiguousPieceCount rows L) ≤ 63*M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_literal_output_average_half_six_of_contiguous_corner_cover_and_opposites
    rows simple half hn hp positive rowFit vertexMass dense pCap
    vertices support degree (rowCornerBoundaryBands rows L span)
  · intro i q x y different forward reverse crossing together
    exact Or.inl (mem_rowCornerBoundaryBands_of_crossing forward crossing
      (oppositeBand i q x y different forward reverse crossing together))
  · intro i x y corner crossing
    exact Or.inl (mem_rowCornerBoundaryBands_of_crossing corner.before crossing
      (cornerBand i x y corner crossing))
  · exact (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (rowCornerBoundaryBands_card_le rows span positive spanFit)) _).trans chargeBudget

end OnlineReachabilityPreservers
