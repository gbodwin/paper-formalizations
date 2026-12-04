import OnlineReachabilityPreservers.HalfFiveLocalOppositeCliqueAudit
import OnlineReachabilityPreservers.HalfFiveHybridOppositeCleaning
import OnlineReachabilityPreservers.HalfFiveMixedResidualSelection

/-! A three-row half-bridge-free tile with an unavoidable four-clique
in its unmarked incidence graph. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset SimpleGraph

/-- The middle row shares one opposite comparison with the first row
and a reverse four-vertex support with the last row. -/
def omittedTileRows : Fin 3 → List (Fin 5) :=
  ![[4, 0], [0, 4, 1, 2, 3], [3, 2, 1, 0]]

local instance omittedTileBeforeDecidable {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

private theorem omittedTileHalfSearch :
    ∀ (fuel river last : Fin 3) (x z y : Fin 5), last < river →
      BeforeIn omittedTileRows river x y → BeforeIn omittedTileRows last z y →
      rainbowSearch omittedTileRows fuel.val
        ((List.finRange 3).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

theorem omittedTileRows_halfFree (cutoff : ℕ) : HalfBridgeFree (BeforeIn omittedTileRows) cutoff :=
  halfFree_of_no_earlier_last_rainbow_prefix omittedTileRows omittedTileHalfSearch cutoff

/-- The rows have a full three-bridge with the first row as river. -/
theorem omittedTileRows_full_three : Nonempty (Bridge (BeforeIn omittedTileRows) 1) := by
  let vertices : Fin 3 → Fin 5 := ![4, 1, 0]
  let arcs : Fin 2 → Fin 3 := ![1, 2]
  have verticesDistinct : Function.Injective vertices := by
    unfold Function.Injective
    decide +kernel
  have arcsDistinct : Function.Injective arcs := by
    unfold Function.Injective
    decide +kernel
  have apart : ∀ i, (0 : Fin 3) ≠ arcs i := by decide +kernel
  have river : BeforeIn omittedTileRows 0 (vertices 0) (vertices (Fin.last 2)) := by decide +kernel
  have steps : ∀ i, BeforeIn omittedTileRows (arcs i) (vertices i.castSucc) (vertices i.succ) := by
    decide +kernel
  exact ⟨⟨vertices, arcs, 0, verticesDistinct, arcsDistinct, apart, river, steps⟩⟩

/-- The opposite comparison at a branching incidence cannot specify
two different partners. -/
private theorem compatible_branching_unmarked {I V : Type*} [DecidableEq V]
    {rows : I → List V} {marked : I → V → Option I}
    (compatible : MarkedOppositeCohorts rows marked)
    {x : V} {i j k : I} (apart : j ≠ k)
    (first : OppositeAtVertex rows x i j) (second : OppositeAtVertex rows x i k) :
    marked i x = none := by
  have options {q : I} (partner : OppositeAtVertex rows x i q) :
      marked i x = none ∨ marked i x = some q := by
    obtain ⟨y, forwards | backwards⟩ := partner
    · rcases compatible forwards.1 forwards.2 with none | some
      · exact Or.inl none.1
      · exact Or.inr some.1
    · rcases compatible backwards.2 backwards.1 with none | some
      · exact Or.inl none.2.1
      · exact Or.inr some.2.1
  rcases options first with no | yes
  · exact no
  · rcases options second with no | another
    · exact no
    · exact (apart (Option.some.inj (yes.symm.trans another))).elim

local instance omittedTileOppositeDecidable (x : Fin 5) (i j : Fin 3) :
    Decidable (OppositeAtVertex omittedTileRows x i j) := by
  unfold OppositeAtVertex
  infer_instance

/-- Every compatible marking leaves the entire tile unmarked. -/
theorem omittedTileRows_forced_unmarked {marked : Fin 3 → Fin 5 → Option (Fin 3)}
    (compatible : MarkedOppositeCohorts omittedTileRows marked) :
    ∀ i x, x ∈ omittedTileRows i → marked i x = none := by
  have first : OppositeAtVertex omittedTileRows 0 1 0 := by decide +kernel
  have second : OppositeAtVertex omittedTileRows 0 1 2 := by decide +kernel
  have center := compatible_branching_unmarked compatible (by decide : (0 : Fin 3) ≠ 2) first second
  have firstPair : marked 1 4 = none ∧ marked 0 0 = none ∧ marked 0 4 = none := by
    rcases compatible (show BeforeIn omittedTileRows 1 0 4 by decide)
        (show BeforeIn omittedTileRows 0 4 0 by decide) with no | yes
    · exact ⟨no.2.1, no.2.2.1, no.2.2.2⟩
    · simp [center] at yes
  have support : ∀ x : Fin 5, x = 1 ∨ x = 2 ∨ x = 3 →
      marked 1 x = none ∧ marked 2 x = none ∧ marked 2 0 = none := by
    intro x on
    have a : BeforeIn omittedTileRows 1 0 x := by
      rcases on with rfl | rfl | rfl <;> decide
    have b : BeforeIn omittedTileRows 2 x 0 := by
      rcases on with rfl | rfl | rfl <;> decide
    rcases compatible a b with no | yes
    · exact ⟨no.2.1, no.2.2.2, no.2.2.1⟩
    · simp [center] at yes
  intro i x member
  fin_cases i <;> fin_cases x
  all_goals first
    | exact firstPair.1
    | exact firstPair.2.1
    | exact firstPair.2.2
    | exact center
    | exact (support _ (by decide)).1
    | exact (support _ (by decide)).2.1
    | exact (support 1 (by decide)).2.2
    | exact ((show ¬ _ by decide) member).elim

local instance omittedTileRawDecidable (i : Fin 3) (x y : Fin 5) :
    Decidable ((rowOppositeGraph omittedTileRows i).Adj x y) := by
  change Decidable (∃ j : Fin 3, _)
  infer_instance

theorem omittedTile_last_graph (x y : Fin 5) :
    (rowOppositeGraph omittedTileRows 2).Adj x y ↔ x.val < 4 ∧ y.val < 4 ∧ x ≠ y := by
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem omittedTile_first_degree :
    ∀ x : Fin 5, (rowOppositeGraph omittedTileRows 0).degree x ≤ 1 := by
  decide +kernel

theorem omittedTile_valid :
    Function.Injective omittedTileRows ∧ (∀ i, omittedTileRows i ≠ [] ∧ (omittedTileRows i).Nodup) := by
  unfold Function.Injective
  decide +kernel

theorem omittedTile_mass : ∑ i, (omittedTileRows i).length = 11 := by
  decide +kernel

/-- Three masks on the five labels of the middle row. -/
def omittedTileMiddleMask : Fin 3 → Finset (Fin 5) :=
  ![{4, 1, 2}, {4, 1, 3}, {4, 2, 3}]

theorem omittedTile_middle_masks :
    (∀ a, (omittedTileMiddleMask a).card = 3 ∧
      HasAtMostOneNeighbor (rowOppositeGraph omittedTileRows 1).Adj (omittedTileMiddleMask a)) ∧
    ∀ x y, (rowOppositeGraph omittedTileRows 1).Adj x y →
      7 * ((univ : Finset (Fin 3)).filter
        fun a => x ∈ omittedTileMiddleMask a ∧ y ∈ omittedTileMiddleMask a).card ≤ 9 := by
  unfold HasAtMostOneNeighbor
  decide +kernel

open scoped Classical in
private theorem omittedTile_clique_vertices {marked : Fin 3 → Fin 5 → Option (Fin 3)}
    (compatible : MarkedOppositeCohorts omittedTileRows marked) :
    ∃ c : (residualIncidenceGraph omittedTileRows marked).ConnectedComponent,
      ∃ coordinate : Fin 4 ≃ ↥c.supp,
        ∀ x y, (residualIncidenceGraph omittedTileRows marked).Adj
          (coordinate x).val (coordinate y).val ↔ x ≠ y := by
  let I := ResidualRowIncidence omittedTileRows marked
  let G := residualIncidenceGraph omittedTileRows marked
  have present (x : Fin 4) : x.castSucc ∈ omittedTileRows (2 : Fin 3) := by
    fin_cases x <;> decide
  let cell (x : Fin 4) : I :=
    ⟨(2, x.castSucc), present x, omittedTileRows_forced_unmarked compatible 2 x.castSucc (present x)⟩
  let c := G.connectedComponentMk (cell 0)
  have adjacency (x y : Fin 4) : G.Adj (cell x) (cell y) ↔ x ≠ y := by
    change ((2 : Fin 3) = 2 ∧ (rowOppositeGraph omittedTileRows 2).Adj x.castSucc y.castSucc ∧
      marked 2 x.castSucc = none ∧ marked 2 y.castSucc = none) ↔ _
    rw [omittedTile_last_graph]
    simp only [omittedTileRows_forced_unmarked compatible 2 _ (present _), eq_self, and_true, true_and,
      Fin.val_castSucc, x.isLt, y.isLt]
    constructor
    · intro h eq
      exact h (congrArg Fin.castSucc eq)
    · intro h eq
      exact h (Fin.ext (congrArg (fun z : Fin 5 => z.val) eq))
  have inside (x : Fin 4) : cell x ∈ c.supp := by
    by_cases root : x = 0
    · exact root ▸ ConnectedComponent.sound (.refl (cell 0))
    · exact ConnectedComponent.sound ((adjacency x 0).mpr root).reachable
  let coordinate : Fin 4 ≃ ↥c.supp :=
    Equiv.ofBijective (fun x => ⟨cell x, inside x⟩) (by
      constructor
      · intro x y eq
        apply Fin.castSucc_injective
        exact congrArg (fun a : ↥c.supp => a.val.val.2) eq
      · intro a
        obtain ⟨walk⟩ : G.Reachable a.val (cell 0) := ConnectedComponent.exact a.property
        have sameRow {u v : I} (w : G.Walk u v) : u.val.1 = v.val.1 := by
          induction w with
          | nil => rfl
          | cons edge _ ih => exact edge.1.trans ih
        have row := sameRow walk
        change a.val.val.1 = 2 at row
        have occurs : a.val.val.2 ∈ omittedTileRows (2 : Fin 3) := row ▸ a.val.property.1
        have h (x : Fin 5) : x ∈ omittedTileRows (2 : Fin 3) → x.val < 4 := by
          fin_cases x <;> decide
        let x : Fin 4 := ⟨a.val.val.2.val, h _ occurs⟩
        exact ⟨x, Subtype.ext (Subtype.ext (Prod.ext row.symm (Fin.ext rfl)))⟩)
  exact ⟨c, coordinate, adjacency⟩

open scoped Classical in
/-- The last row has a four-clique component with no local certificate,
for every compatible marking of this original tile. -/
theorem omittedTileRows_not_local_shape {marked : Fin 3 → Fin 5 → Option (Fin 3)}
    (compatible : MarkedOppositeCohorts omittedTileRows marked) :
    ¬ ResidualIncidenceComponentsLocalMasksOrDegreeTwo omittedTileRows marked := by
  obtain ⟨c, coordinate, adjacency⟩ := omittedTile_clique_vertices compatible
  let H := residualIncidenceGraph omittedTileRows marked
  have size : phaseComponentSize c = 4 := by
    calc
      _ = Fintype.card (Fin 4) := by
        rw [Fintype.card_congr coordinate, phaseComponentSize, Fintype.card_of_subtype]
        intro a
        simp
      _ = _ := Fintype.card_fin 4
  have complete {x y : ResidualRowIncidence omittedTileRows marked}
      (hx : x ∈ c.supp) (hy : y ∈ c.supp) (apart : x ≠ y) : H.Adj x y := by
    obtain ⟨a, ea⟩ := coordinate.surjective ⟨x, hx⟩
    obtain ⟨b, eb⟩ := coordinate.surjective ⟨y, hy⟩
    have diff : a ≠ b := fun eq => apart (congrArg Subtype.val (ea.symm.trans (eq ▸ eb)))
    have edge : H.Adj (coordinate a).val (coordinate b).val := (adjacency a b).mpr diff
    rw [ea, eb] at edge
    exact edge
  have safeCard (kept : Finset (ResidualRowIncidence omittedTileRows marked))
      (inside : ∀ x ∈ kept, x ∈ c.supp) (safe : HasAtMostOneNeighbor H.Adj kept) :
      kept.card ≤ 2 := by
    by_contra! bigger
    obtain ⟨a, b, d, onA, onB, onD, ab, ad, bd⟩ := Finset.two_lt_card_iff.mp bigger
    exact bd (safe onA onB onD (Or.inl (complete (inside a onA) (inside b onB) ab))
      (Or.inl (complete (inside a onA) (inside d onD) ad)))
  intro shape
  rcases shape c with fixed | phases | degreeTwo
  · obtain ⟨fixed⟩ := fixed
    have upper := safeCard fixed.kept fixed.inside fixed.safe
    have enough := fixed.balance
    rw [size] at enough
    omega
  · obtain ⟨phases⟩ := phases
    have individual (a : Fin phases.count) : (phases.mask a).card ≤ 2 :=
      safeCard (phases.mask a) (phases.inside a) (phases.safe a)
    have total : (∑ a, (phases.mask a).card) ≤ 2 * phases.count := by
      calc
        _ ≤ ∑ _ : Fin phases.count, 2 := sum_le_sum fun a _ => individual a
        _ = _ := by simp [mul_comm]
    have enough := phases.mass
    rw [size] at enough
    have positive := phases.positive
    omega
  · let center := (coordinate 0).val
    let neighbor (i : Fin 3) : H.neighborSet center :=
      ⟨(coordinate i.succ).val, (adjacency 0 i.succ).mpr (Fin.succ_ne_zero i).symm⟩
    have injective : Function.Injective neighbor := by
      intro x y eq
      apply Fin.succ_injective
      apply coordinate.injective
      apply Subtype.ext
      exact congrArg (fun x : H.neighborSet center => x.val) eq
    have many : 3 ≤ H.degree center := by
      simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using
        Fintype.card_le_of_injective neighbor injective
    have few := degreeTwo center (coordinate 0).property
    exact (by omega : ¬ H.degree center ≤ 2) few

end OnlineReachabilityPreservers.SourceAudit
