import OnlineReachabilityPreservers.SevenCycleThreePathPhases
import OnlineReachabilityPreservers.HalfFiveSevenCycleRowAudit
import OnlineReachabilityPreservers.HalfFiveMixedResidualSelection

/-! A half-five-free row system with a seven-cycle and a three-vertex tail. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset SimpleGraph

def sevenCycleThreePathRows : Fin 11 → List (Fin 10) :=
  ![[1, 0], [2, 1], [3, 2], [4, 3], [5, 4], [6, 5], [7, 6], [8, 7], [9, 8],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 0]]

private abbrev centralRow : Fin 11 := 9

local instance decidableSevenCycleThreePathBeforeIn {V I : Type*} [DecidableEq V] (paths : I → List V)
    (i : I) (x y : V) : Decidable (BeforeIn paths i x y) := by
  unfold BeforeIn
  infer_instance

local instance decidableSevenCycleThreePathAdj (i : Fin 11) (x y : Fin 10) :
    Decidable ((rowOppositeGraph sevenCycleThreePathRows i).Adj x y) := by
  change Decidable (∃ j : Fin 11, _)
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 42000000 in
private theorem sevenCycleThreePathRows_prefix_checked :
    ∀ (fuel : Fin 4) (river last : Fin 11) (x z y : Fin 10), last < river →
      BeforeIn sevenCycleThreePathRows river x y → BeforeIn sevenCycleThreePathRows last z y →
      rainbowSearch sevenCycleThreePathRows fuel.val
        ((List.finRange 11).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

theorem sevenCycleThreePathRows_halfFree : HalfBridgeFree (BeforeIn sevenCycleThreePathRows) 5 :=
  halfFree_of_no_earlier_last_rainbow_prefix_through sevenCycleThreePathRows 5 sevenCycleThreePathRows_prefix_checked

private theorem sevenCycleThreePathRows_model :
    ∀ x y : Fin 10, (rowOppositeGraph sevenCycleThreePathRows centralRow).Adj x y ↔
      sevenCycleThreePath.Adj x y := by decide +kernel

private theorem sevenCycleThreePathRows_center_degree :
    (rowOppositeGraph sevenCycleThreePathRows centralRow).degree 6 = 3 := by
  decide +kernel

private theorem sevenCycleThreePathRows_other_degree :
    ∀ (i : Fin 11) (x : Fin 10), i ≠ centralRow → (rowOppositeGraph sevenCycleThreePathRows i).degree x ≤ 2 := by
  decide +kernel

theorem sevenCycleThreePathRows_center_preconnected :
    (rowOppositeGraph sevenCycleThreePathRows centralRow).Preconnected := by
  let G := rowOppositeGraph sevenCycleThreePathRows centralRow
  have increments : ∀ i : Fin 9, G.Adj i.castSucc i.succ := by decide +kernel
  have reaches : ∀ u : Fin 10, G.Reachable 0 u :=
    Fin.induction (.refl 0) (fun i previous => previous.trans (increments i).reachable)
  intro u v
  exact (reaches u).symm.trans (reaches v)

open scoped Classical in
private noncomputable abbrev rowGraph :=
  residualIncidenceGraph sevenCycleThreePathRows (fun _ _ => none)

private abbrev Incidence := ResidualRowIncidence sevenCycleThreePathRows (fun _ _ => none)

private def centerIncidence (x : Fin 10) : Incidence :=
  ⟨(centralRow,x),by fin_cases x <;> decide,rfl⟩

open scoped Classical in
private noncomputable def centerHom : rowOppositeGraph sevenCycleThreePathRows centralRow →g rowGraph :=
  ⟨centerIncidence,fun {_ _} edge => ⟨rfl,edge,rfl,rfl⟩⟩

open scoped Classical in
private noncomputable abbrev centerComponent := rowGraph.connectedComponentMk (centerIncidence 0)

open scoped Classical in
private theorem centerSupport (a : Incidence) : a ∈ centerComponent.supp ↔ a.val.1 = centralRow := by
  constructor
  · intro on
    have reaches : rowGraph.Reachable a (centerIncidence 0) := ConnectedComponent.exact on
    obtain ⟨walk⟩ := reaches
    have sameRow {u v : Incidence} (w : rowGraph.Walk u v) : u.val.1 = v.val.1 := by
      induction w with
      | nil => rfl
      | cons edge _ ih => exact edge.1.trans ih
    exact sameRow walk
  · intro inRow
    have eq : a = centerIncidence a.val.2 := Subtype.ext (Prod.ext inRow rfl)
    rw [eq]
    exact ConnectedComponent.sound
      ((sevenCycleThreePathRows_center_preconnected a.val.2 0).map centerHom)

open scoped Classical in
private noncomputable def centerCoord : Fin 10 ≃ ↥centerComponent.supp :=
  Equiv.ofBijective (fun x => ⟨centerIncidence x,(centerSupport _).mpr rfl⟩) (by
    constructor
    · intro a b eq
      exact congrArg (fun x : ↥centerComponent.supp => x.val.val.2) eq
    · intro x
      exact ⟨x.val.val.2,Subtype.ext (Subtype.ext (Prod.ext ((centerSupport _).mp x.property).symm rfl))⟩)

open scoped Classical in
private theorem centerCoord_adj (x y : Fin 10) :
    rowGraph.Adj (centerCoord x).val (centerCoord y).val ↔ sevenCycleThreePath.Adj x y := by
  change (centralRow = centralRow ∧ (rowOppositeGraph sevenCycleThreePathRows centralRow).Adj x y ∧
    (none : Option (Fin 11)) = none ∧ (none : Option (Fin 11)) = none) ↔ _
  simpa only [true_and, and_true, eq_self] using sevenCycleThreePathRows_model x y

open scoped Classical in
/-- The central component carries the certified sparse phases. -/
theorem sevenCycleThreePathRows_passive_center : Nonempty (PassiveComponentMasks centerComponent) := by
  exact passiveMask_of_sevenCycleThreePath centerCoord centerCoord_adj

open scoped Classical in
/-- The local mask criterion applies to the complete unmarked row system. -/
theorem sevenCycleThreePathRows_local_shape :
    ResidualIncidenceComponentsLocalMasksOrDegreeTwo sevenCycleThreePathRows (fun _ _ => none) := by
  intro c
  by_cases same : c = centerComponent
  · exact Or.inr (Or.inl (same.symm ▸ sevenCycleThreePathRows_passive_center))
  · right
    right
    intro a on
    have different : a.val.1 ≠ centralRow := fun eq =>
      same ((ConnectedComponent.mem_supp_iff c a).mp on |>.symm.trans ((centerSupport a).mpr eq))
    have definitions : unmarkedRowOppositeGraph sevenCycleThreePathRows (fun _ _ => none) a.val.1 =
        rowOppositeGraph sevenCycleThreePathRows a.val.1 := by
      ext x y
      simp [unmarkedRowOppositeGraph]
    rw [residualIncidenceGraph_degree_eq,definitions]
    simpa only [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] using
      sevenCycleThreePathRows_other_degree a.val.1 a.val.2 different

private def occupiedLabels (chosen : Finset (Fin 10)) : Finset (Fin 10) :=
  chosen.filter fun x => ∃ y ∈ chosen, sevenCycleThreePath.Adj x y

set_option maxRecDepth 20000 in
set_option maxHeartbeats 42000000 in
private theorem strictBudget (chosen : Finset (Fin 10))
    (safe : ∀ x ∈ chosen, (chosen.filter fun y => sevenCycleThreePath.Adj x y).card ≤ 1) :
    10 * chosen.card < 60 + (occupiedLabels chosen).card := by
  have finite : ∀ chosen : Finset (Fin 10),
      (∀ x ∈ chosen, (chosen.filter fun y => sevenCycleThreePath.Adj x y).card ≤ 1) →
      10 * chosen.card < 60 + (occupiedLabels chosen).card := by decide +kernel
  exact finite chosen safe

open scoped Classical in
private theorem centerCoord_card : phaseComponentSize centerComponent = 10 := by
  calc
    _ = Fintype.card (Fin 10) := by
      rw [Fintype.card_congr centerCoord, phaseComponentSize, Fintype.card_of_subtype]
      intro a
      simp
    _ = _ := Fintype.card_fin 10

open scoped Classical in
/-- No safe fixed mask on the central component has the required endpoint budget. -/
theorem sevenCycleThreePathRows_no_budgeted_center :
    ¬ Nonempty (BudgetedFixedComponentMask centerComponent) := by
  rintro ⟨mask⟩
  let emb : Fin 10 ↪ Incidence := centerCoord.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let chosen := (univ : Finset (Fin 10)).filter fun x => emb x ∈ mask.kept
  have view (x : Fin 10) : x ∈ chosen ↔ emb x ∈ mask.kept := by simp [chosen]
  have kept : chosen.map emb = mask.kept := by
    ext a
    constructor
    · intro on
      obtain ⟨x, hx, rfl⟩ := mem_map.mp on
      exact (view x).mp hx
    · intro on
      obtain ⟨x, eq⟩ := centerCoord.surjective ⟨a, mask.inside a on⟩
      have lift : emb x = a := congrArg Subtype.val eq
      exact mem_map.mpr ⟨x, (view x).mpr (lift ▸ on), lift⟩
  have safe : ∀ x ∈ chosen, (chosen.filter fun y => sevenCycleThreePath.Adj x y).card ≤ 1 := by
    intro x hx
    rw [card_le_one]
    intro y hy z hz
    obtain ⟨onY, xy⟩ := mem_filter.mp hy
    obtain ⟨onZ, xz⟩ := mem_filter.mp hz
    exact emb.injective (mask.safe ((view x).mp hx) ((view y).mp onY) ((view z).mp onZ)
      (Or.inl ((centerCoord_adj x y).mpr xy)) (Or.inl ((centerCoord_adj x z).mpr xz)))
  have occupied :
      (occupiedLabels chosen).map emb = occupiedMaskEndpoints rowGraph mask.kept := by
    rw [← kept]
    ext a
    constructor
    · intro on
      obtain ⟨x, seen, rfl⟩ := mem_map.mp on
      obtain ⟨hx, y, hy, xy⟩ := mem_filter.mp seen
      exact mem_filter.mpr
        ⟨mem_map.mpr ⟨x, hx, rfl⟩, emb y, mem_map.mpr ⟨y, hy, rfl⟩, (centerCoord_adj x y).mpr xy⟩
    · intro on
      obtain ⟨ax, b, byes, ab⟩ := mem_filter.mp on
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ax
      obtain ⟨y, hy, rfl⟩ := mem_map.mp byes
      exact mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, y, hy, (centerCoord_adj x y).mp ab⟩, rfl⟩
  have budget := mask.balance
  rw [centerCoord_card, ← occupied, card_map, ← kept, card_map] at budget
  exact (not_le_of_gt (strictBudget chosen safe)) budget

open scoped Classical in
/-- The occupied-endpoint mask criterion fails on this half-five-free system. -/
theorem sevenCycleThreePathRows_not_budgeted_shape :
    ¬ ResidualIncidenceComponentsBudgetedMasksOrDegreeTwo sevenCycleThreePathRows (fun _ _ => none) := by
  intro coverage
  rcases coverage centerComponent with fixed | degree
  · exact sevenCycleThreePathRows_no_budgeted_center fixed
  · have upper := degree (centerIncidence 6) ((centerSupport _).mpr rfl)
    rw [residualIncidenceGraph_degree_eq] at upper
    change (unmarkedRowOppositeGraph sevenCycleThreePathRows (fun _ _ => none) centralRow).degree 6 ≤ 2 at upper
    have eq : unmarkedRowOppositeGraph sevenCycleThreePathRows (fun _ _ => none) centralRow =
        rowOppositeGraph sevenCycleThreePathRows centralRow := by
      ext x y
      simp [unmarkedRowOppositeGraph]
    rw [eq] at upper
    have lower := sevenCycleThreePathRows_center_degree
    have : (rowOppositeGraph sevenCycleThreePathRows centralRow).degree 6 ≤ 2 := by
      simpa only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using upper
    omega

/-- The literal local-phase criterion certifies all four original-average caps for these rows. -/
theorem sevenCycleThreePathRows_literal_regularization :
    ∃ v ≤ 10, ∃ q ≤ 11, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (BeforeIn clean) 5 ∧ 30 ≤ 250 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ 30 ∧ frozenListCaps 10 11 30 clean := by
  have valid : ∀ i, sevenCycleThreePathRows i ≠ [] ∧ (sevenCycleThreePathRows i).Nodup := by
    decide +kernel
  have distinct : Function.Injective sevenCycleThreePathRows := by
    unfold Function.Injective
    decide +kernel
  have mass : ∑ i, (sevenCycleThreePathRows i).length = 30 := by decide +kernel
  have dense : 10 ≤ ∑ i, (sevenCycleThreePathRows i).length := by rw [mass]; omega
  have matched : MarkedOppositeCohorts sevenCycleThreePathRows (fun _ _ => none) := by
    intro i j x y forward backward
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  have repair := regularization_literal_frozen_half_five_of_local_residual_masks
    sevenCycleThreePathRows distinct valid sevenCycleThreePathRows_halfFree _ matched
    sevenCycleThreePathRows_local_shape (by decide) (by decide) dense
  simpa only [mass] using repair

end OnlineReachabilityPreservers.SourceAudit
