import OnlineReachabilityPreservers.CycleWithLeavesBudget
import OnlineReachabilityPreservers.HalfFiveSevenCycleRowAudit
import OnlineReachabilityPreservers.HalfFiveMixedResidualSelection

/-! A half-five-free cyclic component with branching and insufficient
induced degree-one retention for a fixed two-thirds mask. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset SimpleGraph

def sevenCycleLeafRows : Fin 9 → List (Fin 8) :=
  ![[1,0],[2,1],[3,2],[4,3],[5,4],[6,5],[0,1,2,3,4,5,6,7],[6,0],[7,6]]

private abbrev centralRow : Fin 9 := 6

local instance {V I : Type*} [DecidableEq V] (paths : I → List V)
    (i : I) (x y : V) : Decidable (BeforeIn paths i x y) := by
  unfold BeforeIn
  infer_instance

local instance (i : Fin 9) (x y : Fin 8) :
    Decidable ((rowOppositeGraph sevenCycleLeafRows i).Adj x y) := by
  change Decidable (∃ j : Fin 9, _)
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem sevenCycleLeafRows_prefix_checked :
    ∀ (fuel : Fin 4) (river last : Fin 9) (x z y : Fin 8), last < river →
      BeforeIn sevenCycleLeafRows river x y → BeforeIn sevenCycleLeafRows last z y →
      rainbowSearch sevenCycleLeafRows fuel.val
        ((List.finRange 9).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

theorem sevenCycleLeafRows_halfFree : HalfBridgeFree (BeforeIn sevenCycleLeafRows) 5 :=
  halfFree_of_no_earlier_last_rainbow_prefix_through sevenCycleLeafRows 5 sevenCycleLeafRows_prefix_checked

theorem sevenCycleLeafRows_center_degree_three :
    (rowOppositeGraph sevenCycleLeafRows centralRow).degree 6 = 3 := by decide +kernel

private theorem exactDissociationCard :
    ∀ chosen : Finset (Fin 8), HasAtMostOneNeighbor
      (rowOppositeGraph sevenCycleLeafRows centralRow).Adj chosen → chosen.card ≤ 5 := by
  unfold HasAtMostOneNeighbor
  decide +kernel

theorem sevenCycleLeafRows_center_dissociation_card (chosen : Finset (Fin 8))
    (degreeOne : HasAtMostOneNeighbor (rowOppositeGraph sevenCycleLeafRows centralRow).Adj chosen) :
    chosen.card ≤ 5 := exactDissociationCard chosen degreeOne

private theorem sevenCycleLeafRows_cycle_embeds :
    ∀ x y : Fin 7, (cycleGraph 7).Adj x y →
      (rowOppositeGraph sevenCycleLeafRows centralRow).Adj (Fin.castLE (by decide : 7 ≤ 8) x)
        (Fin.castLE (by decide : 7 ≤ 8) y) := by decide +kernel

private def sevenCycleLeafRows_cycleHom :
    cycleGraph 7 →g rowOppositeGraph sevenCycleLeafRows centralRow :=
  ⟨Fin.castLE (by decide), fun {_ _} edge => sevenCycleLeafRows_cycle_embeds _ _ edge⟩

theorem sevenCycleLeafRows_center_cycle :
    ∃ walk : (rowOppositeGraph sevenCycleLeafRows centralRow).Walk 0 0,
      walk.IsCycle ∧ walk.length = 7 := by
  let f := sevenCycleLeafRows_cycleHom
  have inj : Function.Injective f := fun _ _ eq => Fin.ext (congrArg (Fin.val (n := 8)) eq)
  let mapped := (cycleGraph.cycle 4).map f
  have length : mapped.length = 7 := (Walk.length_map f _).trans (by simp)
  exact ⟨mapped,cycleGraph.isCycle_cycle.map inj,length⟩

theorem sevenCycleLeafRows_center_preconnected :
    (rowOppositeGraph sevenCycleLeafRows centralRow).Preconnected := by
  let G := rowOppositeGraph sevenCycleLeafRows centralRow
  have reachesFromZero (x : Fin 8) : G.Reachable 0 x := by
    by_cases onCycle : x.val < 7
    · let y : Fin 7 := ⟨x.val,onCycle⟩
      exact (cycleGraph_preconnected 0 y).map sevenCycleLeafRows_cycleHom
    · have eq : x = 7 := Fin.ext (by have := x.isLt; omega)
      subst x
      have edge : G.Adj 6 7 := by decide +kernel
      exact ((cycleGraph_preconnected 0 (6 : Fin 7)).map sevenCycleLeafRows_cycleHom).trans edge.reachable
  intro a b
  exact (reachesFromZero a).symm.trans (reachesFromZero b)

private def leafModelIndex : Fin 1 ⊕ Fin 7 → Fin 8
  | .inl _ => 7
  | .inr x => Fin.castLE (by decide) x

private theorem leafModelIndex_bijective : Function.Bijective leafModelIndex := by
  constructor
  · intro a b eq
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
      | inr b =>
        have vals : 7 = b.val := congrArg (Fin.val (n := 8)) eq
        omega
    | inr a =>
      cases b with
      | inl b =>
        have vals : a.val = 7 := congrArg (Fin.val (n := 8)) eq
        omega
      | inr b => exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val (n := 8)) eq))
  · intro y
    by_cases atLeaf : y.val = 7
    · exact ⟨Sum.inl 0, Fin.ext atLeaf.symm⟩
    · exact ⟨Sum.inr ⟨y.val,by have := y.isLt; omega⟩,rfl⟩

local instance (x y : Fin 1 ⊕ Fin 7) : Decidable ((cycleWithLeaves 4 1).Adj x y) := by
  cases x <;> cases y
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (_ = _))
  · exact inferInstanceAs (Decidable (_ = _))
  · exact inferInstanceAs (Decidable ((cycleGraph 7).Adj _ _))

private theorem leafModelIndex_adj :
    ∀ x y, (rowOppositeGraph sevenCycleLeafRows centralRow).Adj (leafModelIndex x) (leafModelIndex y) ↔
      (cycleWithLeaves 4 1).Adj x y := by
  decide +kernel

private theorem sevenCycleLeafRows_other_degree :
    ∀ (i : Fin 9) (x : Fin 8), i ≠ centralRow → (rowOppositeGraph sevenCycleLeafRows i).degree x ≤ 2 := by
  decide +kernel

open scoped Classical in
private noncomputable abbrev rowGraph :=
  residualIncidenceGraph sevenCycleLeafRows (fun _ _ => none)

private abbrev Incidence := ResidualRowIncidence sevenCycleLeafRows (fun _ _ => none)

private def centerIncidence (x : Fin 8) : Incidence :=
  ⟨(centralRow,x),by fin_cases x <;> decide,rfl⟩

open scoped Classical in
private noncomputable def centerHom : rowOppositeGraph sevenCycleLeafRows centralRow →g rowGraph :=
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
      ((sevenCycleLeafRows_center_preconnected a.val.2 0).map centerHom)

open scoped Classical in
private noncomputable def centerCoord : Fin 8 ≃ ↥centerComponent.supp :=
  Equiv.ofBijective (fun x => ⟨centerIncidence x,(centerSupport _).mpr rfl⟩) (by
    constructor
    · intro a b eq
      exact congrArg (fun x : ↥centerComponent.supp => x.val.val.2) eq
    · intro x
      exact ⟨x.val.val.2,Subtype.ext (Subtype.ext (Prod.ext ((centerSupport _).mp x.property).symm rfl))⟩)

open scoped Classical in
/-- The branching cycle component qualifies under the occupied-endpoint budget. -/
theorem sevenCycleLeafRows_budgeted_center : Nonempty (BudgetedFixedComponentMask centerComponent) := by
  let model : Fin 1 ⊕ Fin 7 ≃ Fin 8 := Equiv.ofBijective leafModelIndex leafModelIndex_bijective
  let coordinate := model.trans centerCoord
  apply budgetedFixedMask_of_cycleWithLeaves 4 1 (by decide) coordinate
  intro a b
  change (centralRow=centralRow ∧
    (rowOppositeGraph sevenCycleLeafRows centralRow).Adj (leafModelIndex a) (leafModelIndex b)
      ∧ (none : Option (Fin 9)) = none ∧ (none : Option (Fin 9)) = none) ↔ _
  simp only [true_and,and_true,eq_self]
  exact leafModelIndex_adj a b

open scoped Classical in
/-- The earlier two-thirds condition fails on this actual component. -/
theorem sevenCycleLeafRows_no_twoThirds_center : ¬Nonempty (FixedComponentMask centerComponent) := by
  intro ⟨mask⟩
  let label (x : Incidence) := x.val.2
  let chosen := mask.kept.image label
  have row (a : Incidence) (on : a ∈ mask.kept) : a.val.1 = centralRow :=
    (centerSupport a).mp (mask.inside a on)
  have safe : HasAtMostOneNeighbor (rowOppositeGraph sevenCycleLeafRows centralRow).Adj chosen := by
    intro x y z onX onY onZ xy xz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp onX
    obtain ⟨b,hb,rfl⟩ := mem_image.mp onY
    obtain ⟨d,hd,rfl⟩ := mem_image.mp onZ
    have lift {u v : Incidence} (uOn : u ∈ mask.kept) (vOn : v ∈ mask.kept)
        (edge : (rowOppositeGraph sevenCycleLeafRows centralRow).Adj (label u) (label v)) :
        rowGraph.Adj u v := ⟨(row u uOn).trans (row v vOn).symm,(row u uOn).symm ▸ edge,rfl,rfl⟩
    exact congrArg label
      (mask.safe ha hb hd (xy.imp (lift ha hb) (lift hb ha)) (xz.imp (lift ha hd) (lift hd ha)))
  have card : chosen.card = mask.kept.card := card_image_of_injOn (by
    intro a ha b hb eq
    exact Subtype.ext (Prod.ext ((row a ha).trans (row b hb).symm) eq))
  have upper := sevenCycleLeafRows_center_dissociation_card chosen safe
  have size : phaseComponentSize centerComponent = 8 := by
    calc
      _ = Fintype.card (Fin 8) := by
        rw [Fintype.card_congr centerCoord,phaseComponentSize,Fintype.card_of_subtype]
        intro a
        simp
      _ = _ := Fintype.card_fin 8
  have enough := mask.dense
  omega

open scoped Classical in
theorem sevenCycleLeafRows_center_residual_degree :
    rowGraph.degree (centerIncidence 6) = 3 := by
  rw [residualIncidenceGraph_degree_eq]
  change (unmarkedRowOppositeGraph sevenCycleLeafRows (fun _ _ => none) centralRow).degree 6 = 3
  have eq : unmarkedRowOppositeGraph sevenCycleLeafRows (fun _ _ => none) centralRow =
      rowOppositeGraph sevenCycleLeafRows centralRow := by
    ext x y
    simp [unmarkedRowOppositeGraph]
  rw [eq]
  simpa only [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] using sevenCycleLeafRows_center_degree_three

open scoped Classical in
/-- All remaining components of the fixture have degree at most two. -/
theorem sevenCycleLeafRows_budgeted_shape :
    ResidualIncidenceComponentsBudgetedMasksOrDegreeTwo sevenCycleLeafRows (fun _ _ => none) := by
  intro c
  by_cases same : c = centerComponent
  · exact Or.inl (same.symm ▸ sevenCycleLeafRows_budgeted_center)
  · right
    intro a on
    have different : a.val.1 ≠ centralRow := fun eq =>
      same ((ConnectedComponent.mem_supp_iff c a).mp on |>.symm.trans ((centerSupport a).mpr eq))
    have definitions : unmarkedRowOppositeGraph sevenCycleLeafRows (fun _ _ => none) a.val.1 =
        rowOppositeGraph sevenCycleLeafRows a.val.1 := by
      ext x y
      simp [unmarkedRowOppositeGraph]
    rw [residualIncidenceGraph_degree_eq,definitions]
    simpa only [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] using
      sevenCycleLeafRows_other_degree a.val.1 a.val.2 different

open scoped Classical in
/-- The new criterion is strictly stronger on this half-five-free input. -/
theorem sevenCycleLeafRows_not_old_shape :
    ¬ResidualIncidenceComponentsFixedMasksOrDegreeTwo sevenCycleLeafRows (fun _ _ => none) := by
  intro coverage
  rcases coverage centerComponent with fixed | degree
  · exact sevenCycleLeafRows_no_twoThirds_center fixed
  · have upper := degree (centerIncidence 6) ((centerSupport _).mpr rfl)
    rw [sevenCycleLeafRows_center_residual_degree] at upper
    omega

end OnlineReachabilityPreservers.SourceAudit
