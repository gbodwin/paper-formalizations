import OnlineReachabilityPreservers.HalfFiveCycleTailRows
import OnlineReachabilityPreservers.HalfFiveMixedResidualSelection

/-! Apply a phase certificate on a single row to the unmarked incidence system. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

/-- If one row spans the labels, its opposite graph is connected, and
every other row has opposite degree at most one, a phase certificate on
the spanning row supplies the local-mask criterion for the entire system. -/
theorem residualIncidenceComponentsLocalMasks_of_passive_spanning_row
    {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ} (rows : Fin p → List V)
    (center : Fin p) (root : V) (spans : ∀ x, x ∈ rows center)
    (connected : (rowOppositeGraph rows center).Preconnected)
    (short : ∀ i ≠ center, ∀ {x y z},
      (rowOppositeGraph rows i).Adj x y → (rowOppositeGraph rows i).Adj x z → y = z)
    (count : ℕ) (positive : 0 < count) (mask : Fin count → Finset V)
    (safe : ∀ a, HasAtMostOneNeighbor (rowOppositeGraph rows center).Adj (mask a))
    (mass : (3*count)*Fintype.card V ≤ 5*(∑ a, (mask a).card))
    (edgeBound : ∀ {x y}, (rowOppositeGraph rows center).Adj x y →
      7*((univ : Finset (Fin count)).filter (fun a => x ∈ mask a ∧ y ∈ mask a)).card ≤ 3*count) :
    ResidualIncidenceComponentsLocalMasksOrDegreeTwo rows (fun _ _ => none) := by
  let G := residualIncidenceGraph rows (fun _ _ => none)
  let I := ResidualRowIncidence rows (fun _ _ => none)
  let cell (x : V) : I := ⟨(center,x), spans x, rfl⟩
  let send : rowOppositeGraph rows center →g G :=
    ⟨cell, fun {_ _} edge => ⟨rfl, edge, rfl, rfl⟩⟩
  let component := G.connectedComponentMk (cell root)
  have support (a : I) : a ∈ component.supp ↔ a.val.1 = center := by
    constructor
    · intro inside
      obtain ⟨walk⟩ : G.Reachable a (cell root) := ConnectedComponent.exact inside
      have sameRow {u v : I} (w : G.Walk u v) : u.val.1 = v.val.1 := by
        induction w with
        | nil => rfl
        | cons edge _ ih => exact edge.1.trans ih
      exact sameRow walk
    · intro on
      have eq : a = cell a.val.2 := Subtype.ext (Prod.ext on rfl)
      rw [eq]
      exact ConnectedComponent.sound ((connected a.val.2 root).map send)
  let coordinate : V ≃ ↥component.supp :=
    Equiv.ofBijective (fun x => ⟨cell x, (support _).mpr rfl⟩) (by
      constructor
      · intro a b eq
        exact congrArg (fun x : ↥component.supp => x.val.val.2) eq
      · intro x
        exact ⟨x.val.val.2, Subtype.ext (Subtype.ext (Prod.ext ((support _).mp x.property).symm rfl))⟩)
  have imageAdj (x y : V) :
      G.Adj (coordinate x).val (coordinate y).val ↔ (rowOppositeGraph rows center).Adj x y := by
    change (center = center ∧ (rowOppositeGraph rows center).Adj x y ∧
      (none : Option (Fin p)) = none ∧ (none : Option (Fin p)) = none) ↔ _
    simp
  intro c
  by_cases same : c = component
  · subst c
    refine Or.inr (Or.inl (passiveComponentMasks_of_component_coordinates coordinate imageAdj
      count positive mask safe mass ?_))
    intro x y edge
    convert edgeBound edge using 2
    apply congrArg Finset.card
    ext a
    simp
  · right
    right
    intro a on
    have off : a.val.1 ≠ center := fun eq =>
      same ((ConnectedComponent.mem_supp_iff c a).mp on |>.symm.trans ((support a).mpr eq))
    rw [residualIncidenceGraph_degree_eq]
    apply Nat.le_trans _ (show 1 ≤ 2 by decide)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro y hy z hz
    let H := unmarkedRowOppositeGraph rows (fun _ _ => none) a.val.1
    have left := ((H.mem_neighborFinset a.val.2 y).mp hy).1
    have right := ((H.mem_neighborFinset a.val.2 z).mp hz).1
    exact short a.val.1 off left right

namespace SourceAudit

theorem cycleTailRows_local_shape_of_phases {n : ℕ} (attachment : Fin (n+1))
    (positive : 0 < attachment.val) (count : ℕ) (somePhase : 0 < count)
    (mask : Fin count → Finset (Fin (n+1)))
    (safe : ∀ a, HasAtMostOneNeighbor (cycleTailGraph attachment positive).Adj (mask a))
    (mass : (3*count)*(n+1) ≤ 5*(∑ a, (mask a).card))
    (edgeBound : ∀ {x y}, (cycleTailGraph attachment positive).Adj x y →
      7*((univ : Finset (Fin count)).filter (fun a => x ∈ mask a ∧ y ∈ mask a)).card ≤ 3*count) :
    ResidualIncidenceComponentsLocalMasksOrDegreeTwo (cycleTailRows attachment) (fun _ _ => none) := by
  have centerGraph := cycleTailRows_center_graph attachment positive
  have spans (x : Fin (n+1)) : x ∈ cycleTailRows attachment (cycleTailCenter n) := by
    simp [cycleTailRows, cycleTailCenter]
  have connected : (rowOppositeGraph (cycleTailRows attachment) (cycleTailCenter n)).Preconnected := by
    rw [centerGraph]
    have reaches : ∀ u : Fin (n+1), (cycleTailGraph attachment positive).Reachable 0 u :=
      Fin.induction (.refl 0) (fun i earlier =>
        earlier.trans (show (cycleTailGraph attachment positive).Adj i.castSucc i.succ from
          Or.inl rfl).reachable)
    intro x y
    exact (reaches x).symm.trans (reaches y)
  apply residualIncidenceComponentsLocalMasks_of_passive_spanning_row (cycleTailRows attachment)
    (cycleTailCenter n) 0 spans connected
    (fun i off {_ _ _} => cycleTailRows_noncentral_row_unique attachment positive i off)
    count somePhase mask
  · rwa [centerGraph]
  · simpa only [Fintype.card_fin] using mass
  · rwa [centerGraph]

end SourceAudit
end OnlineReachabilityPreservers
