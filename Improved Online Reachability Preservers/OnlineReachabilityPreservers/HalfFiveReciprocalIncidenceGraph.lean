import Mathlib.Combinatorics.SimpleGraph.Dart
import OnlineReachabilityPreservers.DegreeTwoComponentPhaseTransport
import OnlineReachabilityPreservers.HalfFiveResidualOppositeEdges
import OnlineReachabilityPreservers.HalfFiveDegreeTwoRowOppositeCleaning

/-! A single graph on the unmarked incidences of all rows. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- An eligible label occurrence in a row. -/
def ResidualRowIncidence (rows : Fin p → List V) (marked : Fin p → V → Option (Fin p)) :=
  {x : Fin p × V // x.2 ∈ rows x.1 ∧ marked x.1 x.2 = none}

variable (rows : Fin p → List V) (marked : Fin p → V → Option (Fin p))

noncomputable instance : Fintype (ResidualRowIncidence rows marked) :=
  inferInstanceAs (Fintype {x : Fin p × V // x.2 ∈ rows x.1 ∧ marked x.1 x.2 = none})

/-- Adjacency takes place entirely within one row. -/
def residualIncidenceGraph : SimpleGraph (ResidualRowIncidence rows marked) where
  Adj x y := x.val.1 = y.val.1 ∧
    (unmarkedRowOppositeGraph rows marked x.val.1).Adj x.val.2 y.val.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.1 ▸ h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

variable {rows marked}

omit [Fintype V] in
private theorem residualIncidenceGraph_reachable_row {x y : ResidualRowIncidence rows marked}
    (path : (residualIncidenceGraph rows marked).Reachable x y) : x.val.1 = y.val.1 := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => rfl
  | cons edge _ rest => exact edge.1.trans rest

/-- The degree of an eligible incidence is its degree in the residual row graph. -/
theorem residualIncidenceGraph_degree_eq (x : ResidualRowIncidence rows marked) :
    (residualIncidenceGraph rows marked).degree x =
      (unmarkedRowOppositeGraph rows marked x.val.1).degree x.val.2 := by
  let toLabel (y : (residualIncidenceGraph rows marked).neighborSet x) :
      (unmarkedRowOppositeGraph rows marked x.val.1).neighborSet x.val.2 :=
    ⟨y.val.val.2,y.property.2⟩
  have injective : Function.Injective toLabel := by
    intro y z same
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (y.property.1.symm.trans z.property.1) (congrArg Subtype.val same)
  have surjective : Function.Surjective toLabel := by
    intro y
    have listed : y.val ∈ rows x.val.1 := by
      obtain ⟨j,fwd | rev⟩ := y.property.1
      · exact fwd.1.2.1
      · exact rev.2.1
    refine ⟨⟨⟨(x.val.1,y.val),listed,y.property.2.2⟩,rfl,y.property⟩,?_⟩
    rfl
  simpa only [card_neighborSet_eq_degree] using
    Fintype.card_congr (Equiv.ofBijective toLabel ⟨injective,surjective⟩)

theorem residualIncidenceGraph_degree_le
    (small : ∀ i v, (unmarkedRowOppositeGraph rows marked i).degree v ≤ 2) :
    ∀ x, (residualIncidenceGraph rows marked).degree x ≤ 2 :=
  fun x => (residualIncidenceGraph_degree_eq x).le.trans (small x.val.1 x.val.2)

theorem residualIncidenceGraph_no_four_cycle_of_local_degree
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows marked)
    {u : ResidualRowIncidence rows marked} (w : (residualIncidenceGraph rows marked).Walk u u)
    (cycle : w.IsCycle) (small : ∀ x ∈ w.support, (residualIncidenceGraph rows marked).degree x ≤ 2) :
    w.length ≠ 4 := by
  let graph := residualIncidenceGraph rows marked
  let i := u.val.1
  let slice : Set (ResidualRowIncidence rows marked) := fun x => x.val.1 = i
  have allHere (x : ResidualRowIncidence rows marked) (on : x ∈ w.support) : x ∈ slice := by
    have reaches : graph.Reachable u x := (w.takeUntil x on).reachable
    exact (residualIncidenceGraph_reachable_row reaches).symm
  let lifted := w.induce slice allHere
  have mappedBack : (lifted.map (SimpleGraph.Embedding.induce _).toHom : graph.Walk u u) = w :=
    Walk.map_induce w allHere
  have liftCycle : lifted.IsCycle := by
    have mapped : (lifted.map (SimpleGraph.Embedding.induce _).toHom : graph.Walk u u).IsCycle :=
      mappedBack.symm ▸ cycle
    exact mapped.of_map
  let rowProjection : graph.induce slice →g unmarkedRowOppositeGraph rows marked i :=
    ⟨fun x => x.val.val.2,fun {a b} h => a.property ▸ (induce_adj.mp h).2⟩
  have projInj : Function.Injective rowProjection := by
    intro a b same
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (a.property.trans b.property.symm) same
  have rowSmall (v : V) (on : v ∈ (lifted.map rowProjection).support) :
      (unmarkedRowOppositeGraph rows marked i).degree v ≤ 2 := by
    rw [Walk.support_map] at on
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp on
    have point : a.val ∈ w.support := by
      let includeRow := (SimpleGraph.Embedding.induce slice : graph.induce slice ↪g graph).toHom
      have belongs : a.val ∈ lifted.support.map includeRow := List.mem_map.mpr ⟨a,ha,rfl⟩
      have comesBack : (lifted.map includeRow).support = w.support :=
        congrArg (fun walk : graph.Walk u u => walk.support) mappedBack
      exact comesBack ▸ (Walk.support_map includeRow lifted).symm ▸ belongs
    have bound := small a.val point
    rw [residualIncidenceGraph_degree_eq,a.property] at bound
    exact bound
  have avoid := unmarkedRowOppositeGraph_no_four_cycle_of_local_degree rows marked free matched i
    (lifted.map rowProjection) (liftCycle.map projInj) rowSmall
  have comesBack : lifted.length = w.length :=
    (Walk.length_map _ _).symm.trans (congrArg Walk.length mappedBack)
  rwa [Walk.length_map,comesBack] at avoid

theorem residualIncidenceGraph_no_four_cycle
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows marked)
    (small : ∀ i v, (unmarkedRowOppositeGraph rows marked i).degree v ≤ 2)
    {u : ResidualRowIncidence rows marked} (w : (residualIncidenceGraph rows marked).Walk u u)
    (cycle : w.IsCycle) : w.length ≠ 4 :=
  residualIncidenceGraph_no_four_cycle_of_local_degree free matched w cycle
    (fun x _ => residualIncidenceGraph_degree_le small x)

omit [Fintype V] in
private theorem residualIncidenceGraph_dart_other
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows marked)
    (d : (residualIncidenceGraph rows marked).Dart) :
    ∃! j, j ≠ d.fst.val.1 ∧ OppositeEdgeWitness rows d.fst.val.1 j d.fst.val.2 d.snd.val.2 ∧
      (unmarkedRowOppositeGraph rows marked j).Adj d.fst.val.2 d.snd.val.2 :=
  unmarkedRowOppositeGraph_unique_reciprocal_edge rows marked free matched d.adj.2

/-- Pair a residual oriented edge to the same endpoints on its unique
opposite row. -/
noncomputable def residualIncidenceMate
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows marked)
    (d : (residualIncidenceGraph rows marked).Dart) : (residualIncidenceGraph rows marked).Dart := by
  let j := Classical.choose (residualIncidenceGraph_dart_other free matched d).exists
  have data := Classical.choose_spec (residualIncidenceGraph_dart_other free matched d).exists
  have within :
      d.fst.val.2 ∈ rows j ∧ d.snd.val.2 ∈ rows j := by
    rcases data.2.1 with ⟨_,reversed⟩ | ⟨forward,_⟩
    · exact ⟨reversed.2.1,reversed.1⟩
    · exact ⟨forward.1,forward.2.1⟩
  exact ⟨(⟨(j,d.fst.val.2),within.1,data.2.2.2.1⟩,
    ⟨(j,d.snd.val.2),within.2,data.2.2.2.2⟩),⟨rfl,data.2.2⟩⟩

omit [Fintype V] in
theorem residualIncidenceMate_spec
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows marked)
    (d : (residualIncidenceGraph rows marked).Dart) :
    let e := residualIncidenceMate free matched d
    e.fst.val.1 ≠ d.fst.val.1 ∧ OppositeEdgeWitness rows d.fst.val.1 e.fst.val.1 d.fst.val.2 d.snd.val.2 ∧
      e.fst.val.2 = d.fst.val.2 ∧ e.snd.val.2 = d.snd.val.2 := by
  dsimp only [residualIncidenceMate]
  have facts := Classical.choose_spec (residualIncidenceGraph_dart_other free matched d).exists
  exact ⟨facts.1,facts.2.1,rfl,rfl⟩

omit [Fintype V] in
theorem residualIncidenceMate_separate
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows marked)
    (d : (residualIncidenceGraph rows marked).Dart) :
    let g := residualIncidenceGraph rows marked
    g.connectedComponentMk (residualIncidenceMate free matched d).fst ≠ g.connectedComponentMk d.fst := by
  intro _ same
  have reaches := ConnectedComponent.exact same
  exact (residualIncidenceMate_spec free matched d).1 (residualIncidenceGraph_reachable_row reaches)

omit [Fintype V] in
theorem residualIncidenceMate_row_eq
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows marked)
    (d : (residualIncidenceGraph rows marked).Dart) (j : Fin p)
    (away : j ≠ d.fst.val.1) (witness : OppositeEdgeWitness rows d.fst.val.1 j d.fst.val.2 d.snd.val.2)
    (edge : (unmarkedRowOppositeGraph rows marked j).Adj d.fst.val.2 d.snd.val.2) :
    (residualIncidenceMate free matched d).fst.val.1 = j :=
  (residualIncidenceGraph_dart_other free matched d).unique
    ⟨(residualIncidenceMate_spec free matched d).1,
      (residualIncidenceMate_spec free matched d).2.1,(residualIncidenceMate free matched d).adj.2⟩
    ⟨away,witness,edge⟩

omit [Fintype V] in
theorem residualIncidenceMate_involutive
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows marked) :
    Function.Involutive (residualIncidenceMate free matched) := by
  intro d
  let e := residualIncidenceMate free matched d
  let f := residualIncidenceMate free matched e
  have spec : e.fst.val.1 ≠ d.fst.val.1 ∧
      OppositeEdgeWitness rows d.fst.val.1 e.fst.val.1 d.fst.val.2 d.snd.val.2 ∧
      e.fst.val.2 = d.fst.val.2 ∧ e.snd.val.2 = d.snd.val.2 :=
    residualIncidenceMate_spec free matched d
  have specBack := residualIncidenceMate_spec free matched e
  have turned : OppositeEdgeWitness rows e.fst.val.1 d.fst.val.1 e.fst.val.2 e.snd.val.2 := by
    rw [spec.2.2.1,spec.2.2.2]
    exact spec.2.1.symm
  have back : f.fst.val.1 = d.fst.val.1 :=
    residualIncidenceMate_row_eq free matched e d.fst.val.1 spec.1.symm turned
      (by simpa only [spec.2.2.1,spec.2.2.2] using d.adj.2)
  apply Dart.ext
  apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext
  · exact back
  · exact specBack.2.2.1.trans spec.2.2.1
  · exact f.adj.1.symm.trans (back.trans d.adj.1)
  · exact specBack.2.2.2.trans spec.2.2.2

omit [Fintype V] in
theorem residualIncidenceMate_reverses
    (free : HalfBridgeFree (Before rows) 2) (matched : MarkedOppositeCohorts rows marked)
    (d : (residualIncidenceGraph rows marked).Dart) :
    residualIncidenceMate free matched d.symm = (residualIncidenceMate free matched d).symm := by
  let e := residualIncidenceMate free matched d
  let f := residualIncidenceMate free matched d.symm
  have spec : e.fst.val.1 ≠ d.fst.val.1 ∧
      OppositeEdgeWitness rows d.fst.val.1 e.fst.val.1 d.fst.val.2 d.snd.val.2 ∧
      e.fst.val.2 = d.fst.val.2 ∧ e.snd.val.2 = d.snd.val.2 :=
    residualIncidenceMate_spec free matched d
  have specFlip := residualIncidenceMate_spec free matched d.symm
  have turned : OppositeEdgeWitness rows d.snd.val.1 e.fst.val.1 d.snd.val.2 d.fst.val.2 := by
    rw [← d.adj.1]
    rcases spec.2.1 with ⟨forward,reverse⟩ | ⟨forward,reverse⟩
    · exact Or.inr ⟨reverse,forward⟩
    · exact Or.inl ⟨reverse,forward⟩
  have same : f.fst.val.1 = e.fst.val.1 :=
    residualIncidenceMate_row_eq free matched d.symm e.fst.val.1
      (fun eq => spec.1 (eq.trans d.adj.1.symm)) turned
      (by
        change (unmarkedRowOppositeGraph rows marked e.fst.val.1).Adj d.snd.val.2 d.fst.val.2
        rw [← spec.2.2.1,← spec.2.2.2]
        exact e.adj.2.symm)
  apply Dart.ext
  apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext
  · exact same.trans e.adj.1
  · exact specFlip.2.2.1.trans spec.2.2.2.symm
  · exact f.adj.1.symm.trans same
  · exact specFlip.2.2.2.trans spec.2.2.1.symm

/-- Degree-two residual row graphs admit a joint selection through all
eligible incidences, including seven-cycle components. -/
theorem residualIncidences_exist_large_reciprocal_degree_one_selection
    (free : HalfBridgeFree (Before rows) 4) (matched : MarkedOppositeCohorts rows marked)
    (small : ∀ i v, (unmarkedRowOppositeGraph rows marked i).degree v ≤ 2) :
    let two : HalfBridgeFree (Before rows) 2 := fun k h => free (h.trans (by decide))
    let mate := residualIncidenceMate two matched
    let graph := residualIncidenceGraph rows marked
    ∃ kept : Finset (ResidualRowIncidence rows marked),
      3*Fintype.card (ResidualRowIncidence rows marked) ≤ 5*kept.card ∧
      ∀ d e : graph.Dart, d.fst = e.fst →
        d.fst ∈ kept → d.snd ∈ kept → e.snd ∈ kept →
        (mate d).fst ∈ kept → (mate d).snd ∈ kept →
        (mate e).fst ∈ kept → (mate e).snd ∈ kept → d.snd = e.snd := by
  intro two mate graph
  exact degreeTwo_exists_large_reciprocal_degree_one_selection mate
    (residualIncidenceMate_involutive two matched) (residualIncidenceMate_reverses two matched)
    (residualIncidenceMate_separate two matched) (residualIncidenceGraph_degree_le small)
    (residualIncidenceGraph_no_four_cycle free matched small)

end OnlineReachabilityPreservers
