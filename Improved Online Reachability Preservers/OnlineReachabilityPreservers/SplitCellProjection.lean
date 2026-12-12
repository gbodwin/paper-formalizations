import OnlineReachabilityPreservers.SplitBridgeCells

/-! Project both coordinates of an incidence back through the two splits. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset
open scoped Sigma.Lex
variable {n p : ℕ} {rows : Fin p → List (Fin n)} {A : Finset (Fin n)} {B : Finset (Fin p)}
  {D L : ℕ}

def sourceCell (rows : Fin p → List (Fin n)) (A : Finset (Fin n)) (B : Finset (Fin p)) (D L : ℕ)
    (t : ListBlockIndex (splitListVertices (restrictListPaths rows A B) D) L ×
      ListVertexBlockIndex (restrictListPaths rows A B) D) := (t.1.fst.val,t.2.fst.val)

theorem sourceCell_mem {i x} (hx : x ∈ listRegularizedPaths (restrictListPaths rows A B) D L i) :
    x.fst.val ∈ rows i.fst.val := by
  have first : x ∈ splitListVertices (restrictListPaths rows A B) D i.fst :=
    (List.mem_filter.mp hx).1
  have second : x.fst ∈ restrictListPaths rows A B i.fst := by
    rw [← splitListVertices_project (restrictListPaths rows A B) D i.fst]
    exact List.mem_map_of_mem first
  have last := List.mem_map_of_mem (f := Subtype.val) second
  unfold restrictListPaths at last
  rw [restrictListPath_map] at last
  exact (List.mem_filter.mp last).1

theorem sourceCell_one (simple : ∀ i, (rows i).Nodup) :
    let paths := listRegularizedPaths (restrictListPaths rows A B) D L
    ∀ i x j y, x ∈ paths i → y ∈ paths j →
      sourceCell rows A B D L (i,x) = sourceCell rows A B D L (j,y) → (i,x) = (j,y) := by
  intro paths i x j y hx hy same
  have parent : i.fst = j.fst := Subtype.ext (congrArg Prod.fst same)
  have label : x.fst = y.fst := Subtype.ext (congrArg Prod.snd same)
  let restricted := restrictListPaths rows A B
  let copied := splitListVertices restricted D
  have left : x ∈ copied i.fst := (List.mem_filter.mp hx).1
  have right : y ∈ copied j.fst := (List.mem_filter.mp hy).1
  rw [← parent] at right
  have nodup : ((copied i.fst).map (fun v => v.fst)).Nodup := by
    unfold copied
    rw [splitListVertices_project]
    exact restrictListPath_nodup (simple i.fst.val) A
  obtain rfl := List.inj_on_of_nodup_map nodup left right label
  have : i=j := by
    by_contra ne
    exact splitListPaths_disjoint (paths := copied) (width := L) ne parent hx hy
  rw [this]

end OnlineReachabilityPreservers.IncidenceSample
