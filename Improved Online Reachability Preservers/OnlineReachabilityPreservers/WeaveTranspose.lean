import OnlineReachabilityPreservers.SpanTwelve
import OnlineReachabilityPreservers.IncidenceDegreeComponentCleaning
import OnlineReachabilityPreservers.IncidenceFullThree

/-! Exchange the budgets at full cutoff three by starting at full
cutoff seven and removing cyclic as well as transitive triangles. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Weave
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem no_triangle (free : BridgeFree (Before rows) 3)
    (safe : NoDirectedComparisonTriangle rows) :
    IncidenceNoTriangle (fun i v => v ∈ rows i) := by
  have stop {a b r x y z} (ab : a ≠ b) (ra : r ≠ a) (rb : r ≠ b)
      (f : Before rows a x y) (g : Before rows b y z)
      (rx : x ∈ rows r) (rz : z ∈ rows r) (xz : x ≠ z) : False := by
    rcases listBefore_total (paths := rows) (i := r) rx rz xz with h | h
    · exact (free (by decide)).false (threeListBridge ab ra rb f g h)
    exact safe f g h
  intro a b r x y z ab ra rb xy yz xz ax ay by' bz rx rz
  rcases listBefore_total (paths := rows) (i := a) ax ay xy with f|f <;>
    rcases listBefore_total (paths := rows) (i := b) by' bz yz with g|g
  · exact stop ab ra rb f g rx rz xz
  · rcases listBefore_total (paths := rows) (i := r) rx rz xz with h|h
    · exact stop rb ra.symm ab h g ax ay xy
    exact stop ra rb.symm ab.symm h f bz by' yz.symm
  · rcases listBefore_total (paths := rows) (i := r) rx rz xz with h|h
    · exact stop ra.symm ab.symm rb.symm f h by' bz yz
    exact stop rb.symm ab ra.symm g h ay ax xy.symm
  exact stop ab.symm rb ra g f rz rx xz.symm

theorem dual (one : IncidencePairUnique (fun i v => v ∈ rows i))
    (none : IncidenceNoTriangle (fun i v => v ∈ rows i)) :
    BridgeFree (Before (incidenceTranspose rows)) 3 := by
  intro d size
  refine ⟨fun b => ?_⟩
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · exact b.river_ne_arc 0 (one.swap (listBefore_ne b.riverStep)
      (mem_incidenceTranspose.mp b.riverStep.1) (mem_incidenceTranspose.mp b.riverStep.2.1)
      (mem_incidenceTranspose.mp (b.arcStep 0).1) (mem_incidenceTranspose.mp (b.arcStep 0).2.1))
  exact none.swap (b.distinctArcs.ne (by decide : (0 : Fin 2) ≠ 1))
    (b.river_ne_arc 0) (b.river_ne_arc 1)
    (b.distinctVertices.ne (by decide : (0 : Fin 3) ≠ 1))
    (b.distinctVertices.ne (by decide : (1 : Fin 3) ≠ 2))
    (b.distinctVertices.ne (by decide : (0 : Fin 3) ≠ 2))
    (mem_incidenceTranspose.mp (b.arcStep 0).1) (mem_incidenceTranspose.mp (b.arcStep 0).2.1)
    (mem_incidenceTranspose.mp (b.arcStep 1).1) (mem_incidenceTranspose.mp (b.arcStep 1).2.1)
    (mem_incidenceTranspose.mp b.riverStep.1) (mem_incidenceTranspose.mp b.riverStep.2.1)

theorem transpose (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) :
    ∃ swapped : Fin n → List (Fin p), (∀ j, (swapped j).Nodup) ∧
      BridgeFree (Before swapped) 3 ∧ (∑ i, (rows i).length) ≤ 50*∑ j, (swapped j).length := by
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (base i).Nodup := (sub i).nodup (ss i)
  have ok : BridgeFree (Before base) 7 := removeOppositeIntersections_fullFree ss free
  have half : (∑ i, (rows i).length) ≤ 2 * ∑ i, (base i).length :=
    removeOppositeIntersections_mass ss free.halfFree (by decide)
  have one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ base i → x ∈ base j → y ∈ base i → y ∈ base j → x = y :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique ss free.halfFree (by decide) ne
  obtain ⟨kept,inside,mass,safe⟩ := exists_full_seven_triangle_cut (rows := base) nd one ok
  have legal : BridgeFree (Before kept) 7 :=
    localOrderAdmissible_of_sublist (paths := base) (kept := kept) (k := 7) (half := false) nd inside ok
  have unique : IncidencePairUnique (fun i x => x ∈ kept i) := by
    intro a b x y xy ax ay bx by'
    by_contra ab
    exact xy (one ab ((inside a).subset ax) ((inside b).subset bx) ((inside a).subset ay) ((inside b).subset by'))
  refine ⟨incidenceTranspose kept,fun _ => sort_nodup ..,
    dual unique (no_triangle (fun _ h => legal (by omega)) safe),?_⟩
  simp only [incidenceTranspose,length_sort,sum_occurrences]
  have eq (i) := List.toFinset_card_of_nodup ((inside i).nodup (nd i))
  simp_rw [eq]
  omega

end OnlineReachabilityPreservers.Weave
