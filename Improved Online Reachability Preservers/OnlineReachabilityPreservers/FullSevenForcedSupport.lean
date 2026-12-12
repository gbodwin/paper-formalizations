import OnlineReachabilityPreservers.FullSevenForcedDensity
import OnlineReachabilityPreservers.SynchronizedFullCleaning
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Only the support of triangles on distinct rows needs to be linear. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

/-- There is no size constraint on the sublists. Outside these sublists
the rows may share arbitrarily many labels. -/
theorem regularization_list_frozen_full_seven_of_linear_triangle_support
    (rows core : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (sub : ∀ i, (core i).Sublist (rows i))
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ core i → x ∈ core j →
      y ∈ core i → y ∈ core j → x = y)
    (support : ∀ t : DirectedRowTriangle rows, ∀ i, t.vertex i ∈ core (t.row i) ∧
      t.vertex (i+1) ∈ core (t.row i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 7 ∧
      M ≤ 294*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out := by
  by_cases big : 6*(∑ i, (rows i).length) ≤ 7*(∑ i, (core i).length)
  · exact regularization_list_frozen_full_seven_of_linear_core rows core ss free sub (@unique)
      hn hp dense long big
  have nd (i) := (sub i).nodup (ss i)
  have ok : BridgeFree (Before core) 7 :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := core) (k := 7) (half := false)
      ss sub free
  obtain ⟨D,safe,cost⟩ := fullSeven_third_erasure core hn nd (@unique) ok
  let del := pieceIncidences core univ ∩ D
  have empty : IsEmpty (DirectedRowTriangle (erasePieceIncidences rows del)) := by
    refine ⟨fun t => ?_⟩
    have orig (i) := (before_erase_iff_surviving_endpoints (pieces := rows)
      (deleted := del) (ss (t.row i))).mp (t.step i)
    let old : DirectedRowTriangle rows := ⟨t.row,t.distinctRows,t.vertex,fun i => (orig i).1⟩
    have step (i) : Before (erasePieceIncidences core D) (t.row i) (t.vertex i) (t.vertex (i+1)) := by
      obtain ⟨a,b⟩ := support old i
      refine (before_erase_iff_surviving_endpoints (nd _)).mpr ⟨?_,?_,?_⟩
      · exact (listBefore_sublist_iff (paths := rows) (cut := core) (ss (t.row i))
          (sub _) a b).mpr (orig i).1
      · exact fun h => (orig i).2.1 (mem_inter.mpr
          ⟨mem_pieceIncidences.mpr ⟨mem_univ _,a⟩,h⟩)
      exact fun h => (orig i).2.2 (mem_inter.mpr
        ⟨mem_pieceIncidences.mpr ⟨mem_univ _,b⟩,h⟩)
    exact safe (step 0) (step 1) (step 2)
  have small : 7*(pieceIncidences rows univ ∩ del).card ≤ 2*∑ i, (rows i).length := by
    have bound : (pieceIncidences rows univ ∩ del).card ≤ del.card := card_le_card inter_subset_right
    unfold del at bound ⊢
    omega
  obtain ⟨v,hv,q,hq,out,simple,legal,low,hi,caps⟩ :=
    regularization_list_frozen_full_of_distinct_row_cycle_erasure (cutoff := 7)
      rows ss free (by decide) del (noDistinctRowComparisonCyclesThrough_three_iff.mpr empty)
      hn hp dense long small
  exact ⟨v,hv,q,hq,out,simple,legal,by omega,hi,caps⟩

theorem regularization_literal_frozen_full_seven_of_linear_triangle_support
    (rows core : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (nonempty : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (sub : ∀ i, (core i).Sublist (rows i))
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ core i → x ∈ core j →
      y ∈ core i → y ∈ core j → x = y)
    (support : ∀ t : DirectedRowTriangle rows, ∀ i, t.vertex i ∈ core (t.row i) ∧
      t.vertex (i+1) ∈ core (t.row i))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      BridgeFree (Before out) 7 ∧ M ≤ 294*(∑ i, (out i).length) ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 294)
    rows distinct nonempty ss free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_linear_triangle_support rows core ss free sub
        (@unique) support hn hp dense long

end OnlineReachabilityPreservers
