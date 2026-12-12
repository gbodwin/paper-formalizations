import OnlineReachabilityPreservers.FullSevenTriangleCut
import OnlineReachabilityPreservers.FullLengthBucketCleaning
import OnlineReachabilityPreservers.ComponentSplitCleaning

/-! Constant retention through full cutoff seven at output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset

theorem NoDirectedComparisonTriangle.noWalkSeven {I V : Type*} [DecidableEq V]
    {rows : I → List V} (safe : NoDirectedComparisonTriangle rows)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (free : BridgeFree (Before rows) 7) : NoShortOtherRowWalk rows 7 := by
  apply (noShortOtherRowWalk_seven_iff_no_six_step_repeat rows (@unique) free).mpr
  intro i x y xy w a ha same
  have six : BridgeFree (Before rows) 6 := fun _ h => free (by omega)
  have lower {l : ℕ} (v : OtherRowWalk rows i x y l) : 6 ≤ l := by
    by_contra! bad
    exact (noShortOtherRowWalk_of_fullFree_unique_le_six rows (@unique) six le_rfl
      (by omega) xy).false v
  have back := (shortest_otherRowWalk w (fun h => lower h)).2 a (a+3)
    (by omega) (by omega) same
  have first := (w.step a (by omega)).2
  rw [same] at first
  have last := (w.step (a+3) (by omega)).2
  have close : Before rows (w.row (a+3)) (w.vertex (a+3)) (w.vertex (a+1)) :=
    ⟨last.1,first.2.1,last.2.2.trans (back.2.2.trans first.2.2)⟩
  exact safe close (w.step (a+1) (by omega)).2 (w.step (a+2) (by omega)).2

/-- Prune opposite intersections and cut against the two chosen landing
legs. Every rectangle of the retained family admits ordinary splitting. -/
theorem full_seven_rectangle_core {n p : ℕ} (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 7) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 50 * ∑ i, (kept i).length ∧
      NoDirectedComparisonTriangle kept ∧
      ∀ (A : Finset (Fin n)) (B : Finset (Fin p)) (D L : ℕ),
        BridgeFree (Before (listRegularizedPaths (restrictListPaths kept A B) D L)) 7 := by
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (base i).Nodup := (sub i).nodup (ss i)
  have ok : BridgeFree (Before base) 7 := removeOppositeIntersections_fullFree ss free
  have half : (∑ i, (rows i).length) ≤ 2 * ∑ i, (base i).length :=
    removeOppositeIntersections_mass ss free.halfFree (by decide)
  have one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ base i → x ∈ base j → y ∈ base i → y ∈ base j → x = y :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique ss free.halfFree (by decide) ne
  obtain ⟨kept,inside,mass,safe⟩ := exists_full_seven_triangle_cut (rows := base) nd (@one) ok
  have simple (i) := (inside i).nodup (nd i)
  have legal : BridgeFree (Before kept) 7 :=
    localOrderAdmissible_of_sublist (paths := base) (kept := kept) (k := 7) (half := false) nd inside ok
  have uniq {i j x y} (ne : i ≠ j) (a : x ∈ kept i) (b : x ∈ kept j)
      (c : y ∈ kept i) (d : y ∈ kept j) : x = y :=
    one ne ((inside i).subset a) ((inside j).subset b) ((inside i).subset c) ((inside j).subset d)
  refine ⟨kept,fun i => (inside i).trans (sub i),?_,safe,?_⟩
  · exact half.trans ((Nat.mul_le_mul_left 2 mass).trans_eq (by rw [← mul_assoc]; rfl))
  intro A B D L
  have tri : NoDirectedComparisonTriangle (restrictListPaths kept A B) :=
    safe.of_projection (copies := restrictListPaths kept A B) Subtype.val Subtype.val
      (fun {i _ _} => restrictListPaths_step (paths := kept) (A := A) (B := B) (i := i) (simple i.val))
  exact listRegularizedPaths_fullFree_of_no_short_otherRowWalk (restrictListPaths kept A B)
    (fun i => restrictListPath_nodup (simple i.val) A)
    (tri.noWalkSeven (fun {_ _ _ _} => restrictListPaths_unique (paths := kept) (fun {_ _ _ _} => uniq) A B)
      (restrictListPaths_fullFree simple legal A B)) D L

/-- The benchmark here is the input's own full-seven mass. All four
regularity bounds are computed at the output averages. -/
theorem regularization_list_output_average_full_seven {n p : ℕ}
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 9800*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases small : M ≤ 25 * max n p
  · have bound : M ≤ 9800 * max (min n M) (min p M) := by omega
    obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := 7) false
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,ok,mass,cap,caps⟩
  obtain ⟨kept,sub,mass,_,split⟩ := full_seven_rectangle_core rows ss free
  let K := ∑ i, (kept i).length
  change M ≤ 50*K at mass
  have upper : K ≤ M := sum_le_sum fun i _ => (sub i).length_le
  let H := max K ((M+24)/25)
  have low : M ≤ 25*H := by unfold H; omega
  obtain ⟨v,hv,q,hq,out,nd,ok,lower,cap,caps⟩ :=
    regularization_list_output_average_of_rectangle_splits (M := H) (k := 7)
      kept (fun i => (sub i).nodup (ss i)) false split hn hp (by omega) (by omega)
      (show H ≤ 2*K by unfold H; omega) (show K ≤ H from le_max_left ..)
  exact ⟨v,hv,q,hq,out,nd,ok,by omega,cap.trans (by unfold H; omega),caps⟩

/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_full_seven {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) 7 ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → BridgeFree (Before other) 7 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
        M ≤ 9800*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p 7 false hn hp
  exact ⟨rows,simple,ok,maximal,regularization_list_output_average_full_seven
    rows simple ok (hn.trans_le dense)⟩

/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_full_seven {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ BridgeFree (Before paths) 7) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 7 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → BridgeFree (Before other) 7 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
        BridgeFree (Before clean) 7 ∧
        M ≤ (18*9800)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 7) false hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := 7)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by decide) hn hp dense
      (fun _ => regularization_list_output_average_full_seven
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
