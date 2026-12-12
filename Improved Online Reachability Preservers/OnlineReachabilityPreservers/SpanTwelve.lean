import OnlineReachabilityPreservers.SpanTrim
import OnlineReachabilityPreservers.EightGroupCore

/-! Constant retention at full cutoffs seven through twelve, with output averages and the full benchmark. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset

/-- The benchmark here is the input's own full-k mass. All four
regularity bounds are computed at the output averages. -/
theorem regularization_list_output_average_full_seven_to_twelve_constant {n p k : ℕ} (lo : 7 ≤ k) (hi : k ≤ 12)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ 406425600*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases small : M ≤ 50 * max n p
  · have bound : M ≤ 50 * max (min n M) (min p M) := by omega
    obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := k) false
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    have low : 50 ≤ 406425600 := by decide
    exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,ok,
      mass.trans (Nat.mul_le_mul_right _ low),cap,caps⟩
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (base i).Nodup := (sub i).nodup (ss i)
  have ok : BridgeFree (Before base) k := removeOppositeIntersections_fullFree ss free
  have half : (∑ i, (rows i).length) ≤ 2 * ∑ i, (base i).length :=
    removeOppositeIntersections_mass ss free.halfFree (by omega)
  have one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ base i → x ∈ base j → y ∈ base i → y ∈ base j → x = y :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique ss free.halfFree (by omega) ne
  obtain ⟨kept,inside,mass,safe⟩ := exists_full_seven_triangle_cut (rows := base) nd (@one) (fun _ h => ok (by omega))
  have simple (i) := (inside i).nodup (nd i)
  have legal : BridgeFree (Before kept) k :=
    localOrderAdmissible_of_sublist (paths := base) (kept := kept) (k := k) (half := false) nd inside ok
  have uniq {i j x y} (ne : i ≠ j) (a : x ∈ kept i) (b : x ∈ kept j)
      (c : y ∈ kept i) (d : y ∈ kept j) : x = y :=
    one ne ((inside i).subset a) ((inside j).subset b) ((inside i).subset c) ((inside j).subset d)
  have cycle : Detour.NoCycle kept 2 := by
    intro i x y a xy route _ off size
    cases route with
    | nil => exact listBefore_ne xy rfl
    | cons yz tail =>
      cases tail with
      | nil =>
        exact listBefore_ne xy (uniq (by simpa using off) xy.1 yz.2.1 xy.2.1 yz.1)
      | cons zu rest =>
        cases rest with
        | nil => exact safe xy yz zu
        | cons => simp at size
  let K := ∑ i, (kept i).length
  have lower : M ≤ 50*K := half.trans
    ((Nat.mul_le_mul_left 2 mass).trans_eq (by rw [← mul_assoc]; rfl))
  have upper : K ≤ M := sum_le_sum fun i _ => ((inside i).trans (sub i)).length_le
  obtain ⟨v,hv,q,hq,out,nd',ok',low,cap,caps⟩ :=
    Span.trim (g := 0) kept simple ⟨@uniq,cycle,legal,lo,by omega⟩ hn hp
      (show n ≤ K by omega) (show p ≤ K by omega)
  rw [Span.selectionCost,ite_eq_left (by omega)] at low
  change K ≤ 8128512 * _ at low
  exact ⟨v,hv,q,hq,out,nd',ok',by omega,cap.trans upper,caps⟩

/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_full_seven_to_twelve_constant {n p k : ℕ} (lo : 7 ≤ k) (hi : k ≤ 12)
    (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → BridgeFree (Before other) k →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
        M ≤ 406425600*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p k false hn hp
  exact ⟨rows,simple,ok,maximal,regularization_list_output_average_full_seven_to_twelve_constant lo hi
    rows simple ok (hn.trans_le dense)⟩

/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_full_seven_to_twelve_constant {n p k : ℕ} (lo : 7 ≤ k) (hi : k ≤ 12)
    (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ BridgeFree (Before paths) k) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) k ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → BridgeFree (Before other) k →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
        BridgeFree (Before clean) k ∧
        M ≤ (18*406425600)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) false hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := k)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by omega) hn hp dense
      (fun _ => regularization_list_output_average_full_seven_to_twelve_constant lo hi
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
