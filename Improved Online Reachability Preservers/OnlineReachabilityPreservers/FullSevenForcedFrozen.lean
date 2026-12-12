import OnlineReachabilityPreservers.FullSevenForcedErasure

/-! Frozen averages from linear subfamilies of a full-seven input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem packed_score_294_of_four_sevenths {M K : ℕ} (upper : K≤M) (lower : 4*M≤7*K) :
    12*(294+2)*M^2+5*294*K^2≤24*294*M*K := by
  have fits : (K:ℝ)≤M := by exact_mod_cast upper
  have enough : (4:ℝ)*(M:ℝ)≤7*(K:ℝ) := by exact_mod_cast lower
  have slope : 0≤(24*294/7-5*294*4/49)*(M:ℝ)-(5*294/7)*(K:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have product := mul_nonneg (sub_nonneg.mpr enough) slope
  have score : (12:ℝ)*(294+2)*(M:ℝ)^2+5*294*(K:ℝ)^2≤24*294*(M:ℝ)*(K:ℝ) := by
    nlinarith only [product,sq_nonneg (M:ℝ)]
  exact_mod_cast score

/-- Once at least four sevenths of the original mass lies on rows with no
directed comparison triangle, packing the protected pairs uses the
original widths and the two trims keep at least one part in 294. -/
theorem regularization_list_frozen_full_seven_of_four_sevenths_triangle_free_mass {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (triangleFree : NoDirectedComparisonTriangle rows)
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (upper : (∑ i, (rows i).length)≤M) (kept : 4*M≤7*(∑ i, (rows i).length)) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let D := 4*M/n
  let L := 4*M/p
  let copies := splitListVertices rows D
  have step {i x y} (comparison : Before copies i x y) : Before rows i x.fst y.fst :=
    splitListVertices_step (simple i) comparison
  have copiedFree : BridgeFree (Before copies) 7 :=
    free.split_list_vertices_any (·.fst) (fun {_ _ _} => step)
  have copiedTriangle : NoDirectedComparisonTriangle copies :=
    triangleFree.of_projection id (·.fst) (fun {_ _ _} => step)
  have capped : HasCappedFullSevenPathPartition copies L := by
    apply (hasCappedFullSevenPathPartition_iff_component_room copies L).mpr
    intro i x _
    exact (fullSevenPathLinkComponent_card_le_two_of_no_comparison_triangle copiedTriangle i x).trans
      ((Nat.le_div_iff_mul_le hp).mpr (by omega))
  have packed := split_of_cappedFullSevenPathPartition
    (fun i => splitListVertices_simple rows D i (simple i)) copiedFree (le_rfl : 7≤7) capped
  exact regularization_list_frozen_after_packing_standard_degree_copies_of_mass
    (half := false) rows hn hp dense long upper (packed_score_294_of_four_sevenths upper kept) packed

theorem regularization_list_frozen_full_seven_of_unique_intersections {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤14*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨D,safe,cost⟩ := fullSeven_third_erasure paths hn simple (@unique) free
  exact regularization_list_frozen_full_seven_of_triangle_erasure paths simple free
    D safe hn hp dense long cost

theorem regularization_literal_frozen_full_seven_of_unique_intersections {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤14*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨D,safe,cost⟩ := fullSeven_third_erasure paths hn simple (@unique) free
  exact regularization_literal_frozen_full_seven_of_triangle_erasure paths distinct nonempty simple free
    D safe hn hp dense cost

/-- It suffices to retain six sevenths of the input on sublists
with at most one common point per pair. The caps still use the
original mass and both original budgets. -/
theorem regularization_list_frozen_full_seven_of_linear_core {n p : ℕ}
    (rows core : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (sub : ∀ i, (core i).Sublist (rows i))
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ core i → x ∈ core j →
      y ∈ core i → y ∈ core j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (keep : 6*(∑ i, (rows i).length) ≤ 7*(∑ i, (core i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 7 ∧
      M ≤ 294*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out := by
  have nd (i) := (sub i).nodup (ss i)
  have ok : BridgeFree (Before core) 7 :=
    localOrderAdmissible_of_sublist (paths := rows) (kept := core) (k := 7) (half := false)
      ss sub free
  obtain ⟨D,safe,cost⟩ := fullSeven_third_erasure core hn nd (@unique) ok
  let out := erasePieceIncidences core D
  have part (i) := erasePieceIncidences_sublist core D i
  have legal : BridgeFree (Before out) 7 :=
    localOrderAdmissible_of_sublist (paths := core) (kept := out) (k := 7) (half := false)
      nd part ok
  have mass := erasePieceIncidences_mass_add_loss nd univ D
  exact regularization_list_frozen_full_seven_of_four_sevenths_triangle_free_mass out
    (fun i => (part i).nodup (nd i)) legal safe hn hp dense long
    (sum_le_sum fun i _ => ((part i).trans (sub i)).length_le) (by unfold out; omega)

end OnlineReachabilityPreservers
