import OnlineReachabilityPreservers.FrozenHalfFourConflicts
import OnlineReachabilityPreservers.FullSevenTriangleFreeLinks

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem packed_score_fourteen_of_two_thirds {M K : ℕ} (upper : K≤M) (lower : 2*M≤3*K) :
    12*(14+2)*M^2+5*14*K^2≤24*14*M*K := by
  have fits : (K:ℝ)≤M := by exact_mod_cast upper
  have enough : (2:ℝ)*(M:ℝ)≤3*(K:ℝ) := by exact_mod_cast lower
  have slope : 0≤868*(M:ℝ)-210*(K:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have product := mul_nonneg (sub_nonneg.mpr enough) slope
  have score : (12:ℝ)*(14+2)*(M:ℝ)^2+5*14*(K:ℝ)^2≤24*14*(M:ℝ)*(K:ℝ) := by
    nlinarith only [product,sq_nonneg (M:ℝ)]
  exact_mod_cast score

/-- Once at least two thirds of the original mass lies on rows with no
directed comparison triangle, packing the protected pairs uses the
original widths and the two trims keep at least one fourteenth. -/
theorem regularization_list_frozen_full_seven_of_triangle_free_mass {n p M : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 7) (triangleFree : NoDirectedComparisonTriangle rows)
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (upper : (∑ i, (rows i).length)≤M) (kept : 2*M≤3*(∑ i, (rows i).length)) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤14*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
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
    (half := false) rows hn hp dense long upper (packed_score_fourteen_of_two_thirds upper kept) packed

/-- A deletion set that removes directed comparison triangles and costs
at most one third of the mass allows full-seven cleaning at the original
averages. The charge counts only incidences present in the input. -/
theorem regularization_list_frozen_full_seven_of_triangle_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (Fin p × Fin n))
    (triangleFree : NoDirectedComparisonTriangle (erasePieceIncidences paths deleted))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (cost : 3*(pieceIncidences paths univ ∩ deleted).card≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤14*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let trimmed := erasePieceIncidences paths deleted
  have sub (i : Fin p) := erasePieceIncidences_sublist paths deleted i
  have trimmedSimple (i : Fin p) := (sub i).nodup (simple i)
  have trimmedFree : BridgeFree (Before trimmed) 7 := by
    intro j short
    exact ⟨fun b => (free short).false (b.mapPaths id Function.injective_id
      (fun i _ _ => listBefore_of_sublist (simple i) (sub i)))⟩
  have mass : (∑ i, (trimmed i).length)+(pieceIncidences paths univ ∩ deleted).card=M :=
    erasePieceIncidences_mass_add_loss simple univ deleted
  exact regularization_list_frozen_full_seven_of_triangle_free_mass trimmed trimmedSimple trimmedFree triangleFree
    hn hp dense long (by omega) (by omega)

/-- The literal full-seven witness under a one-third triangle erasure. -/
theorem regularization_literal_frozen_full_seven_of_triangle_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i≠[]) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 7) (deleted : Finset (Fin p × Fin n))
    (triangleFree : NoDirectedComparisonTriangle (erasePieceIncidences paths deleted))
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (cost : 3*(pieceIncidences paths univ ∩ deleted).card≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M≤14*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 14)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_triangle_erasure paths simple free deleted triangleFree hn hp dense long cost

end OnlineReachabilityPreservers
