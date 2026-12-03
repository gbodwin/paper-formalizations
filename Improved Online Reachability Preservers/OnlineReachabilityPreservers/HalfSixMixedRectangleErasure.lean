import OnlineReachabilityPreservers.HalfSixHexagonBlocks

/-! Cleaning after erasing the occupied corners of nonaligned rectangles. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The occupied incidences at which two rectangles have distinct other
rows and distinct other vertices. -/
noncomputable def mixedRectangleCorners {n p : ℕ} (paths : Fin p → List (Fin n)) :
    Finset (Fin p × Fin n) :=
  open scoped Classical in
  (pieceIncidences paths univ).filter fun a => ¬ IncidenceRectanglesAlignedAt paths a.1 a.2

theorem mem_mixedRectangleCorners {n p : ℕ} {paths : Fin p → List (Fin n)}
    {i : Fin p} {x : Fin n} :
    (i,x) ∈ mixedRectangleCorners paths ↔ x ∈ paths i ∧ ¬ IncidenceRectanglesAlignedAt paths i x := by
  classical
  simp only [mixedRectangleCorners, mem_filter, mem_pieceIncidences, mem_univ, true_and]

/-- Removing incidences cannot create a new nonaligned corner. -/
theorem mixedRectangleCorners_subset_of_rowwise {n p : ℕ}
    {paths kept : Fin p → List (Fin n)} (subset : ∀ i, (kept i).Subset (paths i)) :
    mixedRectangleCorners kept ⊆ mixedRectangleCorners paths := by
  intro a ha
  obtain ⟨on, bad⟩ := mem_mixedRectangleCorners.mp ha
  refine mem_mixedRectangleCorners.mpr ⟨subset _ on, fun aligned => bad ?_⟩
  intro j k y z ij ik xy xz xj xk yi yj zi zk
  exact aligned ij ik xy xz (subset _ xj) (subset _ xk) (subset _ yi) (subset _ yj)
    (subset _ zi) (subset _ zk)

/-- A family already admits closed blocks exactly when this deletion
is empty. -/
theorem mixedRectangleCorners_eq_empty_iff {n p : ℕ} (paths : Fin p → List (Fin n)) :
    mixedRectangleCorners paths = ∅ ↔ IncidenceRectangleBlockCover paths := by
  rw [incidenceRectangleBlockCover_iff_aligned]
  constructor
  · intro empty i x present
    by_contra no
    have member := mem_mixedRectangleCorners.mpr ⟨present, no⟩
    rw [empty] at member
    exact notMem_empty _ member
  · intro aligned
    apply eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨present, bad⟩ := mem_mixedRectangleCorners.mp member
    exact bad (aligned present)

/-- Deleting the shared corners of nonaligned rectangles leaves a
closed-block cover. All remaining incidences were aligned before the
deletion, and every comparison in the local test is a membership test. -/
theorem incidenceRectangleBlockCover_erase_mixedRectangleCorners {n p : ℕ}
    (paths : Fin p → List (Fin n)) :
    IncidenceRectangleBlockCover (erasePieceIncidences paths (mixedRectangleCorners paths)) := by
  apply IncidenceRectanglesAligned.rectangleBlockCover
  intro i x xi j k y z ij ik xy xz xj xk yi yj zi zk
  have aligned : IncidenceRectanglesAlignedAt paths i x := by
    classical
    obtain ⟨present, kept⟩ := mem_erasePieceIncidences.mp xi
    by_contra no
    exact kept (mem_mixedRectangleCorners.mpr ⟨present, no⟩)
  exact aligned ij ik xy xz (mem_erasePieceIncidences.mp xj).1 (mem_erasePieceIncidences.mp xk).1
    (mem_erasePieceIncidences.mp yi).1 (mem_erasePieceIncidences.mp yj).1
    (mem_erasePieceIncidences.mp zi).1 (mem_erasePieceIncidences.mp zk).1

/-- The incidence loss from removing the nonaligned corners is exactly
their cardinality, since they are all occupied original incidences. -/
theorem erase_mixedRectangleCorners_mass_add_loss {n p : ℕ}
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup) :
    (∑ i, (erasePieceIncidences paths (mixedRectangleCorners paths) i).length) +
      (mixedRectangleCorners paths).card = ∑ i, (paths i).length := by
  have supported : mixedRectangleCorners paths ⊆ pieceIncidences paths univ := by
    classical
    unfold mixedRectangleCorners
    exact filter_subset _ _
  simpa only [inter_eq_right.mpr supported] using
    erasePieceIncidences_mass_add_loss simple univ (mixedRectangleCorners paths)

/-- For paths with arbitrary rectangles, deleting nonaligned corners
and then repairing the closed blocks keeps half the remaining mass.
The repair balances lengths and degrees relative to the rows after
the first deletion. -/
theorem exists_balanced_intersection_repair_after_mixedRectangleCorners {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) :
    let aligned := erasePieceIncidences paths (mixedRectangleCorners paths)
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (aligned i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ i, (aligned i).length ≤ 2 * (kept i).length) ∧
      (∀ x, (occurrences (fun i => (aligned i).toFinset) x).card ≤
        2 * (occurrences (fun i => (kept i).toFinset) x).card) ∧
      (∑ i, (paths i).length) ≤ 2 * (∑ i, (kept i).length) + (mixedRectangleCorners paths).card := by
  let aligned := erasePieceIncidences paths (mixedRectangleCorners paths)
  have simpleAligned (i) :=
    (erasePieceIncidences_sublist paths (mixedRectangleCorners paths) i).nodup (simple i)
  obtain ⟨kept, sub, unique, rows, cols, _⟩ :=
    exists_optimal_balanced_intersection_repair_of_closed_blocks aligned simpleAligned
      (incidenceRectangleBlockCover_erase_mixedRectangleCorners paths)
  refine ⟨kept, sub, @unique, rows, cols, ?_⟩
  have keep : (∑ i, (aligned i).length) ≤ 2 * (∑ i, (kept i).length) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => rows i
  have loss := erase_mixedRectangleCorners_mass_add_loss simple
  change (∑ i, (aligned i).length) + (mixedRectangleCorners paths).card = _ at loss
  omega

/-- If r times the mass left by the first deletion reaches the original
mass, then 2r times the final retained mass reaches the original mass.
Both interval tests transfer to the retained sublists. -/
theorem exists_interval_safe_repair_after_mixedRectangleCorners {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (safe : HalfSixIntervalTrianglesSafe paths)
    (charge : (∑ i, (paths i).length) ≤
      r * ((∑ i, (paths i).length) - (mixedRectangleCorners paths).card)) :
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      HalfSixIntervalTrianglesSafe kept ∧
      (∑ i, (paths i).length) ≤ (2 * r) * (∑ i, (kept i).length) := by
  obtain ⟨kept, toAligned, unique, _, _, paid⟩ :=
    exists_balanced_intersection_repair_after_mixedRectangleCorners paths simple
  have sub (i) := (toAligned i).trans (erasePieceIncidences_sublist paths (mixedRectangleCorners paths) i)
  refine ⟨kept, sub, @unique, ?_, ?_⟩
  · exact safe.of_projection (OrderIso.refl (Fin p)).toOrderEmbedding id
      (fun {i _ _} => listBefore_of_sublist (simple i) (sub i))
  · have afterCharge :
        (∑ i, (paths i).length) - (mixedRectangleCorners paths).card ≤
        2 * (∑ i, (kept i).length) := by omega
    exact charge.trans (by
      calc
        _ ≤ r * (2 * (∑ i, (kept i).length)) := Nat.mul_le_mul_left _ afterCharge
        _ = _ := by ac_rfl)

/-- With the two interval tests and a (1/r) initial retention bound,
the indexed half-six cleaner has loss factor (784r). -/
theorem regularization_list_output_average_half_six_after_mixedRectangleCorners {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (safe : HalfSixIntervalTrianglesSafe paths)
    (charge : (∑ i, (paths i).length) ≤
      r * ((∑ i, (paths i).length) - (mixedRectangleCorners paths).card))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (784 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨kept, sub, unique, keptSafe, retained⟩ :=
    exists_interval_safe_repair_after_mixedRectangleCorners paths simple safe charge
  simpa only [← Nat.mul_assoc] using
    regularization_list_output_average_half_six_of_triangle_interval_repair
      paths kept simple free sub (fun {i j x y} => @unique i j x y) keptSafe hn hp dense long retained

/-- The distinct nonempty version has loss factor (14112r). -/
theorem regularization_literal_output_average_half_six_after_mixedRectangleCorners {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (safe : HalfSixIntervalTrianglesSafe paths)
    (charge : (∑ i, (paths i).length) ≤
      r * ((∑ i, (paths i).length) - (mixedRectangleCorners paths).card))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (14112 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨kept, sub, unique, keptSafe, retained⟩ :=
    exists_interval_safe_repair_after_mixedRectangleCorners paths (fun i => (valid i).2) safe charge
  simpa only [← Nat.mul_assoc] using
    regularization_literal_output_average_half_six_of_triangle_interval_repair
      paths kept distinct valid free sub (fun {i j x y} => @unique i j x y) keptSafe hn hp dense retained

private def mixedCornerCycleRows : Fin 3 → List (Fin 4) :=
  ![[1, 0, 2], [2, 0, 3], [3, 0, 1]]

private instance (i : Fin 3) (x y : Fin 4) : Decidable (Before mixedCornerCycleRows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem mixedCornerCycleRows_fullFree (cutoff : ℕ) :
    BridgeFree (Before mixedCornerCycleRows) cutoff := by
  have outgoing : ∀ (i j : Fin 3) (x y z : Fin 4), x ≠ 0 →
      Before mixedCornerCycleRows i x y → Before mixedCornerCycleRows j x z → i = j := by
    decide +kernel
  have incoming : ∀ (i j : Fin 3) (x y z : Fin 4), x = 0 →
      Before mixedCornerCycleRows i x y → Before mixedCornerCycleRows j z y → i = j := by
    decide +kernel
  intro k _
  refine ⟨fun b => ?_⟩
  by_cases atCenter : b.vertex 0 = 0
  · exact b.river_ne_arc (Fin.last k)
      (incoming _ _ _ _ _ atCenter b.riverStep (b.arcStep (Fin.last k)))
  · exact b.river_ne_arc 0 (outgoing _ _ _ _ _ atCenter b.riverStep (b.arcStep 0))

private theorem mixedCornerCycleRows_corners :
    mixedRectangleCorners mixedCornerCycleRows = (univ : Finset (Fin 3)) ×ˢ {0} := by
  have partners : ∀ (i j k : Fin 3) (x : Fin 4),
      (x ≠ 0 ∧ i ≠ j ∧ i ≠ k ∧ x ∈ mixedCornerCycleRows i ∧ x ∈ mixedCornerCycleRows j ∧
        x ∈ mixedCornerCycleRows k) → j = k := by decide +kernel
  ext a
  obtain ⟨i, x⟩ := a
  rw [mem_mixedRectangleCorners]
  simp only [mem_product, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨present, bad⟩
    by_contra hx
    apply bad
    intro j k y z ij ik xy xz xj xk yi yj zi zk
    exact Or.inl (partners i j k x ⟨hx, ij, ik, present, xj, xk⟩)
  · rintro rfl
    have on : ∀ j, (0 : Fin 4) ∈ mixedCornerCycleRows j := by decide +kernel
    refine ⟨on i, fun aligned => ?_⟩
    fin_cases i
    · exact (by decide : ¬ ((2 : Fin 3) = 1 ∨ (1 : Fin 4) = 2))
        (@aligned 2 1 1 2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (by decide : ¬ ((0 : Fin 3) = 2 ∨ (2 : Fin 4) = 3))
        (@aligned 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (by decide : ¬ ((1 : Fin 3) = 0 ∨ (3 : Fin 4) = 1))
        (@aligned 1 0 3 1 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem mixedCornerCycleRows_one_erasure :
    ∃ kept : Fin 3 → List (Fin 4),
      (∀ i, (kept i).Sublist (mixedCornerCycleRows i)) ∧
      IncidenceRectangleBlockCover kept ∧ (∑ i, (kept i).length) = 8 := by
  let kept : Fin 3 → List (Fin 4) := ![[1, 2], [2, 0, 3], [3, 0, 1]]
  have small : ∀ (i j : Fin 3), i ≠ j → (i = 0 ∨ j = 0) →
      ((kept i).toFinset ∩ (kept j).toFinset).card ≤ 1 := by decide +kernel
  have offZero {i j : Fin 3} {x y : Fin 4} (ij : i ≠ j) (xy : x ≠ y)
      (xi : x ∈ kept i) (xj : x ∈ kept j) (yi : y ∈ kept i) (yj : y ∈ kept j) : i ≠ 0 ∧ j ≠ 0 := by
    have forbid (zero : i = 0 ∨ j = 0) : False :=
      xy (card_le_one_iff.mp (small i j ij zero)
        (mem_inter.mpr ⟨List.mem_toFinset.mpr xi, List.mem_toFinset.mpr xj⟩)
        (mem_inter.mpr ⟨List.mem_toFinset.mpr yi, List.mem_toFinset.mpr yj⟩))
    exact ⟨fun on => forbid (Or.inl on), fun on => forbid (Or.inr on)⟩
  refine ⟨kept, by decide +kernel, IncidenceRectanglesAligned.rectangleBlockCover ?_, by decide +kernel⟩
  intro i x xi j k y z ij ik xy xz xj xk yi yj zi zk
  have first := offZero ij xy xi xj yi yj
  have second := offZero ik xz xi xk zi zk
  apply Or.inl
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- The first deletion can remove every occurrence of a vertex even
when the input is full-bridge-free at every cutoff. Here it deletes
three of nine incidences at one vertex, although one deletion suffices
for the closed-block condition. -/
theorem exists_full_bridgeFree_erase_mixedRectangleCorners_drops_vertex :
    ∃ paths : Fin 3 → List (Fin 4),
      (∀ i, (paths i).Nodup) ∧ (∀ cutoff, BridgeFree (Before paths) cutoff) ∧
      (∑ i, (paths i).length) = 9 ∧
      mixedRectangleCorners paths = (univ : Finset (Fin 3)) ×ˢ {0} ∧
      (∀ i, (0 : Fin 4) ∈ paths i) ∧
      (∀ i, (0 : Fin 4) ∉ erasePieceIncidences paths (mixedRectangleCorners paths) i) ∧
      ∃ kept : Fin 3 → List (Fin 4),
        (∀ i, (kept i).Sublist (paths i)) ∧
        IncidenceRectangleBlockCover kept ∧ (∑ i, (kept i).length) = 8 := by
  refine ⟨mixedCornerCycleRows, by decide +kernel, mixedCornerCycleRows_fullFree,
    by decide +kernel, mixedCornerCycleRows_corners, by decide +kernel, ?_, mixedCornerCycleRows_one_erasure⟩
  intro i on
  exact (mem_erasePieceIncidences.mp on).2 (by rw [mixedCornerCycleRows_corners]; simp)

end OnlineReachabilityPreservers
