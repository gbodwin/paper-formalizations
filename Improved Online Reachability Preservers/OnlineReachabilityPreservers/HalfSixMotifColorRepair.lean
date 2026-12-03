import OnlineReachabilityPreservers.HalfBridgeReversalGraphs
import OnlineReachabilityPreservers.HighGirthIntervalJointCover

/-! Whole-row selection for half-six repair and its limitation on reversal rows. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Erase every incidence outside the chosen set of complete rows. -/
def halfSixKeepRowsMask {n p : ℕ} (keep : Finset (Fin p)) : Finset (Fin p × Fin n) :=
  univ.filter (fun cell => cell.1 ∉ keep)

private theorem erasePieceIncidences_keepRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (keep : Finset (Fin p)) (i : Fin p) :
    erasePieceIncidences paths (halfSixKeepRowsMask keep) i =
      if i ∈ keep then paths i else [] := by
  by_cases present : i ∈ keep
  · simp [erasePieceIncidences, halfSixKeepRowsMask, present]
  · simp [erasePieceIncidences, halfSixKeepRowsMask, present]

/-- An independent set of rows in the motif graph gives a valid joint cover
by removing all rows outside that set. -/
theorem halfSixJointIncidenceCover_of_motif_independent_rows {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (keep : Finset (Fin p)) (independent : ∀ ⦃i j⦄, i ∈ keep → j ∈ keep →
      ¬ (halfSixMotifGraph paths).Adj i j) :
    HalfSixJointIncidenceCover paths (halfSixKeepRowsMask keep) := by
  let kept := erasePieceIncidences paths (halfSixKeepRowsMask keep)
  have selected {i x} (present : x ∈ kept i) : i ∈ keep := by
    by_contra gone
    have empty : kept i = [] := by simp [kept, erasePieceIncidences_keepRows, gone]
    exact List.not_mem_nil (empty ▸ present)
  have sub (i : Fin p) : (kept i).Sublist (paths i) :=
    erasePieceIncidences_sublist paths (halfSixKeepRowsMask keep) i
  have noBridge (bridge : Bridge (Before kept) 1) : False := by
    let original : Bridge (Before paths) 1 := bridge.mapPaths id Function.injective_id
      (fun i _ _ h => listBefore_of_sublist (simple i) (sub i) h)
    exact independent (selected bridge.riverStep.1) (selected (bridge.arcStep 0).1)
      ⟨bridge.river_ne_arc 0, Or.inr (Or.inl ⟨original, Or.inl rfl, Or.inr ⟨0, rfl⟩⟩)⟩
  apply (halfSixJointIncidenceCover_iff_erased_properties paths simple _).mpr
  constructor
  · intro i j x y different xi xj yi yj
    by_contra apart
    exact independent (selected xi) (selected xj)
      ⟨different, Or.inl ⟨x, y, apart, (sub i).subset xi, (sub j).subset xj,
        (sub i).subset yi, (sub j).subset yj⟩⟩
  · exact ⟨fun _ pattern => (noBridge pattern.triangle).elim, fun b _ _ _ => (noBridge b).elim⟩

/-- A proper coloring of the motif graph with `l` layers gives a joint
cover retaining at least one `l`-th of the original incidences. -/
theorem exists_joint_cover_of_halfSix_motif_coloring {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (color : Fin p → Fin l) (layers : 0 < l)
    (proper : ∀ ⦃i j⦄, (halfSixMotifGraph paths).Adj i j → color i ≠ color j) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (paths i).length) ≤ l * (∑ i, (erasePieceIncidences paths repair i).length) := by
  let chosen (c : Fin l) := univ.filter (fun i => color i = c)
  let mass (c : Fin l) := ∑ i ∈ chosen c, (paths i).length
  have conservation : (∑ c, mass c) = ∑ i, (paths i).length :=
    sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) (fun i => (paths i).length)
  obtain ⟨c, _, maxMass⟩ := exists_max_image univ mass (⟨⟨0, layers⟩, mem_univ _⟩ :
    (univ : Finset (Fin l)).Nonempty)
  have independent {i j : Fin p} (hi : i ∈ chosen c) (hj : j ∈ chosen c) :
      ¬ (halfSixMotifGraph paths).Adj i j := by
    intro edge
    exact proper edge (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm)
  refine ⟨halfSixKeepRowsMask (chosen c),
    halfSixJointIncidenceCover_of_motif_independent_rows paths simple (chosen c)
      (fun {_ _} => independent), ?_⟩
  have keptMass : (∑ i, (erasePieceIncidences paths (halfSixKeepRowsMask (chosen c)) i).length) =
      mass c := by
    simp only [erasePieceIncidences_keepRows, mass]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : color i = c <;> simp [chosen, hi]
  rw [keptMass, ← conservation]
  calc
    (∑ d, mass d) ≤ ∑ _d : Fin l, mass c := sum_le_sum maxMass
    _ = l * mass c := by simp

/-- The finite set of row indices in an actual motif component. -/
noncomputable def halfSixMotifComponentRows {n p : ℕ} (paths : Fin p → List (Fin n))
    (g : (halfSixMotifGraph paths).ConnectedComponent) : Finset (Fin p) := by
  classical
  exact univ.filter (fun i => (halfSixMotifGraph paths).connectedComponentMk i = g)

/-- Bounded size of the canonical motif components supplies a row coloring
by indexing the rows independently inside each component. -/
theorem exists_halfSix_motif_coloring_of_component_size {n p l : ℕ}
    (paths : Fin p → List (Fin n))
    (bounded : ∀ g, (halfSixMotifComponentRows paths g).card ≤ l) :
    ∃ color : Fin p → Fin l,
      ∀ ⦃i j⦄, (halfSixMotifGraph paths).Adj i j → color i ≠ color j := by
  classical
  let G := halfSixMotifGraph paths
  let component (i : Fin p) := G.connectedComponentMk i
  let members (g : G.ConnectedComponent) := halfSixMotifComponentRows paths g
  have memberOf {i : Fin p} {g : G.ConnectedComponent} (eq : component i = g) : i ∈ members g := by
    simp [members, halfSixMotifComponentRows, component, G, eq]
  let index (g : G.ConnectedComponent) (i : members g) : Fin l :=
    Fin.castLE (bounded g) ((members g).equivFin i)
  let color (i : Fin p) : Fin l := index (component i) ⟨i, memberOf rfl⟩
  refine ⟨color, ?_⟩
  intro i j edge equal
  have sameComponent : component j = component i :=
    SimpleGraph.ConnectedComponent.sound edge.symm.reachable
  have colorIn {a : Fin p} {g : G.ConnectedComponent} (located : component a = g) :
      color a = index g ⟨a, memberOf located⟩ := by
    subst g
    rfl
  have sameIndex := (colorIn (a := i) rfl).symm.trans (equal.trans (colorIn sameComponent))
  have sameMember := (members (component i)).equivFin.injective
    (Fin.castLE_injective (bounded (component i)) sameIndex)
  exact edge.1 (congrArg Subtype.val sameMember)

/-- A bounded coloring of the actual motif graph gives an indexed
output-average half-six witness without support girth or a supplied local repair. -/
theorem regularization_list_output_average_half_six_of_motif_coloring {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (color : Fin p → Fin l) (layers : 0 < l)
    (proper : ∀ ⦃i j⦄, (halfSixMotifGraph paths).Adj i j → color i ≠ color j)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (392 * l) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨repair, cover, kept⟩ := exists_joint_cover_of_halfSix_motif_coloring paths simple color layers
    (fun {_ _} h => proper h)
  have loss := erasePieceIncidences_mass_add_loss simple univ repair
  have remaining : (∑ i, (paths i).length) - (pieceIncidences paths univ ∩ repair).card =
      ∑ i, (erasePieceIncidences paths repair i).length := by omega
  apply regularization_list_output_average_half_six_of_joint_incidence_cover (r := l)
    paths simple free hn hp dense long repair cover
  dsimp only
  rw [remaining]
  exact kept

/-- Every edge of a row reversal graph is an edge of the actual motif
graph, witnessed by its two reversed common vertices. -/
theorem le_halfSixMotifGraph_rowReversalPaths {I : Type*} [LinearOrder I] [Fintype I]
    (G : SimpleGraph I) {copies : ℕ} (enough : 2 ≤ copies) :
    G ≤ halfSixMotifGraph (rowReversalPaths G copies) := by
  intro i j edge
  obtain ⟨x, y, xy, yx⟩ := (rowReversalPaths_reverse_iff G enough i j).mpr edge
  exact ⟨edge.ne, Or.inl ⟨x, y, listBefore_ne xy, xy.1, yx.2.1, xy.2.1, yx.1⟩⟩

/-- Even all-cutoff half-bridge exclusion permits a complete motif graph
on arbitrarily many rows. A bounded coloring cannot be assumed in general. -/
theorem halfSix_motif_coloring_needs_arbitrarily_many_colors (p l : ℕ) :
    (∀ cutoff, HalfBridgeFree
      (Before (rowReversalPaths (⊤ : SimpleGraph (Fin p)) 2)) cutoff) ∧
    (∀ color : Fin p → Fin l,
      (∀ ⦃i j⦄, (halfSixMotifGraph (rowReversalPaths (⊤ : SimpleGraph (Fin p)) 2)).Adj i j →
        color i ≠ color j) → p ≤ l) := by
  refine ⟨rowReversalPaths_halfFree (⊤ : SimpleGraph (Fin p)) 2, ?_⟩
  intro color proper
  have edges := le_halfSixMotifGraph_rowReversalPaths (⊤ : SimpleGraph (Fin p)) (by decide : 2 ≤ 2)
  have injective : Function.Injective color := by
    intro i j equal
    by_contra different
    exact (proper (edges (show (⊤ : SimpleGraph (Fin p)).Adj i j from different))) equal
  simpa using Fintype.card_le_of_injective color injective

private theorem rowReversal_sublists_interval_safe {I : Type*} [LinearOrder I] [Fintype I]
    (G : SimpleGraph I) {w : ℕ} {kept : I → List (RowReversalVertex G w)}
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths G w i)) :
    HalfSixIntervalTrianglesSafe kept := by
  have noTriangle (c : DirectedRowTriangle kept) : False := by
    have lift {i x y} (step : Before kept i x y) :
        Before (rowReversalPaths G w) i x y :=
      listBefore_of_sublist (rowReversalPaths_simple G w i) (sub i) step
    exact rowReversalPaths_no_directed_three_cycle
      (c.distinctRows.ne (by decide : (0 : Fin 3) ≠ 1))
      (c.distinctRows.ne (by decide : (1 : Fin 3) ≠ 2))
      (c.distinctRows.ne (by decide : (0 : Fin 3) ≠ 2))
      (lift (c.step 0)) (lift (c.step 1)) (lift (c.step 2))
  exact ⟨fun _ pattern => (noTriangle (DirectedRowTriangle.ofTerminalPattern pattern)).elim,
    fun _ c _ _ => (noTriangle c).elim⟩

/-- Within-row deletions on two-copy reversal families attain the largest
mass compatible with unique intersections while also satisfying interval safety. -/
theorem rowReversalRepairPaths_halfSix_repair {I : Type*} [LinearOrder I] [Fintype I]
    (G : SimpleGraph I) [Fintype (RowReversalGroup G)] :
    (∀ i, (rowReversalRepairPaths G i).Sublist (rowReversalPaths G 2 i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ rowReversalRepairPaths G i →
        x ∈ rowReversalRepairPaths G j → y ∈ rowReversalRepairPaths G i →
        y ∈ rowReversalRepairPaths G j → x = y) ∧
      HalfSixIntervalTrianglesSafe (rowReversalRepairPaths G) ∧
      4 * (∑ i, (rowReversalRepairPaths G i).length) = 3 * (∑ i, (rowReversalPaths G 2 i).length) ∧
      (∀ kept : I → List (RowReversalVertex G 2),
        (∀ i, (kept i).Sublist (rowReversalPaths G 2 i)) →
        (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) →
        (∑ i, (kept i).length) ≤ ∑ i, (rowReversalRepairPaths G i).length) := by
  refine ⟨rowReversalRepairPaths_sublist G, ?_, ?_, rowReversalRepairPaths_mass G,
    fun kept sub unique => rowReversalRepairPaths_mass_optimal G kept sub
      (fun {_ _ _ _} different xi xj yi yj => unique different xi xj yi yj)⟩
  · exact fun {_ _ _ _} => rowReversalRepairPaths_unique_intersections
  · exact rowReversal_sublists_interval_safe G (rowReversalRepairPaths_sublist G)

open scoped Classical in
/-- For arbitrary block widths the pivot repair gives interval safety and
attains the largest mass of any sublist repair with unique intersections. -/
theorem rowReversalCutPaths_halfSix_repair {I : Type*} [LinearOrder I] [Fintype I]
    (G : SimpleGraph I) [Fintype (RowReversalGroup G)] {w : ℕ} (pivot : Fin w) :
    (∀ i, (rowReversalCutPaths G pivot i).Sublist (rowReversalPaths G w i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ rowReversalCutPaths G pivot i →
        x ∈ rowReversalCutPaths G pivot j → y ∈ rowReversalCutPaths G pivot i →
        y ∈ rowReversalCutPaths G pivot j → x = y) ∧
      HalfSixIntervalTrianglesSafe (rowReversalCutPaths G pivot) ∧
      (∑ i, (rowReversalCutPaths G pivot i).length) = Fintype.card (RowReversalGroup G) * (w + 1) ∧
      (∀ kept : I → List (RowReversalVertex G w),
        (∀ i, (kept i).Sublist (rowReversalPaths G w i)) →
        (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) →
        (∑ i, (kept i).length) ≤ ∑ i, (rowReversalCutPaths G pivot i).length) := by
  exact ⟨rowReversalCutPaths_sublist G pivot,
    fun {_ _ _ _} => rowReversalCutPaths_unique_intersections pivot,
    rowReversal_sublists_interval_safe G (rowReversalCutPaths_sublist G pivot),
    rowReversalCutPaths_mass G pivot,
    fun kept sub unique => rowReversalCutPaths_mass_optimal G pivot kept sub
      (fun {_ _ _ _} different xi xj yi yj => unique different xi xj yi yj)⟩

open scoped Classical in
/-- Regular reversal graphs admit a midpoint repair at the original
degree and length averages. The original vertex and row labels are kept. -/
theorem rowReversalCutPaths_middle_frozen_repair {I : Type*} [LinearOrder I] [Fintype I]
    (G : SimpleGraph I) {w d : ℕ} (positive : 0 < w)
    (regular : ∀ i, (univ.filter (G.Adj i)).card = d) :
    let n := Nat.card (RowReversalVertex G w)
    let p := Fintype.card I
    let M := ∑ i, (rowReversalPaths G w i).length
    let kept := rowReversalCutPaths G (⟨w / 2, by omega⟩ : Fin w)
    (∀ i, (kept i).Nodup) ∧ (∀ cutoff, HalfBridgeFree (Before kept) cutoff) ∧
      (∀ cutoff, BridgeFree (Before (rowReversalPaths G w)) cutoff → BridgeFree (Before kept) cutoff) ∧
      M ≤ 2 * (∑ i, (kept i).length) ∧ frozenListCaps n p M kept := by
  classical
  let pivot : Fin w := ⟨w / 2, by omega⟩
  let kept := rowReversalCutPaths G pivot
  have simple (i : I) : (rowReversalPaths G w i).Nodup := rowReversalPaths_simple G w i
  have sub (i : I) : (kept i).Sublist (rowReversalPaths G w i) :=
    rowReversalCutPaths_sublist G pivot i
  have retained (i : I) : (rowReversalPaths G w i).length ≤ 2 * (kept i).length :=
    rowReversalCutPaths_middle_row_retention G positive i
  have lengthExact (i : I) : (rowReversalPaths G w i).length = d * w := by
    rw [rowReversalPaths_length_degree, regular]
  have origMass : (∑ i, (rowReversalPaths G w i).length) = Fintype.card I * (d * w) := by
    simp [lengthExact]
  let lift {k} (b : Bridge (Before kept) k) : Bridge (Before (rowReversalPaths G w)) k :=
    b.mapPaths id Function.injective_id (fun i _ _ step =>
      listBefore_of_sublist (simple i) (sub i) step)
  refine ⟨fun i => (sub i).nodup (simple i), ?_, ?_, ?_, ?_⟩
  · intro cutoff k admissible b earlier
    exact (rowReversalPaths_halfFree G w cutoff) admissible (lift b) earlier
  · intro cutoff full k admissible
    exact ⟨fun b => (full admissible).false (lift b)⟩
  · change (∑ i, (rowReversalPaths G w i).length) ≤ 2 * ∑ i, (kept i).length
    rw [mul_sum]
    exact sum_le_sum fun i _ => retained i
  · change frozenListCaps (Nat.card (RowReversalVertex G w)) (Fintype.card I)
      (∑ i, (rowReversalPaths G w i).length) kept
    constructor
    · intro v
      have degree : (occurrences (fun i => (kept i).toFinset) v).card =
          1 + if (ofLex v).2 = pivot then 1 else 0 := by
        simpa [kept] using
          rowReversalCutPaths_occurrence_count G pivot (ofLex v).1 (ofLex v).2
      have one : (1 : ℝ) ≤ ((occurrences (fun i => (kept i).toFinset) v).card : ℝ) := by
        exact_mod_cast (show 1 ≤ (occurrences (fun i => (kept i).toFinset) v).card by omega)
      have two : ((occurrences (fun i => (kept i).toFinset) v).card : ℝ) ≤ 2 := by
        exact_mod_cast (show (occurrences (fun i => (kept i).toFinset) v).card ≤ 2 by
          rw [degree]
          split <;> decide)
      have : Nonempty (RowReversalVertex G w) := ⟨v⟩
      have nPos : 0 < (Nat.card (RowReversalVertex G w) : ℝ) := by
        exact_mod_cast (Nat.card_pos (α := RowReversalVertex G w))
      rw [rowReversalPaths_total_length, Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨(div_le_iff₀ (by positivity)).2 (by
          have h := mul_le_mul_of_nonneg_right one (by positivity :
            0 ≤ (Nat.card (RowReversalVertex G w) : ℝ))
          nlinarith),
        (le_div_iff₀ nPos).2 (by
          have h := mul_le_mul_of_nonneg_right two nPos.le
          nlinarith)⟩
    · intro i
      have : Nonempty I := ⟨i⟩
      have pPos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
      have lower : ((d * w : ℕ) : ℝ) ≤ 2 * ((kept i).length : ℝ) := by
        exact_mod_cast (lengthExact i ▸ retained i)
      have upper : ((kept i).length : ℝ) ≤ ((d * w : ℕ) : ℝ) := by
        exact_mod_cast (lengthExact i ▸ (sub i).length_le)
      rw [origMass, Nat.cast_mul]
      exact ⟨(div_le_iff₀ (by positivity)).2 (by
          have h := mul_le_mul_of_nonneg_left lower pPos.le
          nlinarith),
        (le_div_iff₀ pPos).2 (by
          have h := mul_le_mul_of_nonneg_right upper pPos.le
          nlinarith)⟩

end OnlineReachabilityPreservers
