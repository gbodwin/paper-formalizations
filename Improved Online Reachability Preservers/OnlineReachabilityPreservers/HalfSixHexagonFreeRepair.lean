import OnlineReachabilityPreservers.HalfSixJointIncidenceCover
import OnlineReachabilityPreservers.IncidenceGirthCleaning

/-!
Incidence coloring for half-six cleaning without incidence six-cycles.

The increasing-rectangle coloring follows Grósz, Methuku and Tompkins,
*On subgraphs of C₂ₖ-free graphs and a problem of Kühn and Osthus*, Section 2
(https://arxiv.org/abs/1708.05454).
-/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Exclusion of six-cycles in the bipartite incidence graph,
stated directly on three rows and three vertices. -/
def NoIncidenceHexagon {I V : Type*} (paths : I → List V) : Prop :=
  ∀ ⦃i j k x y z⦄, i ≠ j → j ≠ k → i ≠ k → x ≠ y → y ≠ z → x ≠ z →
    x ∈ paths i → x ∈ paths j → y ∈ paths j → y ∈ paths k →
    z ∈ paths k → z ∈ paths i → False

/-- The six distinct alternating incidence slots form a graph cycle,
and every graph cycle of length six gives such slots. -/
theorem noIncidenceHexagon_iff_no_six_cycle {I V : Type*} (paths : I → List V) :
    NoIncidenceHexagon paths ↔ ∀ (v : I ⊕ V) (w : (pathIncidenceGraph paths).Walk v v),
      w.IsCycle → w.length ≠ 6 := by
  classical
  constructor
  · intro noHexagon v w cycle length
    have anchored : ∃ i : I, Sum.inl i ∈ w.support := by
      cases v with
      | inl i => exact ⟨i, w.start_mem_support⟩
      | inr x =>
        have edge := w.adj_getVert_succ (show 0 < w.length by rw [length]; decide)
        rw [w.getVert_zero] at edge
        cases first : w.getVert 1 with
        | inl i => exact ⟨i, first ▸ w.getVert_mem_support 1⟩
        | inr y => rw [first] at edge; exact edge.elim
    obtain ⟨i, atI⟩ := anchored
    let walk := w.rotate (.inl i) atI
    have six : walk.length = 6 := by simpa [walk] using length
    have simple : walk.IsCycle := cycle.rotate atI
    have edge (t : ℕ) (fit : t < 6) := walk.adj_getVert_succ (six ▸ fit)
    have starts : walk.getVert 0 = Sum.inl i := walk.getVert_zero
    have ends : walk.getVert 6 = Sum.inl i := six ▸ walk.getVert_length
    have right {a : I} {b : I ⊕ V} (h : (pathIncidenceGraph paths).Adj (.inl a) b) :
        ∃ x : V, b = .inr x := by
      cases b with
      | inl _ => exact h.elim
      | inr x => exact ⟨x, rfl⟩
    have left {a : V} {b : I ⊕ V} (h : (pathIncidenceGraph paths).Adj (.inr a) b) :
        ∃ j : I, b = .inl j := by
      cases b with
      | inl j => exact ⟨j, rfl⟩
      | inr _ => exact h.elim
    obtain ⟨x, atX⟩ := right (starts ▸ edge 0 (by decide))
    obtain ⟨j, atJ⟩ := left (atX ▸ edge 1 (by decide))
    obtain ⟨y, atY⟩ := right (atJ ▸ edge 2 (by decide))
    obtain ⟨k, atK⟩ := left (atY ▸ edge 3 (by decide))
    obtain ⟨z, atZ⟩ := right (atK ▸ edge 4 (by decide))
    have distinct {s t : ℕ} (hs : s < 6) (ht : t < 6) (hne : s ≠ t) :
        walk.getVert s ≠ walk.getVert t :=
      fun eq => hne (simple.getVert_injOn'
        (show s ≤ walk.length - 1 by omega) (show t ≤ walk.length - 1 by omega) eq)
    refine @noHexagon i j k x y z ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro equal
      apply distinct (s := 0) (t := 2) (by decide) (by decide) (by decide)
      rw [starts, atJ, equal]
    · intro equal
      apply distinct (s := 2) (t := 4) (by decide) (by decide) (by decide)
      rw [atJ, atK, equal]
    · intro equal
      apply distinct (s := 0) (t := 4) (by decide) (by decide) (by decide)
      rw [starts, atK, equal]
    · intro equal
      apply distinct (s := 1) (t := 3) (by decide) (by decide) (by decide)
      rw [atX, atY, equal]
    · intro equal
      apply distinct (s := 3) (t := 5) (by decide) (by decide) (by decide)
      rw [atY, atZ, equal]
    · intro equal
      apply distinct (s := 1) (t := 5) (by decide) (by decide) (by decide)
      rw [atX, atZ, equal]
    · change (pathIncidenceGraph paths).Adj (.inl i) (.inr x)
      rw [← starts, ← atX]
      exact edge 0 (by decide)
    · change (pathIncidenceGraph paths).Adj (.inr x) (.inl j)
      rw [← atX, ← atJ]
      exact edge 1 (by decide)
    · change (pathIncidenceGraph paths).Adj (.inl j) (.inr y)
      rw [← atJ, ← atY]
      exact edge 2 (by decide)
    · change (pathIncidenceGraph paths).Adj (.inr y) (.inl k)
      rw [← atY, ← atK]
      exact edge 3 (by decide)
    · change (pathIncidenceGraph paths).Adj (.inl k) (.inr z)
      rw [← atK, ← atZ]
      exact edge 4 (by decide)
    · change (pathIncidenceGraph paths).Adj (.inr z) (.inl i)
      simpa only [atZ, ends] using edge 5 (by decide)
  · intro noCycle i j k x y z ij jk ik xy yz xz xi xj yj yk zk zi
    have rowEdge {a : I} {b : V} (h : b ∈ paths a) :
        (pathIncidenceGraph paths).Adj (.inl a) (.inr b) := h
    let walk : (pathIncidenceGraph paths).Walk (.inl i) (.inl i) :=
      .cons (rowEdge xi) (.cons (rowEdge xj).symm (.cons (rowEdge yj)
        (.cons (rowEdge yk).symm (.cons (rowEdge zk) (.cons (rowEdge zi).symm .nil)))))
    have cycle : walk.IsCycle := by
      apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · rw [SimpleGraph.Walk.isPath_def]
        change [Sum.inr x, Sum.inl j, Sum.inr y, Sum.inl k, Sum.inr z, Sum.inl i].Nodup
        simp [List.nodup_cons, ij.symm, jk, ik.symm, xy, yz, xz]
      · change 3 ≤ 6
        decide
    exact noCycle (.inl i) walk cycle rfl

private def increasingRectangleDiagonal {I V : Type*} [LT I] [LT V]
    (paths : I → List V) (a b : I × V) : Prop :=
  a.1 < b.1 ∧ a.2 < b.2 ∧ a.2 ∈ paths a.1 ∧ b.2 ∈ paths a.1 ∧
    a.2 ∈ paths b.1 ∧ b.2 ∈ paths b.1

private theorem increasingRectangleDiagonal_no_chain {I V : Type*} [LinearOrder I] [LinearOrder V]
    {paths : I → List V} (noHexagon : NoIncidenceHexagon paths) {a b c : I × V}
    (first : increasingRectangleDiagonal paths a b)
    (second : increasingRectangleDiagonal paths b c) : False := by
  obtain ⟨ab, xy, atAX, atAY, atBX, _⟩ := first
  obtain ⟨bc, yz, _, atBZ, atCY, atCZ⟩ := second
  exact noHexagon ab.ne bc.ne (ab.trans bc).ne (xy.trans yz).ne yz.ne' xy.ne
    atAX atBX atBZ atCZ atCY atAY

private theorem NoIncidenceHexagon.no_three_bridge {I V : Type*} [DecidableEq V]
    {paths : I → List V} (noHexagon : NoIncidenceHexagon paths)
    (bridge : Bridge (Before paths) 1) : False := by
  exact noHexagon (bridge.distinctArcs.ne (by decide : (0 : Fin 2) ≠ 1))
    (bridge.river_ne_arc 1).symm (bridge.river_ne_arc 0).symm
    (bridge.distinctVertices.ne (by decide : (1 : Fin 3) ≠ 2))
    (bridge.distinctVertices.ne (by decide : (2 : Fin 3) ≠ 0))
    (bridge.distinctVertices.ne (by decide : (1 : Fin 3) ≠ 0))
    (bridge.arcStep 0).2.1 (bridge.arcStep 1).1 (bridge.arcStep 1).2.1
    bridge.riverStep.2.1 bridge.riverStep.1 (bridge.arcStep 0).1

/-- Layer the incidences by whether they have an increasing rectangle
predecessor. Two consecutive predecessors would give a six-cycle. Thus the
heavier layer keeps half the mass and has unique row intersections. -/
theorem exists_joint_cover_of_no_incidence_hexagon {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (noHexagon : NoIncidenceHexagon paths) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (paths i).length) ≤ 2 * (∑ i, (erasePieceIncidences paths repair i).length) := by
  classical
  let color (a : Fin p × Fin n) : Fin 2 :=
    if ∃ b, increasingRectangleDiagonal paths b a then 1 else 0
  have separates {a b} (step : increasingRectangleDiagonal paths a b) : color a ≠ color b := by
    have noPred : ¬ ∃ c, increasingRectangleDiagonal paths c a := by
      rintro ⟨c, earlier⟩
      exact increasingRectangleDiagonal_no_chain noHexagon earlier step
    have hasPred : ∃ c, increasingRectangleDiagonal paths c b := ⟨a, step⟩
    simp only [color, ite_eq_right noPred, ite_eq_left hasPred]
    decide
  let mask (c : Fin 2) := univ.filter (fun a => color a ≠ c)
  let kept (c : Fin 2) := erasePieceIncidences paths (mask c)
  have present (c : Fin 2) {i x} :
      x ∈ kept c i ↔ x ∈ paths i ∧ color (i, x) = c := by
    simp [kept, mask, mem_erasePieceIncidences]
  have sub (c : Fin 2) (i : Fin p) : (kept c i).Sublist (paths i) :=
    erasePieceIncidences_sublist paths (mask c) i
  have cover (c : Fin 2) : HalfSixJointIncidenceCover paths (mask c) := by
    have impossible {i j x y} (earlier : i < j) (smaller : x < y)
        (xi : x ∈ kept c i) (xj : x ∈ kept c j) (yi : y ∈ kept c i) (yj : y ∈ kept c j) : False :=
      separates ⟨earlier, smaller, ((present c).mp xi).1, ((present c).mp yi).1,
        ((present c).mp xj).1, ((present c).mp yj).1⟩
        (((present c).mp xi).2.trans ((present c).mp yj).2.symm)
    have noBridge (b : Bridge (Before (kept c)) 1) : False :=
      noHexagon.no_three_bridge (b.mapPaths id Function.injective_id
        (fun i _ _ step => listBefore_of_sublist (simple i) (sub c i) step))
    apply (halfSixJointIncidenceCover_iff_erased_properties paths simple _).mpr
    refine ⟨?_, ⟨fun _ pattern => (noBridge pattern.triangle).elim, fun b _ _ _ => (noBridge b).elim⟩⟩
    intro i j x y ij xi xj yi yj
    by_contra xy
    rcases lt_or_gt_of_ne ij with first | second <;> rcases lt_or_gt_of_ne xy with third | fourth
    · exact impossible first third xi xj yi yj
    · exact impossible first fourth yi yj xi xj
    · exact impossible second third xj xi yj yi
    · exact impossible second fourth yj yi xj xi
  let mass (c : Fin 2) := ∑ i, (kept c i).length
  have perRow (i : Fin p) : (∑ c, (kept c i).length) = (paths i).length := by
    have rowPoints (c : Fin 2) : (kept c i).toFinset =
        (paths i).toFinset.filter (fun v => color (i, v) = c) := by
      ext v
      simp only [List.mem_toFinset, mem_filter]
      exact present c
    have nodup (c : Fin 2) := (sub c i).nodup (simple i)
    simp_rw [← List.toFinset_card_of_nodup (nodup _), rowPoints]
    rw [sum_card_fiberwise_eq_card_filter]
    simp [List.toFinset_card_of_nodup (simple i)]
  have conservation : (∑ c, mass c) = ∑ i, (paths i).length := by
    change (∑ c, ∑ i, (kept c i).length) = _
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => perRow i)
  obtain ⟨c, _, maxMass⟩ := exists_max_image univ mass
    (show (univ : Finset (Fin 2)).Nonempty from ⟨0, mem_univ _⟩)
  refine ⟨mask c, cover c, ?_⟩
  change (∑ i, (paths i).length) ≤ 2 * mass c
  rw [← conservation]
  calc
    (∑ d, mass d) ≤ ∑ _d : Fin 2, mass c := sum_le_sum maxMass
    _ = 2 * mass c := by simp

/-- For half-six-free rows with no incidence six-cycle, the two-layer
repair gives the indexed output-average cleaner at loss factor 784. -/
theorem regularization_list_output_average_half_six_of_no_incidence_hexagon {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (noHexagon : NoIncidenceHexagon paths)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 784 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨repair, cover, keep⟩ := exists_joint_cover_of_no_incidence_hexagon paths simple noHexagon
  have loss := erasePieceIncidences_mass_add_loss simple univ repair
  have remaining : (∑ i, (paths i).length) - (pieceIncidences paths univ ∩ repair).card =
      ∑ i, (erasePieceIncidences paths repair i).length := by omega
  apply regularization_list_output_average_half_six_of_joint_incidence_cover (r := 2)
    paths simple free hn hp dense long repair cover
  dsimp only
  rw [remaining]
  exact keep

/-- Distinct nonempty input gives distinct nonempty output with the same
six-cycle exclusion hypothesis and loss factor 14112. -/
theorem regularization_literal_output_average_half_six_of_no_incidence_hexagon {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (noHexagon : NoIncidenceHexagon paths)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 14112 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, allowed, retained, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := true) (retention := 784) paths distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense (fun long =>
        regularization_list_output_average_half_six_of_no_incidence_hexagon paths
          (fun i => (valid i).2) noHexagon free hn hp dense long)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩,
    allowed, retained, upper, caps⟩

/-- Two opposite lists give the four-cycle allowed by this hypothesis. -/
theorem exists_noIncidenceHexagon_with_rectangle :
    ∃ paths : Fin 2 → List (Fin 2), (∀ i, (paths i).Nodup) ∧ NoIncidenceHexagon paths ∧
      (commonVertexPairRectangles paths).Nonempty := by
  let paths : Fin 2 → List (Fin 2) := ![[0,1], [1,0]]
  refine ⟨paths, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j k ij jk ik
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  · have inBoth (i : Fin 2) : 0 ∈ paths i ∧ 1 ∈ paths i := by
      fin_cases i <;> decide
    exact ⟨_, commonVertexPairRectangle_mem (by decide : (0 : Fin 2) ≠ 1)
      (by decide : (0 : Fin 2) ≠ 1) (inBoth 0).1 (inBoth 0).2 (inBoth 1).1 (inBoth 1).2⟩

end OnlineReachabilityPreservers
