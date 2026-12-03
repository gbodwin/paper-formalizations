import OnlineReachabilityPreservers.HalfSixHexagonBlocks

/-! A single incidence cover for mixed rectangles and triangle intervals. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A deletion meets each union of two original rectangles that share
one incidence and have different row pairs and different vertex pairs. -/
def HitsMixedRectangleUnions {n p : ℕ} (paths : Fin p → List (Fin n))
    (deleted : Finset (Fin p × Fin n)) : Prop :=
  ∀ ⦃i j k x y z⦄, i ≠ j → i ≠ k → j ≠ k → x ≠ y → x ≠ z → y ≠ z →
    x ∈ paths i → x ∈ paths j → x ∈ paths k →
    y ∈ paths i → y ∈ paths j → z ∈ paths i → z ∈ paths k →
    (((commonVertexPairRectangle i j x y) ∪ (commonVertexPairRectangle i k x z)) ∩ deleted).Nonempty

private theorem rectangle_retained_not_deleted {n p : ℕ}
    {paths : Fin p → List (Fin n)} {deleted : Finset (Fin p × Fin n)}
    {i j : Fin p} {x y : Fin n}
    (xi : x ∈ erasePieceIncidences paths deleted i) (xj : x ∈ erasePieceIncidences paths deleted j)
    (yi : y ∈ erasePieceIncidences paths deleted i) (yj : y ∈ erasePieceIncidences paths deleted j)
    {a : Fin p × Fin n} (inside : a ∈ commonVertexPairRectangle i j x y) : a ∉ deleted := by
  obtain ⟨row, col⟩ := a
  obtain ⟨rows, cols⟩ := mem_product.mp inside
  simp only [mem_insert, mem_singleton] at rows cols
  rcases rows with rfl | rfl <;> rcases cols with rfl | rfl
  · exact (mem_erasePieceIncidences.mp xi).2
  · exact (mem_erasePieceIncidences.mp yi).2
  · exact (mem_erasePieceIncidences.mp xj).2
  · exact (mem_erasePieceIncidences.mp yj).2

/-- The closed-block condition after a deletion is precisely that
every mixed rectangle union has lost at least one of its incidences. -/
theorem hitsMixedRectangleUnions_iff_closed_blocks_after_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (deleted : Finset (Fin p × Fin n)) :
    HitsMixedRectangleUnions paths deleted ↔
      IncidenceRectangleBlockCover (erasePieceIncidences paths deleted) := by
  rw [incidenceRectangleBlockCover_iff_aligned]
  constructor
  · intro hits i x xi j k y z ij ik xy xz xj xk yi yj zi zk
    by_contra! different
    let hit := hits ij ik different.1 xy xz different.2
      (mem_erasePieceIncidences.mp xi).1 (mem_erasePieceIncidences.mp xj).1
      (mem_erasePieceIncidences.mp xk).1 (mem_erasePieceIncidences.mp yi).1
      (mem_erasePieceIncidences.mp yj).1 (mem_erasePieceIncidences.mp zi).1
      (mem_erasePieceIncidences.mp zk).1
    obtain ⟨a, ha⟩ := hit
    obtain ⟨inside, gone⟩ := mem_inter.mp ha
    rcases mem_union.mp inside with left | right
    · exact rectangle_retained_not_deleted xi xj yi yj left gone
    · exact rectangle_retained_not_deleted xi xk zi zk right gone
  · intro aligned i j k x y z ij ik jk xy xz yz xi xj xk yi yj zi zk
    by_contra notHit
    let cells :=
      commonVertexPairRectangle i j x y ∪ commonVertexPairRectangle i k x z
    have survives {r : Fin p} {v : Fin n} (inside : (r,v) ∈ cells) (on : v ∈ paths r) :
        v ∈ erasePieceIncidences paths deleted r :=
      mem_erasePieceIncidences.mpr ⟨on, fun removed => notHit ⟨_, mem_inter.mpr ⟨inside, removed⟩⟩⟩
    have left {r : Fin p} {v : Fin n} (onRow : r ∈ ({i,j} : Finset (Fin p)))
        (onCol : v ∈ ({x,y} : Finset (Fin n))) : (r,v) ∈ cells :=
      mem_union_left _ (mem_product.mpr ⟨onRow, onCol⟩)
    have right {r : Fin p} {v : Fin n} (onRow : r ∈ ({i,k} : Finset (Fin p)))
        (onCol : v ∈ ({x,z} : Finset (Fin n))) : (r,v) ∈ cells :=
      mem_union_right _ (mem_product.mpr ⟨onRow, onCol⟩)
    have either := aligned (survives (left (by simp) (by simp)) xi) ij ik xy xz
      (survives (left (by simp) (by simp)) xj) (survives (right (by simp) (by simp)) xk)
      (survives (left (by simp) (by simp)) yi) (survives (left (by simp) (by simp)) yj)
      (survives (right (by simp) (by simp)) zi) (survives (right (by simp) (by simp)) zk)
    exact either.elim jk yz

/-- One mask can resolve mixed rectangle unions and both triangle
interval obstructions before the optimal closed-block repair. -/
theorem exists_interval_safe_repair_of_mixed_rectangle_and_triangle_cover {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (deleted : Finset (Fin p × Fin n)) (mixed : HitsMixedRectangleUnions paths deleted)
    (interval : HalfSixIntervalTriangleIncidenceCover paths deleted)
    (charge : (∑ i, (paths i).length) ≤
      r * ((∑ i, (paths i).length) - (pieceIncidences paths univ ∩ deleted).card)) :
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      HalfSixIntervalTrianglesSafe kept ∧
      (∑ i, (paths i).length) ≤ (2 * r) * (∑ i, (kept i).length) := by
  let aligned := erasePieceIncidences paths deleted
  have alignedSub (i) : (aligned i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have alignedSimple (i) := (alignedSub i).nodup (simple i)
  have cover := (hitsMixedRectangleUnions_iff_closed_blocks_after_erasure paths deleted).mp mixed
  have safe := (halfSixIntervalTriangleIncidenceCover_iff_erase paths simple deleted).mp interval
  obtain ⟨kept, sub, unique, keptSafe, retain⟩ :=
    exists_interval_safe_repair_of_closed_blocks aligned alignedSimple cover safe
  have accounting := erasePieceIncidences_mass_add_loss simple univ deleted
  have remainder :
      (∑ i, (paths i).length) - (pieceIncidences paths univ ∩ deleted).card =
        ∑ i, (aligned i).length := by
    change (∑ i, (aligned i).length) + (pieceIncidences paths univ ∩ deleted).card = _ at accounting
    omega
  refine ⟨kept, fun i => (sub i).trans (alignedSub i), @unique, keptSafe, ?_⟩
  rw [remainder] at charge
  exact charge.trans (by
    calc
      _ ≤ r * (2 * (∑ i, (kept i).length)) := Nat.mul_le_mul_left _ retain
      _ = _ := by ac_rfl)

/-- An actual incidence mask meeting the mixed rectangles and the
interval obstructions gives an indexed half-six witness at loss
factor 784r when r times the remaining mass reaches the original mass. -/
theorem regularization_list_output_average_half_six_of_mixed_rectangle_and_triangle_cover
    {n p r : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (deleted : Finset (Fin p × Fin n)) (mixed : HitsMixedRectangleUnions paths deleted)
    (interval : HalfSixIntervalTriangleIncidenceCover paths deleted)
    (charge : (∑ i, (paths i).length) ≤
      r * ((∑ i, (paths i).length) - (pieceIncidences paths univ ∩ deleted).card))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (784 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨kept, sub, unique, safe, retained⟩ :=
    exists_interval_safe_repair_of_mixed_rectangle_and_triangle_cover paths simple
      deleted mixed interval charge
  simpa only [← Nat.mul_assoc] using
    regularization_list_output_average_half_six_of_triangle_interval_repair
      paths kept simple free sub (fun {i j x y} => @unique i j x y) safe hn hp dense long retained

/-- The same charged mask gives distinct nonempty output for distinct
nonempty input at loss factor 14112r. -/
theorem regularization_literal_output_average_half_six_of_mixed_rectangle_and_triangle_cover
    {n p r : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (deleted : Finset (Fin p × Fin n)) (mixed : HitsMixedRectangleUnions paths deleted)
    (interval : HalfSixIntervalTriangleIncidenceCover paths deleted)
    (charge : (∑ i, (paths i).length) ≤
      r * ((∑ i, (paths i).length) - (pieceIncidences paths univ ∩ deleted).card))
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (14112 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨kept, sub, unique, safe, retained⟩ :=
    exists_interval_safe_repair_of_mixed_rectangle_and_triangle_cover paths (fun i => (valid i).2)
      deleted mixed interval charge
  simpa only [← Nat.mul_assoc] using
    regularization_literal_output_average_half_six_of_triangle_interval_repair
      paths kept distinct valid free sub (fun {i j x y} => @unique i j x y) safe hn hp dense retained

private def jointRectangleIntervalRows : Fin 6 → List (Fin 5) :=
  ![[4, 2], [0, 2], [0, 1], [1, 2, 0], [2, 3], [3, 4]]

private def jointRectangleIntervalDeleted : Finset (Fin 6 × Fin 5) := {(1, 2)}

private def jointRectangleIntervalKept : Fin 6 → List (Fin 5) :=
  ![[4, 2], [0], [0, 1], [1, 2, 0], [2, 3], [3, 4]]

private instance (i : Fin 6) (u v : Fin 5) : Decidable (Before jointRectangleIntervalRows i u v) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private instance (i : Fin 6) (u v : Fin 5) : Decidable (Before jointRectangleIntervalKept i u v) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem jointRectangleIntervalRows_halfFree (cutoff : ℕ) :
    HalfBridgeFree (Before jointRectangleIntervalRows) cutoff := by
  have shape : ∀ (r a : Fin 6) (x y z : Fin 5), a < r →
      Before jointRectangleIntervalRows r x z → Before jointRectangleIntervalRows a y z →
      (r = 1 ∧ a = 0 ∧ x = 0 ∧ y = 4 ∧ z = 2) ∨ (r = 3 ∧ x = 1) := by
    decide +kernel
  have prefixStep : ∀ (i : Fin 6) (u v : Fin 5), (u = 0 ∨ u = 1) → v ≠ 2 →
      Before jointRectangleIntervalRows i u v → v = 0 ∨ v = 1 := by decide +kernel
  have fromOne : ∀ (i : Fin 6) (v : Fin 5), Before jointRectangleIntervalRows i 1 v → i = 3 := by
    decide +kernel
  intro k _ b earlier
  have last := b.arcStep (Fin.last k)
  rw [Fin.succ_last] at last
  rcases shape _ _ _ _ _ earlier b.riverStep last with
    ⟨_, _, source, penultimate, terminal⟩ | ⟨river, source⟩
  · have withinPrefix : ∀ i : Fin (k+1), b.vertex i.castSucc = 0 ∨ b.vertex i.castSucc = 1 := by
      intro i
      induction i using Fin.induction with
      | zero => exact Or.inl source
      | succ i ih =>
        have away : b.vertex i.succ.castSucc ≠ 2 := by
          intro same
          have equal := b.distinctVertices (same.trans terminal.symm)
          have values := congrArg Fin.val equal
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at values
          have fit := i.isLt
          omega
        have step : Before jointRectangleIntervalRows (b.arc i.castSucc)
            (b.vertex i.castSucc.castSucc) (b.vertex i.succ.castSucc) := by
          simpa only [Fin.succ_castSucc] using b.arcStep i.castSucc
        exact prefixStep _ _ _ ih away step
    have impossible := withinPrefix (Fin.last k)
    rw [penultimate] at impossible
    exact (by decide : ¬ ((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1)) impossible
  · have first := b.arcStep 0
    change Before jointRectangleIntervalRows (b.arc 0) (b.vertex 0) (b.vertex 1) at first
    rw [source] at first
    exact b.river_ne_arc 0 (river.trans (fromOne _ _ first).symm)

private theorem jointRectangleIntervalKept_fullFree (cutoff : ℕ) :
    BridgeFree (Before jointRectangleIntervalKept) cutoff := by
  have outgoing : ∀ (i j : Fin 6) (x y z : Fin 5), (i = 0 ∨ i = 3) → x ≠ 2 →
      Before jointRectangleIntervalKept i x y → Before jointRectangleIntervalKept j x z →
      i = j := by decide +kernel
  have incoming : ∀ (i j : Fin 6) (x y z : Fin 5), (i ≠ 0 ∧ i ≠ 3) ∨ x = 2 →
      Before jointRectangleIntervalKept i x y → Before jointRectangleIntervalKept j z y →
      i = j := by decide +kernel
  intro k _
  refine ⟨fun b => ?_⟩
  by_cases side : (b.river = 0 ∨ b.river = 3) ∧ b.vertex 0 ≠ 2
  · exact b.river_ne_arc 0 (outgoing _ _ _ _ _ side.1 side.2 b.riverStep (b.arcStep 0))
  · have side' : (b.river ≠ 0 ∧ b.river ≠ 3) ∨ b.vertex 0 = 2 := by
      simpa only [not_and_or, not_or, not_not] using side
    have last := b.arcStep (Fin.last k)
    rw [Fin.succ_last] at last
    exact b.river_ne_arc (Fin.last k) (incoming _ _ _ _ _ side' b.riverStep last)

private theorem jointRectangleIntervalKept_cover : IncidenceRectangleBlockCover jointRectangleIntervalKept := by
  have only : ∀ (i j : Fin 6), i ≠ j → ¬ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) →
      ((jointRectangleIntervalKept i).toFinset ∩ (jointRectangleIntervalKept j).toFinset).card ≤ 1 := by
    decide +kernel
  have pair {i j : Fin 6} {x y : Fin 5} (ij : i ≠ j) (xy : x ≠ y)
      (xi : x ∈ jointRectangleIntervalKept i) (xj : x ∈ jointRectangleIntervalKept j)
      (yi : y ∈ jointRectangleIntervalKept i) (yj : y ∈ jointRectangleIntervalKept j) :
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
    by_contra notPair
    exact xy (card_le_one_iff.mp (only i j ij notPair)
      (mem_inter.mpr ⟨List.mem_toFinset.mpr xi, List.mem_toFinset.mpr xj⟩)
      (mem_inter.mpr ⟨List.mem_toFinset.mpr yi, List.mem_toFinset.mpr yj⟩))
  apply IncidenceRectanglesAligned.rectangleBlockCover
  intro i x xi j k y z ij ik xy xz xj xk yi yj zi zk
  have first := pair ij xy xi xj yi yj
  have second := pair ik xz xi xk zi zk
  apply Or.inl
  rcases first with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

private theorem jointRectangleInterval_erased :
    erasePieceIncidences jointRectangleIntervalRows jointRectangleIntervalDeleted = jointRectangleIntervalKept := by
  classical
  funext i
  fin_cases i <;>
    simp [erasePieceIncidences, jointRectangleIntervalRows, jointRectangleIntervalDeleted, jointRectangleIntervalKept]

private def jointRectangleIntervalPattern : HalfSixTerminalPattern jointRectangleIntervalRows 2 where
  triangle := threeListBridge (a := 2) (b := 3) (r := 1) (x := 0) (y := 1) (z := 2)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  terminal := rfl
  cycle := ![4, 5, 0]
  distinctCycleRows := by decide +kernel
  river_ne_cycle := by decide +kernel
  arc_ne_cycle i j := by fin_cases i <;> fin_cases j <;> decide
  firstCorner := 3
  secondCorner := 4
  outStep := by decide
  middleStep := by decide
  inStep := by decide
  earlier := by decide

private theorem jointRectangleIntervalRows_full_cover_cost (deleted : Finset (Fin 6 × Fin 5))
    (cover : HalfSixJointIncidenceCover jointRectangleIntervalRows deleted) :
    2 ≤ (pieceIncidences jointRectangleIntervalRows univ ∩ deleted).card := by
  let removed := pieceIncidences jointRectangleIntervalRows univ ∩ deleted
  by_contra! tooSmall
  change removed.card < 2 at tooSmall
  have small : removed.card ≤ 1 := by omega
  let left := commonVertexPairRectangle (3 : Fin 6) 1 (0 : Fin 5) 2
  let right := commonVertexPairRectangle (3 : Fin 6) 2 (0 : Fin 5) 1
  have leftOn : left ∈ commonVertexPairRectangles jointRectangleIntervalRows :=
    commonVertexPairRectangle_mem (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have rightOn : right ∈ commonVertexPairRectangles jointRectangleIntervalRows :=
    commonVertexPairRectangle_mem (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨a, aHit⟩ := cover.1 _ leftOn
  obtain ⟨b, bHit⟩ := cover.1 _ rightOn
  have aRemoved : a ∈ removed := mem_inter.mpr
    ⟨commonVertexPairRectangles_support _ _ leftOn (mem_inter.mp aHit).1, (mem_inter.mp aHit).2⟩
  have bRemoved : b ∈ removed := mem_inter.mpr
    ⟨commonVertexPairRectangles_support _ _ rightOn (mem_inter.mp bHit).1, (mem_inter.mp bHit).2⟩
  have equal := card_le_one_iff.mp small aRemoved bRemoved
  have both : a ∈ left ∩ right := mem_inter.mpr ⟨(mem_inter.mp aHit).1, equal.symm ▸ (mem_inter.mp bHit).1⟩
  have shared : left ∩ right = {(3, 0)} := by decide +kernel
  rw [shared, mem_singleton] at both
  have centerRemoved : (3, 0) ∈ removed := both ▸ aRemoved
  have step {i x y} (on : Before jointRectangleIntervalRows i x y)
      (hx : (i, x) ≠ (3, 0)) (hy : (i, y) ≠ (3, 0)) :
      (i, x) ∉ deleted ∧ (i, y) ∉ deleted := by
    have outside {z} (present : z ∈ jointRectangleIntervalRows i) (other : (i, z) ≠ (3, 0)) :
        (i, z) ∉ deleted := by
      intro gone
      refine other (card_le_one_iff.mp small ?_ centerRemoved)
      exact mem_inter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _, present⟩, gone⟩
    exact ⟨outside on.1 hx, outside on.2.1 hy⟩
  let pattern := jointRectangleIntervalPattern
  have bridgeSurvives : pattern.triangle.AvoidsDeletedIncidences deleted := by
    refine ⟨step pattern.triangle.riverStep (by decide +kernel) (by decide +kernel), ?_⟩
    intro i
    fin_cases i
    · exact step (pattern.triangle.arcStep 0) (by decide +kernel) (by decide +kernel)
    · exact step (pattern.triangle.arcStep 1) (by decide +kernel) (by decide +kernel)
  let cycle := DirectedRowTriangle.ofTerminalPattern pattern
  have cycleSurvives : cycle.AvoidsDeletedIncidences deleted := by
    intro i
    fin_cases i
    · exact step (cycle.step 0) (by decide +kernel) (by decide +kernel)
    · exact step (cycle.step 1) (by decide +kernel) (by decide +kernel)
    · exact step (cycle.step 2) (by decide +kernel) (by decide +kernel)
  exact cover.2.1 2 pattern (by decide +kernel) ⟨bridgeSurvives, cycleSurvives⟩

/-- A single noncentral erasure resolves a mixed rectangle pair and a
backward terminal interval in the same half-bridge-free family. Hitting
all original rectangles and both interval tests requires at least two
occupied incidences in this example. -/
theorem exists_half_free_joint_mixed_rectangle_and_interval_cover :
    ∃ paths : Fin 6 → List (Fin 5), ∃ deleted : Finset (Fin 6 × Fin 5),
      (∀ i, (paths i).Nodup) ∧ (∀ cutoff, HalfBridgeFree (Before paths) cutoff) ∧
      ¬ IncidenceRectangleBlockCover paths ∧ ¬ HalfSixIntervalTrianglesSafe paths ∧
      (∑ i, (paths i).length) = 13 ∧ (pieceIncidences paths univ ∩ deleted).card = 1 ∧
      HitsMixedRectangleUnions paths deleted ∧ HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      (commonVertexPairRectangles (erasePieceIncidences paths deleted)).Nonempty ∧
      (∀ other, HalfSixJointIncidenceCover paths other →
        2 ≤ (pieceIncidences paths univ ∩ other).card) := by
  have simple : ∀ i, (jointRectangleIntervalRows i).Nodup := by decide +kernel
  refine ⟨jointRectangleIntervalRows, jointRectangleIntervalDeleted, simple,
    jointRectangleIntervalRows_halfFree, ?_, ?_, by decide +kernel, ?_, ?_, ?_, ?_,
    jointRectangleIntervalRows_full_cover_cost⟩
  · intro cover
    have aligned := cover.rectanglesAligned (i := 3) (x := 0) (by decide)
    exact (by decide : ¬ ((1 : Fin 6) = 2 ∨ (2 : Fin 5) = 1))
      (@aligned 1 2 2 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro safe
    have order := safe.1 2 jointRectangleIntervalPattern
    change (4 : Fin 6) ≤ 0 at order
    exact (by decide : ¬ (4 : Fin 6) ≤ 0) order
  · have subset : jointRectangleIntervalDeleted ⊆ pieceIncidences jointRectangleIntervalRows univ := by
      intro a on
      have equal : a = (1, 2) := mem_singleton.mp on
      subst a
      exact mem_pieceIncidences.mpr ⟨mem_univ _, by decide⟩
    rw [inter_eq_right.mpr subset]
    rfl
  · apply (hitsMixedRectangleUnions_iff_closed_blocks_after_erasure _ _).mpr
    rw [jointRectangleInterval_erased]
    exact jointRectangleIntervalKept_cover
  · apply (halfSixIntervalTriangleIncidenceCover_iff_erase _ simple _).mpr
    rw [jointRectangleInterval_erased]
    have full := jointRectangleIntervalKept_fullFree 3 (k := 1) (by decide)
    exact ⟨fun _ pattern => (full.false pattern.triangle).elim, fun b _ _ _ => full.false b⟩
  · rw [jointRectangleInterval_erased]
    exact ⟨_, commonVertexPairRectangle_mem (i := 2) (j := 3) (x := 0) (y := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end OnlineReachabilityPreservers
