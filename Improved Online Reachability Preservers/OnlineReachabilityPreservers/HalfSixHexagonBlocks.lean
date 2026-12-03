import OnlineReachabilityPreservers.HalfSixComparisonTriangles
import OnlineReachabilityPreservers.HalfSixHexagonFreeRepair
import OnlineReachabilityPreservers.HighGirthRankedCoverOptimization

/-! Closed incidence rectangles and balanced optimal deletion. -/

namespace OnlineReachabilityPreservers

open Finset

/-- At the indicated corner, two rectangles must share their row pair
or their vertex pair. The corner membership is supplied separately. -/
def IncidenceRectanglesAlignedAt {I V : Type*} (paths : I → List V) (i : I) (x : V) : Prop :=
  ∀ ⦃j k y z⦄, i ≠ j → i ≠ k → x ≠ y → x ≠ z →
    x ∈ paths j → x ∈ paths k → y ∈ paths i → y ∈ paths j → z ∈ paths i → z ∈ paths k →
    j = k ∨ y = z

/-- Two rectangles sharing an incidence share their row pair or vertex pair. -/
def IncidenceRectanglesAligned {I V : Type*} (paths : I → List V) : Prop :=
  ∀ ⦃i x⦄, x ∈ paths i → IncidenceRectanglesAlignedAt paths i x

/-- Two rectangles sharing a corner in a six-cycle-free incidence graph
must agree on their row pair or their vertex pair. -/
theorem NoIncidenceHexagon.rectangles_align_at_corner {I V : Type*}
    {paths : I → List V} (free : NoIncidenceHexagon paths)
    {i j k : I} {x y z : V} (ij : i ≠ j) (ik : i ≠ k)
    (xy : x ≠ y) (xz : x ≠ z)
    (xj : x ∈ paths j) (xk : x ∈ paths k)
    (yi : y ∈ paths i) (yj : y ∈ paths j) (zi : z ∈ paths i) (zk : z ∈ paths k) :
    j = k ∨ y = z := by
  by_contra! apart
  exact free ij apart.1 ik xy.symm xz apart.2 yi yj xj xk zk zi

/-- Without six-cycles the alignment proof does not need the common cell. -/
theorem NoIncidenceHexagon.rectangles_aligned_at {I V : Type*}
    {paths : I → List V} (free : NoIncidenceHexagon paths) (i : I) (x : V) :
    IncidenceRectanglesAlignedAt paths i x :=
  fun _ _ _ _ ij ik xy xz xj xk yi yj zi zk =>
    free.rectangles_align_at_corner ij ik xy xz xj xk yi yj zi zk

theorem NoIncidenceHexagon.rectanglesAligned {I V : Type*}
    {paths : I → List V} (free : NoIncidenceHexagon paths) : IncidenceRectanglesAligned paths :=
  fun i x _ => free.rectangles_aligned_at i x

/-- Three common vertices confine every rectangle through the common
support to the given two rows. -/
private theorem IncidenceRectanglesAlignedAt.rectangle_rows_of_three_common {n p : ℕ}
    {paths : Fin p → List (Fin n)}
    {i j k : Fin p} {x y : Fin n} (aligned : IncidenceRectanglesAlignedAt paths i x)
    (ij : i ≠ j) (ik : i ≠ k) (xy : x ≠ y)
    (three : 3 ≤ ((paths i).toFinset ∩ (paths j).toFinset).card)
    (xj : x ∈ paths j) (xk : x ∈ paths k)
    (yi : y ∈ paths i) (yk : y ∈ paths k) : j = k := by
  have two : ({x, y} : Finset (Fin n)).card = 2 := card_pair xy
  obtain ⟨z, hz, away⟩ :=
    exists_mem_notMem_of_card_lt_card (show ({x, y} : Finset (Fin n)).card <
        ((paths i).toFinset ∩ (paths j).toFinset).card from by omega)
  have zin : z ∈ paths i ∧ z ∈ paths j := by simpa using hz
  have near : z ≠ x ∧ z ≠ y := by simpa using away
  exact (aligned ij ik near.1.symm xy xj xk
    zin.1 zin.2 yi yk).resolve_right near.2

/-- Three common vertices confine every rectangle through the common
support to the given two rows. -/
theorem NoIncidenceHexagon.rectangle_rows_of_three_common {n p : ℕ}
    {paths : Fin p → List (Fin n)} (free : NoIncidenceHexagon paths)
    {i j k : Fin p} {x y : Fin n} (ij : i ≠ j) (ik : i ≠ k) (xy : x ≠ y)
    (three : 3 ≤ ((paths i).toFinset ∩ (paths j).toFinset).card)
    (xj : x ∈ paths j) (xk : x ∈ paths k)
    (yi : y ∈ paths i) (yk : y ∈ paths k) : j = k :=
  (free.rectangles_aligned_at i x).rectangle_rows_of_three_common ij ik xy three xj xk yi yk

/-- Three common rows confine every rectangle through the common
support to the given two vertices. -/
private theorem IncidenceRectanglesAlignedAt.rectangle_vertices_of_three_common {n p : ℕ}
    {paths : Fin p → List (Fin n)}
    {i j : Fin p} {x y z : Fin n} (aligned : IncidenceRectanglesAlignedAt paths i x)
    (ij : i ≠ j) (xy : x ≠ y) (xz : x ≠ z)
    (three : 3 ≤ (univ.filter fun t => x ∈ paths t ∧ y ∈ paths t).card)
    (xj : x ∈ paths j) (yi : y ∈ paths i)
    (zi : z ∈ paths i) (zj : z ∈ paths j) : y = z := by
  have two : ({i, j} : Finset (Fin p)).card = 2 := card_pair ij
  obtain ⟨k, hk, away⟩ :=
    exists_mem_notMem_of_card_lt_card (show ({i, j} : Finset (Fin p)).card <
      (univ.filter fun t => x ∈ paths t ∧ y ∈ paths t).card from by omega)
  have kin : x ∈ paths k ∧ y ∈ paths k := (mem_filter.mp hk).2
  have near : k ≠ i ∧ k ≠ j := by simpa using away
  exact (aligned near.1.symm ij xy xz kin.1 xj
    yi kin.2 zi zj).resolve_left near.2

/-- Three common rows confine every rectangle through the common
support to the given two vertices. -/
theorem NoIncidenceHexagon.rectangle_vertices_of_three_common {n p : ℕ}
    {paths : Fin p → List (Fin n)} (free : NoIncidenceHexagon paths)
    {i j : Fin p} {x y z : Fin n} (ij : i ≠ j) (xy : x ≠ y) (xz : x ≠ z)
    (three : 3 ≤ (univ.filter fun t => x ∈ paths t ∧ y ∈ paths t).card)
    (xj : x ∈ paths j) (yi : y ∈ paths i)
    (zi : z ∈ paths i) (zj : z ∈ paths j) : y = z :=
  (free.rectangles_aligned_at i x).rectangle_vertices_of_three_common ij xy xz three xj yi zi zj

private theorem eq_of_pair_members_in_card_le_two {A : Type*} [DecidableEq A] {a b c : A} {s : Finset A}
    (ab : a ≠ b) (ac : a ≠ c) (small : s.card ≤ 2)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : b = c := by
  have hs : ({a, b} : Finset A) = s := eq_of_subset_of_card_le
    (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · obtain rfl := mem_singleton.mp hx
        exact hb) (by rw [card_pair ab]; exact small)
  rw [← hs] at hc
  exact (mem_singleton.mp ((mem_insert.mp hc).resolve_left ac.symm)).symm

/-- If a rectangle cannot extend in either dimension, it shares
no cell with any different rectangle. -/
private theorem IncidenceRectanglesAlignedAt.rectangle_isolated_of_common_at_most_two {n p : ℕ}
    {paths : Fin p → List (Fin n)}
    {i j k : Fin p} {x y z : Fin n} (aligned : IncidenceRectanglesAlignedAt paths i x)
    (ij : i ≠ j) (ik : i ≠ k)
    (xy : x ≠ y) (xz : x ≠ z)
    (rows : (univ.filter fun t => x ∈ paths t ∧ y ∈ paths t).card ≤ 2)
    (cols : ((paths i).toFinset ∩ (paths j).toFinset).card ≤ 2)
    (xi : x ∈ paths i) (xj : x ∈ paths j) (xk : x ∈ paths k)
    (yi : y ∈ paths i) (yj : y ∈ paths j) (zi : z ∈ paths i) (zk : z ∈ paths k) :
    j = k ∧ y = z := by
  rcases aligned ij ik xy xz xj xk yi yj zi zk with rfl | rfl
  · exact ⟨rfl, eq_of_pair_members_in_card_le_two xy xz cols (by simpa using And.intro xi xj)
      (by simpa using And.intro yi yj) (by simpa using And.intro zi zk)⟩
  · exact ⟨eq_of_pair_members_in_card_le_two ij ik rows (mem_filter.mpr ⟨mem_univ _, xi, yi⟩)
      (mem_filter.mpr ⟨mem_univ _, xj, yj⟩) (mem_filter.mpr ⟨mem_univ _, xk, zk⟩), rfl⟩

/-- If a rectangle cannot extend in either dimension, it shares
no cell with any different rectangle. -/
theorem NoIncidenceHexagon.rectangle_isolated_of_common_at_most_two {n p : ℕ}
    {paths : Fin p → List (Fin n)} (free : NoIncidenceHexagon paths)
    {i j k : Fin p} {x y z : Fin n} (ij : i ≠ j) (ik : i ≠ k)
    (xy : x ≠ y) (xz : x ≠ z)
    (rows : (univ.filter fun t => x ∈ paths t ∧ y ∈ paths t).card ≤ 2)
    (cols : ((paths i).toFinset ∩ (paths j).toFinset).card ≤ 2)
    (xi : x ∈ paths i) (xj : x ∈ paths j) (xk : x ∈ paths k)
    (yi : y ∈ paths i) (yj : y ∈ paths j) (zi : z ∈ paths i) (zk : z ∈ paths k) :
    j = k ∧ y = z :=
  (free.rectangles_aligned_at i x).rectangle_isolated_of_common_at_most_two
    ij ik xy xz rows cols xi xj xk yi yj zi zk

/-- A rectangle can extend in at most one of its two dimensions. -/
theorem NoIncidenceHexagon.rectangle_one_side_at_most_two {n p : ℕ}
    {paths : Fin p → List (Fin n)} (free : NoIncidenceHexagon paths)
    {i j : Fin p} {x y : Fin n} (ij : i ≠ j) (xy : x ≠ y)
    (xj : x ∈ paths j) (yi : y ∈ paths i) :
    ((paths i).toFinset ∩ (paths j).toFinset).card ≤ 2 ∨
      (univ.filter fun t => x ∈ paths t ∧ y ∈ paths t).card ≤ 2 := by
  by_contra! larger
  have two : ({i, j} : Finset (Fin p)).card = 2 := card_pair ij
  obtain ⟨k, hk, away⟩ :=
    exists_mem_notMem_of_card_lt_card (show ({i, j} : Finset (Fin p)).card <
      (univ.filter fun t => x ∈ paths t ∧ y ∈ paths t).card from by omega)
  have kin : x ∈ paths k ∧ y ∈ paths k := (mem_filter.mp hk).2
  have near : k ≠ i ∧ k ≠ j := by simpa using away
  exact near.2 (free.rectangle_rows_of_three_common ij near.1.symm xy
    (by omega) xj kin.1 yi kin.2).symm

/-- A maximal complete bipartite rectangle block with one side of size two.
Closure requires a rectangle that meets the block at one corner to lie
entirely inside the block. -/
structure IncidenceRectangleBlock {n p : ℕ} (paths : Fin p → List (Fin n))
    (rows : Finset (Fin p)) (cols : Finset (Fin n)) : Prop where
  rowSize : 2 ≤ rows.card
  colSize : 2 ≤ cols.card
  narrow : rows.card = 2 ∨ cols.card = 2
  supported : ∀ ⦃i x⦄, i ∈ rows → x ∈ cols → x ∈ paths i
  closed : ∀ ⦃i j x y⦄, i ∈ rows → x ∈ cols → i ≠ j → x ≠ y →
    x ∈ paths j → y ∈ paths i → y ∈ paths j → j ∈ rows ∧ y ∈ cols

/-- Each input rectangle is contained in a closed complete bipartite block. -/
def IncidenceRectangleBlockCover {n p : ℕ} (paths : Fin p → List (Fin n)) : Prop :=
  ∀ ⦃i j x y⦄, i ≠ j → x ≠ y → x ∈ paths i → x ∈ paths j →
    y ∈ paths i → y ∈ paths j →
    ∃ rows cols, IncidenceRectangleBlock paths rows cols ∧
      i ∈ rows ∧ j ∈ rows ∧ x ∈ cols ∧ y ∈ cols

/-- If rectangles sharing an incidence have the same row pair or vertex
pair, complete each pair to obtain its closed block. -/
theorem IncidenceRectanglesAligned.rectangleBlockCover {n p : ℕ}
    {paths : Fin p → List (Fin n)} (aligned : IncidenceRectanglesAligned paths) :
    IncidenceRectangleBlockCover paths := by
  intro i j x y ij xy xi xj yi yj
  let rows := univ.filter fun t => x ∈ paths t ∧ y ∈ paths t
  let cols := (paths i).toFinset ∩ (paths j).toFinset
  have inRows {t} : t ∈ rows ↔ x ∈ paths t ∧ y ∈ paths t := by simp [rows]
  have inCols {v} : v ∈ cols ↔ v ∈ paths i ∧ v ∈ paths j := by simp [cols]
  have rowsSize : 2 ≤ rows.card := by
    rw [← card_pair ij]
    apply card_le_card
    intro t ht
    rcases (show t = i ∨ t = j by simpa using ht) with rfl | rfl
    · exact inRows.mpr ⟨xi, yi⟩
    · exact inRows.mpr ⟨xj, yj⟩
  have colsSize : 2 ≤ cols.card := by
    rw [← card_pair xy]
    apply card_le_card
    intro v hv
    rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
    · exact inCols.mpr ⟨xi, xj⟩
    · exact inCols.mpr ⟨yi, yj⟩
  have iOn : i ∈ rows := inRows.mpr ⟨xi, yi⟩
  have jOn : j ∈ rows := inRows.mpr ⟨xj, yj⟩
  have xOn : x ∈ cols := inCols.mpr ⟨xi, xj⟩
  have yOn : y ∈ cols := inCols.mpr ⟨yi, yj⟩
  by_cases wide : 3 ≤ cols.card
  · refine ⟨{i,j}, cols, ⟨by rw [card_pair ij], colsSize, Or.inl (card_pair ij), ?_, ?_⟩,
        by simp, by simp, xOn, yOn⟩
    · intro t v ht hv
      rcases (show t = i ∨ t = j by simpa using ht) with rfl | rfl
      · exact (inCols.mp hv).1
      · exact (inCols.mp hv).2
    · intro t u v w ht hv tu vw vu wt wu
      rcases (show t = i ∨ t = j by simpa using ht) with eq | eq
      · subst t
        have eq : j = u :=
          (aligned (inCols.mp hv).1).rectangle_rows_of_three_common
            ij tu vw wide (inCols.mp hv).2 vu wt wu
        subst u
        exact ⟨by simp, inCols.mpr ⟨wt, wu⟩⟩
      · subst t
        have mirror : 3 ≤ ((paths j).toFinset ∩ (paths i).toFinset).card := by
          simpa only [inter_comm] using wide
        have eq : i = u :=
          (aligned (inCols.mp hv).2).rectangle_rows_of_three_common
            ij.symm tu vw mirror (inCols.mp hv).1 vu wt wu
        subst u
        exact ⟨by simp, inCols.mpr ⟨wu, wt⟩⟩
  · by_cases tall : 3 ≤ rows.card
    · refine ⟨rows, {x,y}, ⟨rowsSize, by rw [card_pair xy], Or.inr (card_pair xy), ?_, ?_⟩,
          iOn, jOn, by simp, by simp⟩
      · intro t v ht hv
        rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
        · exact (inRows.mp ht).1
        · exact (inRows.mp ht).2
      · intro t u v w ht hv tu vw vu wt wu
        rcases (show v = x ∨ v = y by simpa using hv) with eq | eq
        · subst v
          have eq : y = w :=
            (aligned (inRows.mp ht).1).rectangle_vertices_of_three_common
              tu xy vw tall vu (inRows.mp ht).2 wt wu
          subst w
          exact ⟨inRows.mpr ⟨vu, wu⟩, by simp⟩
        · subst v
          have mirror : 3 ≤ (univ.filter fun t => y ∈ paths t ∧ x ∈ paths t).card := by
            simpa only [and_comm] using tall
          have eq : x = w :=
            (aligned (inRows.mp ht).2).rectangle_vertices_of_three_common
              tu xy.symm vw mirror vu (inRows.mp ht).1 wt wu
          subst w
          exact ⟨inRows.mpr ⟨wu, vu⟩, by simp⟩
    · refine ⟨{i,j}, {x,y}, ⟨by rw [card_pair ij], by rw [card_pair xy],
          Or.inl (card_pair ij), ?_, ?_⟩, by simp, by simp, by simp, by simp⟩
      · intro t v ht hv
        rcases (show t = i ∨ t = j by simpa using ht) with rfl | rfl <;>
          rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl <;> assumption
      · intro t u v w ht hv tu vw vu wt wu
        obtain ⟨t', tne, rowPair⟩ : ∃ t', t ≠ t' ∧ ({i,j} : Finset (Fin p)) = {t,t'} := by
          rcases (show t = i ∨ t = j by simpa using ht) with rfl | rfl
          · exact ⟨j, ij, rfl⟩
          · exact ⟨i, ij.symm, pair_comm _ _⟩
        obtain ⟨v', vne, colPair⟩ : ∃ v', v ≠ v' ∧ ({x,y} : Finset (Fin n)) = {v,v'} := by
          rcases (show v = x ∨ v = y by simpa using hv) with rfl | rfl
          · exact ⟨y, xy, rfl⟩
          · exact ⟨x, xy.symm, pair_comm _ _⟩
        have rowData {a : Fin p} (on : a ∈ ({i,j} : Finset (Fin p))) :
            x ∈ paths a ∧ y ∈ paths a := by
          rcases (show a = i ∨ a = j by simpa using on) with rfl | rfl
          · exact ⟨xi, yi⟩
          · exact ⟨xj, yj⟩
        have block {a : Fin p} {b : Fin n} (atRow : a ∈ ({i,j} : Finset (Fin p)))
            (atCol : b ∈ ({x,y} : Finset (Fin n))) : b ∈ paths a := by
          rcases (show b = x ∨ b = y by simpa using atCol) with rfl | rfl
          · exact (rowData atRow).1
          · exact (rowData atRow).2
        have rowOther : t' ∈ ({i,j} : Finset (Fin p)) := by rw [rowPair]; simp
        have colOther : v' ∈ ({x,y} : Finset (Fin n)) := by rw [colPair]; simp
        have smallRows : rows.card ≤ 2 := by omega
        have smallCols : cols.card ≤ 2 := by omega
        have rowBound : (univ.filter fun r => v ∈ paths r ∧ v' ∈ paths r).card ≤ 2 := by
          rcases (show v = x ∨ v = y by simpa using hv) with eq | eq <;>
            rcases (show v' = x ∨ v' = y by simpa using colOther) with eq' | eq' <;>
            subst v <;> subst v'
          · exact (vne rfl).elim
          · exact smallRows
          · simpa only [rows, and_comm] using smallRows
          · exact (vne rfl).elim
        have colBound : ((paths t).toFinset ∩ (paths t').toFinset).card ≤ 2 := by
          rcases (show t = i ∨ t = j by simpa using ht) with eq | eq <;>
            rcases (show t' = i ∨ t' = j by simpa using rowOther) with eq' | eq' <;>
            subst t <;> subst t'
          · exact (tne rfl).elim
          · exact smallCols
          · simpa only [cols, inter_comm] using smallCols
          · exact (tne rfl).elim
        have eq := (aligned (block ht hv)).rectangle_isolated_of_common_at_most_two
          tne tu vne vw rowBound colBound
          (block ht hv) (block rowOther hv) vu (block ht colOther) (block rowOther colOther) wt wu
        exact ⟨eq.1 ▸ rowOther, eq.2 ▸ colOther⟩

/-- Each input rectangle belongs to a closed block. When two rows have
at least three common labels take their common support. When two labels
have at least three common rows take the transposed block. The remaining
rectangles are isolated. -/
theorem NoIncidenceHexagon.exists_rectangle_block {n p : ℕ}
    {paths : Fin p → List (Fin n)} (free : NoIncidenceHexagon paths)
    {i j : Fin p} {x y : Fin n} (ij : i ≠ j) (xy : x ≠ y)
    (xi : x ∈ paths i) (xj : x ∈ paths j) (yi : y ∈ paths i) (yj : y ∈ paths j) :
    ∃ rows cols, IncidenceRectangleBlock paths rows cols ∧
      i ∈ rows ∧ j ∈ rows ∧ x ∈ cols ∧ y ∈ cols :=
  free.rectanglesAligned.rectangleBlockCover ij xy xi xj yi yj

/-- Six-cycle exclusion supplies a closed block for every rectangle. -/
theorem NoIncidenceHexagon.rectangleBlockCover {n p : ℕ} {paths : Fin p → List (Fin n)}
    (free : NoIncidenceHexagon paths) : IncidenceRectangleBlockCover paths :=
  fun _ _ _ _ ij xy xi xj yi yj => free.exists_rectangle_block ij xy xi xj yi yj

/-- Inside a block with one side of size two, sharing a corner forces
agreement on the two labels of the smaller side. -/
theorem IncidenceRectangleBlockCover.rectanglesAligned {n p : ℕ}
    {paths : Fin p → List (Fin n)} (cover : IncidenceRectangleBlockCover paths) :
    IncidenceRectanglesAligned paths := by
  intro i x xi j k y z ij ik xy xz xj xk yi yj zi zk
  obtain ⟨rows, cols, block, hi, hj, hx, hy⟩ := cover ij xy xi xj yi yj
  obtain ⟨hk, hz⟩ := block.closed hi hx ik xz xk zi zk
  rcases block.narrow with two | two
  · exact Or.inl (eq_of_pair_members_in_card_le_two ij ik two.le hi hj hk)
  · exact Or.inr (eq_of_pair_members_in_card_le_two xy xz two.le hx hy hz)

/-- The closed-block condition is exactly the shared-corner test. -/
theorem incidenceRectangleBlockCover_iff_aligned {n p : ℕ} (paths : Fin p → List (Fin n)) :
    IncidenceRectangleBlockCover paths ↔ IncidenceRectanglesAligned paths :=
  ⟨IncidenceRectangleBlockCover.rectanglesAligned, IncidenceRectanglesAligned.rectangleBlockCover⟩

/-- If each row has at most two distinct labels, a rectangle extends only
by adding more rows with the same two labels. -/
theorem incidenceRectangleBlockCover_of_support_at_most_two {n p : ℕ}
    (paths : Fin p → List (Fin n)) (small : ∀ i, (paths i).toFinset.card ≤ 2) :
    IncidenceRectangleBlockCover paths := by
  intro i j x y ij xy xi xj yi yj
  let rows := univ.filter fun t => x ∈ paths t ∧ y ∈ paths t
  let cols : Finset (Fin n) := {x, y}
  have rowMem {t} : t ∈ rows ↔ x ∈ paths t ∧ y ∈ paths t := by simp [rows]
  have colMem {v} : v ∈ cols ↔ v = x ∨ v = y := by simp [cols]
  have iOn : i ∈ rows := rowMem.mpr ⟨xi, yi⟩
  have jOn : j ∈ rows := rowMem.mpr ⟨xj, yj⟩
  have size : cols.card = 2 := card_pair xy
  have rowsSize : 2 ≤ rows.card := by
    rw [← card_pair ij]
    apply card_le_card
    intro t ht
    rcases (show t = i ∨ t = j by simpa using ht) with rfl | rfl
    · exact iOn
    · exact jOn
  have support {t} (h : t ∈ rows) : (paths t).toFinset = cols := by
    have allCols : cols ⊆ (paths t).toFinset := by
      intro v hv
      obtain ⟨xt, yt⟩ := rowMem.mp h
      rcases colMem.mp hv with rfl | rfl
      · exact List.mem_toFinset.mpr xt
      · exact List.mem_toFinset.mpr yt
    exact (eq_of_subset_of_card_le allCols (size ▸ small t)).symm
  refine ⟨rows, cols, ⟨rowsSize, size.ge, Or.inr size, ?_, ?_⟩,
    iOn, jOn, colMem.mpr (Or.inl rfl), colMem.mpr (Or.inr rfl)⟩
  · intro t v ht hv
    exact List.mem_toFinset.mp ((support ht).symm ▸ hv)
  · intro t u v w ht hv _ vw vu wt wu
    have wOn : w ∈ cols := support ht ▸ List.mem_toFinset.mpr wt
    refine ⟨rowMem.mpr ?_, wOn⟩
    rcases colMem.mp hv with rfl | rfl <;> rcases colMem.mp wOn with rfl | rfl
    · exact (vw rfl).elim
    · exact ⟨vu, wu⟩
    · exact ⟨wu, vu⟩
    · exact (vw rfl).elim

private theorem exists_ne_mem_of_two_le_card {A : Type*} [DecidableEq A] {s : Finset A}
    (size : 2 ≤ s.card) (a : A) : ∃ b ∈ s, a ≠ b := by
  obtain ⟨b, hb, away⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset A).card < s.card from by rw [card_singleton]; omega)
  exact ⟨b, hb, fun eq => away (mem_singleton.mpr eq.symm)⟩

/-- Closed rectangle blocks that share a cell are the same block. -/
theorem IncidenceRectangleBlock.eq_of_overlap {n p : ℕ}
    {paths : Fin p → List (Fin n)} {rows rows' : Finset (Fin p)} {cols cols' : Finset (Fin n)}
    (block : IncidenceRectangleBlock paths rows cols)
    (other : IncidenceRectangleBlock paths rows' cols')
    {i : Fin p} {x : Fin n} (hi : i ∈ rows) (hx : x ∈ cols) (hi' : i ∈ rows') (hx' : x ∈ cols') :
    rows = rows' ∧ cols = cols' := by
  have within {a b : Finset (Fin p)} {c d : Finset (Fin n)}
      (left : IncidenceRectangleBlock paths a c) (right : IncidenceRectangleBlock paths b d)
      (ia : i ∈ a) (ib : i ∈ b) (xc : x ∈ c) (xd : x ∈ d) :
      a ⊆ b ∧ c ⊆ d := by
    refine ⟨?_, ?_⟩
    · intro j hj
      by_cases eq : i = j
      · exact eq ▸ ib
      · obtain ⟨y, hy, xy⟩ := exists_ne_mem_of_two_le_card left.colSize x
        exact (right.closed ib xd eq xy (left.supported hj xc) (left.supported ia hy)
          (left.supported hj hy)).1
    · intro y hy
      by_cases eq : x = y
      · exact eq ▸ xd
      · obtain ⟨j, hj, ij⟩ := exists_ne_mem_of_two_le_card left.rowSize i
        exact (right.closed ib xd ij eq (left.supported hj xc) (left.supported ia hy)
          (left.supported hj hy)).2
  have first := within block other hi hi' hx hx'
  have second := within other block hi' hi hx' hx
  exact ⟨Subset.antisymm first.1 second.1, Subset.antisymm first.2 second.2⟩

/-- A deletion meets every rectangle contained in the two given sides. -/
def HitsIncidenceRectanglesIn {A B : Type*} [DecidableEq A] [DecidableEq B]
    (rows : Finset A) (cols : Finset B) (deleted : Finset (A × B)) : Prop :=
  ∀ ⦃i j x y⦄, i ∈ rows → j ∈ rows → x ∈ cols → y ∈ cols → i ≠ j → x ≠ y →
    ((({i,j} : Finset A).product {x,y}) ∩ deleted).Nonempty

private theorem product_row_fiber_card {A B : Type*} [DecidableEq A]
    (rows : Finset A) (cols : Finset B) (i : A) :
    ((rows.product cols).filter (fun a => a.1 = i)).card =
      if i ∈ rows then cols.card else 0 := by
  change ((rows ×ˢ cols).filter (fun a => a.1 = i)).card = _
  rw [filter_product_left (fun a => a = i), card_product, filter_eq']
  split <;> simp

private theorem product_col_fiber_card {A B : Type*} [DecidableEq B]
    (rows : Finset A) (cols : Finset B) (x : B) :
    ((rows.product cols).filter (fun a => a.2 = x)).card =
      if x ∈ cols then rows.card else 0 := by
  change ((rows ×ˢ cols).filter (fun a => a.2 = x)).card = _
  rw [filter_product_right (fun a => a = x), card_product, filter_eq']
  split <;> simp

private theorem exists_two_row_rectangle_deletion {A B : Type*} [DecidableEq A] [DecidableEq B]
    (rows : Finset A) (cols : Finset B) (two : rows.card = 2) (wide : 2 ≤ cols.card) :
    ∃ deleted, deleted ⊆ rows.product cols ∧ HitsIncidenceRectanglesIn rows cols deleted ∧
      (∀ i, 2 * (deleted.filter (fun a => a.1 = i)).card ≤
        ((rows.product cols).filter (fun a => a.1 = i)).card) ∧
      (∀ x, 2 * (deleted.filter (fun a => a.2 = x)).card ≤
        ((rows.product cols).filter (fun a => a.2 = x)).card) ∧ deleted.card = cols.card - 1 := by
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
  obtain ⟨pivot, on⟩ := card_pos.mp (show 0 < cols.card by omega)
  let rest := cols.erase pivot
  have restCard : rest.card = cols.card - 1 := card_erase_of_mem on
  obtain ⟨left, leftOn, leftCard⟩ :=
    exists_subset_card_eq (s := rest) (n := rest.card / 2) (by omega)
  let right := rest \ left
  have rightCard : right.card = rest.card - left.card := card_sdiff_of_subset leftOn
  have rightOn : right ⊆ rest := sdiff_subset
  have disj : Disjoint left right := by
    rw [disjoint_left]
    exact fun x hx hx' => (mem_sdiff.mp hx').2 hx
  let delA := ({i} : Finset A).product left
  let delB := ({j} : Finset A).product right
  let deleted := delA ∪ delB
  have delDisj : Disjoint delA delB := by
    rw [disjoint_left]
    intro a ha hb
    exact ij ((mem_singleton.mp (mem_product.mp ha).1).symm.trans
      (mem_singleton.mp (mem_product.mp hb).1))
  have within : deleted ⊆ ({i,j} : Finset A).product cols := by
    intro a ha
    rcases mem_union.mp ha with ha | hb
    · obtain ⟨hrow,hcol⟩ := mem_product.mp ha
      exact mem_product.mpr ⟨by simpa using Or.inl (mem_singleton.mp hrow),
        mem_of_mem_erase (leftOn hcol)⟩
    · obtain ⟨hrow,hcol⟩ := mem_product.mp hb
      exact mem_product.mpr ⟨by simpa using Or.inr (mem_singleton.mp hrow),
        mem_of_mem_erase (rightOn hcol)⟩
  refine ⟨deleted, within, ?_, ?_, ?_, ?_⟩
  · intro a b x y ha hb hx hy ab xy
    have equal : ({a,b} : Finset A) = {i,j} := eq_of_subset_of_card_le (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact ha
      · obtain rfl := mem_singleton.mp hr
        exact hb) (by rw [card_pair ab, card_pair ij])
    have nonPivot (z : B) (hz : z ∈ cols) (ne : z ≠ pivot) (pair : z ∈ ({x,y} : Finset B)) :
        ((({a,b} : Finset A).product {x,y}) ∩ deleted).Nonempty := by
      have inRest : z ∈ rest := mem_erase.mpr ⟨ne, hz⟩
      by_cases inLeft : z ∈ left
      · exact ⟨(i,z), mem_inter.mpr ⟨mem_product.mpr ⟨by rw [equal]; simp, pair⟩,
          mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _, inLeft⟩)⟩⟩
      · have inRight : z ∈ right := mem_sdiff.mpr ⟨inRest, inLeft⟩
        exact ⟨(j,z), mem_inter.mpr ⟨mem_product.mpr ⟨by rw [equal]; simp, pair⟩,
          mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _, inRight⟩)⟩⟩
    by_cases eq : x = pivot
    · exact nonPivot y hy (fun ye => xy (eq.trans ye.symm)) (by simp)
    · exact nonPivot x hx eq (by simp)
  · intro a
    have leftBound : 2 * left.card ≤ cols.card := by omega
    have rightBound : 2 * right.card ≤ cols.card := by omega
    by_cases ai : i = a
    · have aj : j ≠ a := fun eq => ij (ai.trans eq.symm)
      have onPair : a ∈ ({i,j} : Finset A) := by simp [← ai]
      calc
        2 * (deleted.filter (fun u => u.1 = a)).card ≤ 2 * left.card := by
          rw [show deleted = delA ∪ delB from rfl, filter_union]
          apply Nat.mul_le_mul_left
          calc
            _ ≤ (delA.filter (fun u => u.1 = a)).card +
                (delB.filter (fun u => u.1 = a)).card := card_union_le _ _
            _ = _ := by simp only [delA, delB, product_row_fiber_card, mem_singleton, eq_comm (a := a), ai, aj, ite_true, ite_false, Nat.add_zero]
        _ ≤ cols.card := leftBound
        _ = _ := by rw [product_row_fiber_card, ite_eq_left onPair]
    · by_cases aj : j = a
      · have onPair : a ∈ ({i,j} : Finset A) := by simp [← aj]
        calc
          2 * (deleted.filter (fun u => u.1 = a)).card ≤ 2 * right.card := by
            rw [show deleted = delA ∪ delB from rfl, filter_union]
            apply Nat.mul_le_mul_left
            calc
              _ ≤ (delA.filter (fun u => u.1 = a)).card +
                  (delB.filter (fun u => u.1 = a)).card := card_union_le _ _
              _ = _ := by simp only [delA, delB, product_row_fiber_card, mem_singleton, eq_comm (a := a), ai, aj, ite_true, ite_false, Nat.zero_add]
          _ ≤ cols.card := rightBound
          _ = _ := by rw [product_row_fiber_card, ite_eq_left onPair]
      · have noDel : (deleted.filter (fun u => u.1 = a)).card = 0 := by
          rw [show deleted = delA ∪ delB from rfl, filter_union]
          apply Nat.eq_zero_of_le_zero
          exact (card_union_le _ _).trans (by simp only [delA, delB, product_row_fiber_card, mem_singleton, eq_comm (a := a), ai, aj, ite_false, Nat.add_zero, le_rfl])
        simp [noDel]
  · intro x
    by_cases inCols : x ∈ cols
    · have bound : (deleted.filter (fun u => u.2 = x)).card ≤ 1 := by
        rw [show deleted = delA ∪ delB from rfl, filter_union]
        refine (card_union_le _ _).trans ?_
        by_cases inLeft : x ∈ left
        · have inRight : x ∉ right := fun hx => disjoint_left.mp disj inLeft hx
          simp only [delA, delB, product_col_fiber_card, inLeft, inRight, ite_true, ite_false, card_singleton, Nat.add_zero, le_rfl]
        · by_cases inRight : x ∈ right <;> simp only [delA, delB, product_col_fiber_card, inLeft, inRight, ite_true, ite_false, card_singleton, Nat.add_zero, Nat.zero_add, Nat.zero_le, le_rfl]
      calc
        2 * (deleted.filter (fun u => u.2 = x)).card ≤ 2 := by omega
        _ = _ := by rw [product_col_fiber_card, ite_eq_left inCols, card_pair ij]
    · have noDel : deleted.filter (fun u => u.2 = x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨on, eq⟩ := mem_filter.mp hu
        exact inCols (eq ▸ (mem_product.mp (within on)).2)
      simp [noDel]
  · rw [show deleted = delA ∪ delB from rfl, card_union_of_disjoint delDisj]
    change (({i} : Finset A) ×ˢ left).card + (({j} : Finset A) ×ˢ right).card = _
    rw [card_product, card_product, card_singleton, card_singleton, one_mul, one_mul]
    omega

/-- A block keeps one shared pivot and splits the rest between the two
labels on its smaller side. It loses exactly one fewer incidence than
the size of the larger side. -/
theorem IncidenceRectangleBlock.exists_balanced_deletion {n p : ℕ}
    {paths : Fin p → List (Fin n)} {rows : Finset (Fin p)} {cols : Finset (Fin n)}
    (block : IncidenceRectangleBlock paths rows cols) :
    ∃ deleted, deleted ⊆ rows.product cols ∧ HitsIncidenceRectanglesIn rows cols deleted ∧
      (∀ i, 2 * (deleted.filter (fun a => a.1 = i)).card ≤
        ((rows.product cols).filter (fun a => a.1 = i)).card) ∧
      (∀ x, 2 * (deleted.filter (fun a => a.2 = x)).card ≤
        ((rows.product cols).filter (fun a => a.2 = x)).card) ∧
      deleted.card = max rows.card cols.card - 1 := by
  rcases block.narrow with two | two
  · obtain ⟨deleted, sub, hit, row, col, count⟩ :=
      exists_two_row_rectangle_deletion rows cols two block.colSize
    exact ⟨deleted, sub, hit, row, col, by rw [two, max_eq_right block.colSize]; exact count⟩
  · obtain ⟨deleted, sub, hit, row, col, count⟩ :=
      exists_two_row_rectangle_deletion cols rows two block.rowSize
    let swap : Fin n × Fin p ↪ Fin p × Fin n := ⟨Prod.swap, Prod.swap_injective⟩
    refine ⟨deleted.map swap, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := mem_map.mp ha
      obtain ⟨cInCols, cInRows⟩ := mem_product.mp (sub hc)
      exact mem_product.mpr ⟨cInRows, cInCols⟩
    · intro i j x y hi hj hx hy ij xy
      obtain ⟨cell, on⟩ := hit hx hy hi hj xy ij
      obtain ⟨inside, remove⟩ := mem_inter.mp on
      obtain ⟨onCol, onRow⟩ := mem_product.mp inside
      exact ⟨swap cell, mem_inter.mpr
        ⟨mem_product.mpr ⟨onRow, onCol⟩, mem_map_of_mem _ remove⟩⟩
    · intro i
      have changed : (deleted.map swap).filter (fun a => a.1 = i) =
          (deleted.filter (fun a => a.2 = i)).map swap := filter_map
      have original : ((rows.product cols).filter (fun a => a.1 = i)).card =
          ((cols.product rows).filter (fun a => a.2 = i)).card := by
        rw [product_row_fiber_card, product_col_fiber_card]
      rw [changed, card_map, original]
      exact col i
    · intro x
      have changed : (deleted.map swap).filter (fun a => a.2 = x) =
          (deleted.filter (fun a => a.1 = x)).map swap := filter_map
      have original : ((rows.product cols).filter (fun a => a.2 = x)).card =
          ((cols.product rows).filter (fun a => a.1 = x)).card := by
        rw [product_col_fiber_card, product_row_fiber_card]
      rw [changed, card_map, original]
      exact row x
    · rw [card_map, two, max_eq_left block.rowSize]
      exact count

private theorem card_deletion_lower_for_two_rows {A B : Type*} [DecidableEq A] [DecidableEq B]
    {rows : Finset A} {cols : Finset B} {deleted : Finset (A × B)}
    (two : rows.card = 2) (hit : HitsIncidenceRectanglesIn rows cols deleted) :
    cols.card - 1 ≤ deleted.card := by
  obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp two
  let touched := cols.filter (fun x => (i,x) ∈ deleted ∨ (j,x) ∈ deleted)
  have atMostOne : (cols \ touched).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    by_contra xy
    obtain ⟨xCol, xFresh⟩ := mem_sdiff.mp hx
    obtain ⟨yCol, yFresh⟩ := mem_sdiff.mp hy
    obtain ⟨⟨r,v⟩, atHit⟩ := hit (by simp : i ∈ ({i,j} : Finset A))
      (by simp : j ∈ ({i,j} : Finset A)) xCol yCol ij xy
    obtain ⟨inRect, removed⟩ := mem_inter.mp atHit
    obtain ⟨onRow, onCol⟩ := mem_product.mp inRect
    simp only [mem_insert, mem_singleton] at onRow onCol
    rcases onCol with rfl | rfl
    · apply xFresh
      exact mem_filter.mpr ⟨xCol, onRow.elim (fun eq => Or.inl (eq ▸ removed))
        (fun eq => Or.inr (eq ▸ removed))⟩
    · apply yFresh
      exact mem_filter.mpr ⟨yCol, onRow.elim (fun eq => Or.inl (eq ▸ removed))
        (fun eq => Or.inr (eq ▸ removed))⟩
  have covered : touched ⊆ deleted.image Prod.snd := by
    intro x hx
    rcases (mem_filter.mp hx).2 with first | second
    · exact mem_image.mpr ⟨(i,x), first, rfl⟩
    · exact mem_image.mpr ⟨(j,x), second, rfl⟩
  have counts : (cols \ touched).card + touched.card = cols.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have paid := (card_le_card covered).trans card_image_le
  omega

/-- A deletion meeting all rectangles in a closed block must pay at least
the cost of its balanced pivot repair. -/
theorem IncidenceRectangleBlock.balanced_deletion_lower_bound {n p : ℕ}
    {paths : Fin p → List (Fin n)} {rows : Finset (Fin p)} {cols : Finset (Fin n)}
    {deleted : Finset (Fin p × Fin n)}
    (block : IncidenceRectangleBlock paths rows cols)
    (hit : HitsIncidenceRectanglesIn rows cols deleted) :
    max rows.card cols.card - 1 ≤ deleted.card := by
  rcases block.narrow with two | two
  · rw [two, max_eq_right block.colSize]
    exact card_deletion_lower_for_two_rows two hit
  · let swap : Fin p × Fin n ↪ Fin n × Fin p := ⟨Prod.swap, Prod.swap_injective⟩
    have turned : HitsIncidenceRectanglesIn cols rows (deleted.map swap) := by
      intro x y i j hx hy hi hj xy ij
      obtain ⟨cell, h⟩ := hit hi hj hx hy ij xy
      obtain ⟨inRect, removed⟩ := mem_inter.mp h
      obtain ⟨inRows, inCols⟩ := mem_product.mp inRect
      exact ⟨swap cell, mem_inter.mpr
        ⟨mem_product.mpr ⟨inCols, inRows⟩, mem_map_of_mem _ removed⟩⟩
    rw [two, max_eq_left block.rowSize, ← card_map (s := deleted) swap]
    exact card_deletion_lower_for_two_rows two turned

/-- A minimum rectangle-hitting deletion also removes at most half of
the incidences of each row and each label. -/
theorem exists_optimal_balanced_rectangle_erasure_of_closed_blocks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (cover : IncidenceRectangleBlockCover paths) :
    ∃ deleted, deleted ⊆ pieceIncidences paths univ ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ≠ y → x ∈ paths i → x ∈ paths j →
        y ∈ paths i → y ∈ paths j →
        (commonVertexPairRectangle i j x y ∩ deleted).Nonempty) ∧
      (∀ i, 2 * (deleted.filter (fun a => a.1 = i)).card ≤
        ((pieceIncidences paths univ).filter (fun a => a.1 = i)).card) ∧
      (∀ x, 2 * (deleted.filter (fun a => a.2 = x)).card ≤
        ((pieceIncidences paths univ).filter (fun a => a.2 = x)).card) ∧
      (∀ candidate : Finset (Fin p × Fin n),
        (∀ ⦃i j x y⦄, i ≠ j → x ≠ y → x ∈ paths i → x ∈ paths j →
          y ∈ paths i → y ∈ paths j →
          (commonVertexPairRectangle i j x y ∩ candidate).Nonempty) →
        deleted.card ≤ candidate.card) := by
  classical
  let blocks := (univ : Finset (Finset (Fin p) × Finset (Fin n))).filter
    (fun b => IncidenceRectangleBlock paths b.1 b.2)
  let support (b : Finset (Fin p) × Finset (Fin n)) := b.1.product b.2
  have hasBlock {b} (on : b ∈ blocks) : IncidenceRectangleBlock paths b.1 b.2 :=
    (mem_filter.mp on).2
  let mask (b : Finset (Fin p) × Finset (Fin n)) :=
    if h : IncidenceRectangleBlock paths b.1 b.2 then
      h.exists_balanced_deletion.choose else ∅
  have maskSpec {b} (on : b ∈ blocks) :
      mask b ⊆ support b ∧ HitsIncidenceRectanglesIn b.1 b.2 (mask b) ∧
        (∀ i, 2 * ((mask b).filter (fun a => a.1 = i)).card ≤
          ((support b).filter (fun a => a.1 = i)).card) ∧
        (∀ x, 2 * ((mask b).filter (fun a => a.2 = x)).card ≤
          ((support b).filter (fun a => a.2 = x)).card) ∧
        (mask b).card = max b.1.card b.2.card - 1 := by
    have valid := hasBlock on
    simpa only [mask, dite_eq_left valid, support] using valid.exists_balanced_deletion.choose_spec
  have supportSub {b} (on : b ∈ blocks) : support b ⊆ pieceIncidences paths univ := by
    intro a ha
    obtain ⟨i, x⟩ := mem_product.mp ha
    exact mem_pieceIncidences.mpr ⟨mem_univ _, (hasBlock on).supported i x⟩
  have supportDisjoint : (blocks : Set _).PairwiseDisjoint support := by
    intro a aOn b bOn ne
    change Disjoint (support a) (support b)
    rw [disjoint_left]
    intro c cInA cInB
    obtain ⟨ai, ax⟩ := mem_product.mp cInA
    obtain ⟨bi, bx⟩ := mem_product.mp cInB
    have eq := (hasBlock aOn).eq_of_overlap (hasBlock bOn) ai ax bi bx
    exact ne (Prod.ext eq.1 eq.2)
  let deleted := blocks.biUnion mask
  have bounds (pred : Fin p × Fin n → Prop) [DecidablePred pred]
      (localBound : ∀ b ∈ blocks, 2 * ((mask b).filter pred).card ≤ ((support b).filter pred).card) :
      2 * (deleted.filter pred).card ≤ ((pieceIncidences paths univ).filter pred).card := by
    have disjointFiltered : (blocks : Set _).PairwiseDisjoint (fun b => (support b).filter pred) := by
      intro a ha b hb ne
      exact (supportDisjoint ha hb ne).mono (filter_subset _ _) (filter_subset _ _)
    have incl : (blocks.biUnion fun b => (support b).filter pred) ⊆
        (pieceIncidences paths univ).filter pred := by
      intro a on
      obtain ⟨b, bOn, kept⟩ := mem_biUnion.mp on
      obtain ⟨atB, good⟩ := mem_filter.mp kept
      exact mem_filter.mpr ⟨supportSub bOn atB, good⟩
    change 2 * ((blocks.biUnion mask).filter pred).card ≤ _
    rw [filter_biUnion]
    calc
      _ ≤ 2 * (∑ b ∈ blocks, ((mask b).filter pred).card) :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ b ∈ blocks, 2 * ((mask b).filter pred).card := mul_sum _ _ _
      _ ≤ ∑ b ∈ blocks, ((support b).filter pred).card := sum_le_sum localBound
      _ = _ := (card_biUnion disjointFiltered).symm
      _ ≤ _ := card_le_card incl
  refine ⟨deleted, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, on, gone⟩ := mem_biUnion.mp hc
    exact supportSub on ((maskSpec on).1 gone)
  · intro i j x y ij xy xi xj yi yj
    obtain ⟨rows, cols, block, hi, hj, hx, hy⟩ :=
      cover ij xy xi xj yi yj
    have on : (rows,cols) ∈ blocks := mem_filter.mpr ⟨mem_univ _, block⟩
    obtain ⟨c, hit⟩ := (maskSpec on).2.1 hi hj hx hy ij xy
    obtain ⟨corner, gone⟩ := mem_inter.mp hit
    exact ⟨c, mem_inter.mpr ⟨corner, mem_biUnion.mpr ⟨_, on, gone⟩⟩⟩
  · intro i
    exact bounds (fun a => a.1 = i) (fun b on => (maskSpec on).2.2.1 i)
  · intro x
    exact bounds (fun a => a.2 = x) (fun b on => (maskSpec on).2.2.2.1 x)
  · intro candidate hits
    let part (b : Finset (Fin p) × Finset (Fin n)) := candidate ∩ support b
    have partDisj : (blocks : Set _).PairwiseDisjoint part := by
      intro a ha b hb ne
      exact (supportDisjoint ha hb ne).mono inter_subset_right inter_subset_right
    have partSub : blocks.biUnion part ⊆ candidate := by
      intro c on
      obtain ⟨b, _, h⟩ := mem_biUnion.mp on
      exact (mem_inter.mp h).1
    have paid (b) (on : b ∈ blocks) : (mask b).card ≤ (part b).card := by
      let block := hasBlock on
      have localHits : HitsIncidenceRectanglesIn b.1 b.2 (part b) := by
        intro i j x y hi hj hx hy ij xy
        obtain ⟨c, h⟩ := hits ij xy (block.supported hi hx) (block.supported hj hx)
          (block.supported hi hy) (block.supported hj hy)
        obtain ⟨inside, hc⟩ := mem_inter.mp h
        obtain ⟨atRow, atCol⟩ := mem_product.mp inside
        have cRow : c.1 ∈ b.1 := by
          simp only [mem_insert, mem_singleton] at atRow
          rcases atRow with eq | eq
          · exact eq.symm ▸ hi
          · exact eq.symm ▸ hj
        have cCol : c.2 ∈ b.2 := by
          simp only [mem_insert, mem_singleton] at atCol
          rcases atCol with eq | eq
          · exact eq.symm ▸ hx
          · exact eq.symm ▸ hy
        exact ⟨c, mem_inter.mpr ⟨inside, mem_inter.mpr ⟨hc, mem_product.mpr ⟨cRow, cCol⟩⟩⟩⟩
      rw [(maskSpec on).2.2.2.2]
      exact block.balanced_deletion_lower_bound localHits
    calc
      deleted.card ≤ ∑ b ∈ blocks, (mask b).card := card_biUnion_le
      _ ≤ ∑ b ∈ blocks, (part b).card := sum_le_sum paid
      _ = (blocks.biUnion part).card := (card_biUnion partDisj).symm
      _ ≤ candidate.card := card_le_card partSub

/-- A minimum rectangle-hitting deletion also removes at most half of
the incidences of each row and each label. -/
theorem exists_optimal_balanced_rectangle_erasure_of_no_incidence_hexagon {n p : ℕ}
    (paths : Fin p → List (Fin n)) (free : NoIncidenceHexagon paths) :
    ∃ deleted, deleted ⊆ pieceIncidences paths univ ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ≠ y → x ∈ paths i → x ∈ paths j →
        y ∈ paths i → y ∈ paths j →
        (commonVertexPairRectangle i j x y ∩ deleted).Nonempty) ∧
      (∀ i, 2 * (deleted.filter (fun a => a.1 = i)).card ≤
        ((pieceIncidences paths univ).filter (fun a => a.1 = i)).card) ∧
      (∀ x, 2 * (deleted.filter (fun a => a.2 = x)).card ≤
        ((pieceIncidences paths univ).filter (fun a => a.2 = x)).card) ∧
      (∀ candidate : Finset (Fin p × Fin n),
        (∀ ⦃i j x y⦄, i ≠ j → x ≠ y → x ∈ paths i → x ∈ paths j →
          y ∈ paths i → y ∈ paths j →
          (commonVertexPairRectangle i j x y ∩ candidate).Nonempty) →
        deleted.card ≤ candidate.card) :=
  exists_optimal_balanced_rectangle_erasure_of_closed_blocks paths free.rectangleBlockCover

/-- The deletion hits every original rectangle and removes at most half
the incidences of each row and of each label. -/
theorem exists_balanced_rectangle_erasure_of_no_incidence_hexagon {n p : ℕ}
    (paths : Fin p → List (Fin n)) (free : NoIncidenceHexagon paths) :
    ∃ deleted, deleted ⊆ pieceIncidences paths univ ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ≠ y → x ∈ paths i → x ∈ paths j →
        y ∈ paths i → y ∈ paths j →
        (commonVertexPairRectangle i j x y ∩ deleted).Nonempty) ∧
      (∀ i, 2 * (deleted.filter (fun a => a.1 = i)).card ≤
        ((pieceIncidences paths univ).filter (fun a => a.1 = i)).card) ∧
      (∀ x, 2 * (deleted.filter (fun a => a.2 = x)).card ≤
        ((pieceIncidences paths univ).filter (fun a => a.2 = x)).card) := by
  obtain ⟨deleted, supported, hit, rows, vertices, _⟩ :=
    exists_optimal_balanced_rectangle_erasure_of_no_incidence_hexagon paths free
  exact ⟨deleted, supported, @hit, rows, vertices⟩

private theorem pieceIncidences_card_row_fiber {n p : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (i : Fin p) :
    ((pieceIncidences paths univ).filter (fun a => a.1 = i)).card = (paths i).length := by
  have equal : (pieceIncidences paths univ).filter (fun a => a.1 = i) = pieceIncidences paths {i} := by
    ext a
    simp only [mem_filter, mem_pieceIncidences, mem_univ, true_and, mem_singleton, and_comm]
  rw [equal, pieceIncidences_card simple, sum_singleton]

private theorem pieceIncidences_card_vertex_fiber {n p : ℕ} (paths : Fin p → List (Fin n))
    (x : Fin n) :
    ((pieceIncidences paths univ).filter (fun a => a.2 = x)).card =
      (occurrences (fun i => (paths i).toFinset) x).card := by
  let rows := occurrences (fun i => (paths i).toFinset) x
  have equal : (pieceIncidences paths univ).filter (fun a => a.2 = x) = rows ×ˢ {x} := by
    ext a
    simp only [mem_filter, mem_pieceIncidences, mem_univ, true_and, mem_product, mem_singleton]
    by_cases eq : a.2 = x
    · simp [eq, rows, occurrences]
    · simp [eq]
  rw [equal, card_product, card_singleton, mul_one]

/-- Among rowwise sublists with unique intersections, a maximum-mass
repair retains at least half of each path length and vertex degree. -/
theorem exists_optimal_balanced_intersection_repair_of_closed_blocks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (cover : IncidenceRectangleBlockCover paths) :
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ i, (paths i).length ≤ 2 * (kept i).length) ∧
      (∀ x, (occurrences (fun i => (paths i).toFinset) x).card ≤
        2 * (occurrences (fun i => (kept i).toFinset) x).card) ∧
      (∀ competing : Fin p → List (Fin n), (∀ i, (competing i).Sublist (paths i)) →
        (∀ ⦃i j x y⦄, i ≠ j → x ∈ competing i → x ∈ competing j →
          y ∈ competing i → y ∈ competing j → x = y) →
        (∑ i, (competing i).length) ≤ ∑ i, (kept i).length) := by
  obtain ⟨deleted, within, hit, rows, cols, optimal⟩ :=
    exists_optimal_balanced_rectangle_erasure_of_closed_blocks paths cover
  let kept := erasePieceIncidences paths deleted
  have sub (i) : (kept i).Sublist (paths i) := erasePieceIncidences_sublist paths deleted i
  have keptSimple (i) := (sub i).nodup (simple i)
  have fiber (pred : Fin p × Fin n → Prop) [DecidablePred pred]
      (half : 2 * (deleted.filter pred).card ≤ ((pieceIncidences paths univ).filter pred).card) :
      ((pieceIncidences paths univ).filter pred).card ≤
        2 * ((pieceIncidences kept univ).filter pred).card := by
    have equal : (pieceIncidences kept univ).filter pred =
        ((pieceIncidences paths univ).filter pred) \ deleted.filter pred := by
      ext cell
      simp only [kept, mem_filter, mem_pieceIncidences, mem_sdiff, mem_erasePieceIncidences]
      tauto
    have split := card_sdiff_add_card_eq_card (filter_subset_filter pred within)
    rw [← equal] at split
    omega
  refine ⟨kept, sub, ?_, ?_, ?_, ?_⟩
  · intro i j x y ij xi xj yi yj
    by_contra xy
    obtain ⟨⟨a,b⟩, h⟩ := hit ij xy ((sub i).subset xi) ((sub j).subset xj)
      ((sub i).subset yi) ((sub j).subset yj)
    obtain ⟨inside, removed⟩ := mem_inter.mp h
    obtain ⟨hi,hv⟩ := mem_product.mp inside
    simp only [mem_insert, mem_singleton] at hi hv
    rcases hi with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (mem_erasePieceIncidences.mp xi).2 removed
    · exact (mem_erasePieceIncidences.mp yi).2 removed
    · exact (mem_erasePieceIncidences.mp xj).2 removed
    · exact (mem_erasePieceIncidences.mp yj).2 removed
  · intro i
    simpa only [pieceIncidences_card_row_fiber paths simple i,
      pieceIncidences_card_row_fiber kept keptSimple i] using fiber (fun a => a.1 = i) (rows i)
  · intro x
    simpa only [pieceIncidences_card_vertex_fiber paths x,
      pieceIncidences_card_vertex_fiber kept x] using fiber (fun a => a.2 = x) (cols x)
  · intro competing subs unique
    obtain ⟨other, supported, equal⟩ :=
      exists_supported_erasePieceIncidences_eq_of_sublist paths competing simple subs
    have rects := hits_commonVertexPairRectangles_of_unique_erased paths other
      (by rw [equal]; exact @unique)
    have bound : deleted.card ≤ other.card := optimal other
      (fun {_ _ _ _} ij xy xi xj yi yj =>
        rects _ (commonVertexPairRectangle_mem ij xy xi yi xj yj))
    have retained := erasePieceIncidences_mass_add_loss simple univ deleted
    have comparison := erasePieceIncidences_mass_add_loss simple univ other
    rw [inter_eq_right.mpr within] at retained
    rw [equal, inter_eq_right.mpr supported] at comparison
    change (∑ i, (competing i).length) ≤ ∑ i, (erasePieceIncidences paths deleted i).length
    omega

/-- Among rowwise sublists with unique intersections, a maximum-mass
repair retains at least half of each path length and vertex degree. -/
theorem exists_optimal_balanced_intersection_repair_of_no_incidence_hexagon {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : NoIncidenceHexagon paths) :
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ i, (paths i).length ≤ 2 * (kept i).length) ∧
      (∀ x, (occurrences (fun i => (paths i).toFinset) x).card ≤
        2 * (occurrences (fun i => (kept i).toFinset) x).card) ∧
      (∀ competing : Fin p → List (Fin n), (∀ i, (competing i).Sublist (paths i)) →
        (∀ ⦃i j x y⦄, i ≠ j → x ∈ competing i → x ∈ competing j →
          y ∈ competing i → y ∈ competing j → x = y) →
        (∑ i, (competing i).length) ≤ ∑ i, (kept i).length) :=
  exists_optimal_balanced_intersection_repair_of_closed_blocks paths simple free.rectangleBlockCover

/-- The same sublists retain at least half of every path length and
at least half of every original vertex degree. -/
theorem exists_balanced_intersection_repair_of_no_incidence_hexagon {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : NoIncidenceHexagon paths) :
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ i, (paths i).length ≤ 2 * (kept i).length) ∧
      (∀ x, (occurrences (fun i => (paths i).toFinset) x).card ≤
        2 * (occurrences (fun i => (kept i).toFinset) x).card) := by
  obtain ⟨kept, sub, unique, rows, vertices, _⟩ :=
    exists_optimal_balanced_intersection_repair_of_no_incidence_hexagon paths simple free
  exact ⟨kept, sub, @unique, rows, vertices⟩

/-- If every original degree and length is at least half of its original
average and at most four times that average, the balanced sublist repair
satisfies all four original-average caps. It preserves both kinds of
bridge exclusion at every cutoff and keeps the original row and vertex
sets. -/
theorem exists_frozen_balanced_intersection_repair_of_closed_blocks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (cover : IncidenceRectangleBlockCover paths)
    (degreeBounds : let M := ∑ i, (paths i).length
      ∀ x, (M : ℝ) / (2 * (n : ℝ)) ≤
          ((occurrences (fun i => (paths i).toFinset) x).card : ℝ) ∧
        ((occurrences (fun i => (paths i).toFinset) x).card : ℝ) ≤ 4 * (M : ℝ) / (n : ℝ))
    (lengthBounds : let M := ∑ i, (paths i).length
      ∀ i, (M : ℝ) / (2 * (p : ℝ)) ≤ ((paths i).length : ℝ) ∧
        ((paths i).length : ℝ) ≤ 4 * (M : ℝ) / (p : ℝ)) :
    let M := ∑ i, (paths i).length
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ half k, localOrderAdmissible half k paths → localOrderAdmissible half k kept) ∧
      M ≤ 2 * (∑ i, (kept i).length) ∧ frozenListCaps n p M kept := by
  obtain ⟨kept, sub, unique, row, col, _⟩ :=
    exists_optimal_balanced_intersection_repair_of_closed_blocks paths simple cover
  let M := ∑ i, (paths i).length
  have lower {q orig next : ℕ} (initial : (M : ℝ) / (2 * (q : ℝ)) ≤ (orig : ℝ))
      (retains : orig ≤ 2 * next) : (M : ℝ) / (4 * (q : ℝ)) ≤ (next : ℝ) := by
    have retainsReal : (orig : ℝ) ≤ 2 * (next : ℝ) := by exact_mod_cast retains
    calc
      (M : ℝ) / (4 * (q : ℝ)) = ((M : ℝ) / (2 * (q : ℝ))) / 2 := by
        rw [div_div, show 4 * (q : ℝ) = 2 * (q : ℝ) * 2 by ring]
      _ ≤ (next : ℝ) := by linarith
  have preserve (half : Bool) (k : ℕ) (input : localOrderAdmissible half k paths) :
      localOrderAdmissible half k kept := localOrderAdmissible_of_sublist simple sub input
  refine ⟨kept, sub, @unique, preserve, ?_, ?_⟩
  · rw [mul_sum]
    exact sum_le_sum fun i _ => row i
  · constructor
    · intro x
      have membership : occurrences (fun i => (kept i).toFinset) x ⊆
          occurrences (fun i => (paths i).toFinset) x := by
        intro i hi
        rw [mem_occurrences, List.mem_toFinset] at hi ⊢
        exact (sub i).subset hi
      have upper := card_le_card membership
      exact ⟨lower (degreeBounds x).1 (col x),
        (by exact_mod_cast upper : ((occurrences (fun i => (kept i).toFinset) x).card : ℝ) ≤
          ((occurrences (fun i => (paths i).toFinset) x).card : ℝ)).trans (degreeBounds x).2⟩
    · intro i
      have upper := (sub i).length_le
      exact ⟨lower (lengthBounds i).1 (row i),
        (by exact_mod_cast upper : ((kept i).length : ℝ) ≤ ((paths i).length : ℝ)).trans
          (lengthBounds i).2⟩

/-- If every original degree and length is at least half of its original
average and at most four times that average, the balanced sublist repair
satisfies all four original-average caps. It preserves both kinds of
bridge exclusion at every cutoff and keeps the original row and vertex
sets. -/
theorem exists_frozen_balanced_intersection_repair_of_no_incidence_hexagon {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : NoIncidenceHexagon paths)
    (degreeBounds : let M := ∑ i, (paths i).length
      ∀ x, (M : ℝ) / (2 * (n : ℝ)) ≤
          ((occurrences (fun i => (paths i).toFinset) x).card : ℝ) ∧
        ((occurrences (fun i => (paths i).toFinset) x).card : ℝ) ≤ 4 * (M : ℝ) / (n : ℝ))
    (lengthBounds : let M := ∑ i, (paths i).length
      ∀ i, (M : ℝ) / (2 * (p : ℝ)) ≤ ((paths i).length : ℝ) ∧
        ((paths i).length : ℝ) ≤ 4 * (M : ℝ) / (p : ℝ)) :
    let M := ∑ i, (paths i).length
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ half k, localOrderAdmissible half k paths → localOrderAdmissible half k kept) ∧
      M ≤ 2 * (∑ i, (kept i).length) ∧ frozenListCaps n p M kept :=
  exists_frozen_balanced_intersection_repair_of_closed_blocks paths simple
    free.rectangleBlockCover degreeBounds lengthBounds

/-- Biregular input automatically meets the required lower margin and
upper bounds at the original averages, including empty label sets. -/
theorem exists_frozen_biregular_intersection_repair_of_closed_blocks {n p d w : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (cover : IncidenceRectangleBlockCover paths)
    (degree : ∀ x, (occurrences (fun i => (paths i).toFinset) x).card = d)
    (length : ∀ i, (paths i).length = w) :
    let M := ∑ i, (paths i).length
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ half k, localOrderAdmissible half k paths → localOrderAdmissible half k kept) ∧
      M ≤ 2 * (∑ i, (kept i).length) ∧ frozenListCaps n p M kept := by
  have rowMass : (∑ i, (paths i).length) = p * w := by simp [length]
  have vertexMass : (∑ i, (paths i).length) = n * d := by
    calc
      _ = ∑ i, (paths i).toFinset.card := by simp [List.toFinset_card_of_nodup, simple]
      _ = ∑ x, (occurrences (fun i => (paths i).toFinset) x).card := (sum_occurrences _).symm
      _ = _ := by simp [degree]
  have averageBounds (q k : ℕ) (positive : 0 < q) :
      ((q * k : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ 4 * ((q * k : ℕ) : ℝ) / (q : ℝ) := by
    have amount : 0 ≤ (q : ℝ) * (k : ℝ) := by positivity
    have qPos : 0 < (q : ℝ) := by exact_mod_cast positive
    rw [Nat.cast_mul]
    exact ⟨(div_le_iff₀ (by positivity)).2 (by nlinarith),
      (le_div_iff₀ qPos).2 (by nlinarith)⟩
  apply exists_frozen_balanced_intersection_repair_of_closed_blocks paths simple cover
  · dsimp only
    intro x
    rw [vertexMass, degree]
    exact averageBounds n d (by have := x.isLt; omega)
  · dsimp only
    intro i
    rw [rowMass, length]
    exact averageBounds p w (by have := i.isLt; omega)

/-- Biregular input automatically meets the required lower margin and
upper bounds at the original averages, including empty label sets. -/
theorem exists_frozen_biregular_intersection_repair_of_no_incidence_hexagon {n p d w : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : NoIncidenceHexagon paths)
    (degree : ∀ x, (occurrences (fun i => (paths i).toFinset) x).card = d)
    (length : ∀ i, (paths i).length = w) :
    let M := ∑ i, (paths i).length
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ half k, localOrderAdmissible half k paths → localOrderAdmissible half k kept) ∧
      M ≤ 2 * (∑ i, (kept i).length) ∧ frozenListCaps n p M kept :=
  exists_frozen_biregular_intersection_repair_of_closed_blocks paths simple
    free.rectangleBlockCover degree length

private def closedBlockCycleRows : Fin 5 → List (Fin 4) :=
  ![[0, 1], [1, 0], [1, 2], [2, 3], [3, 1]]

private instance (r : Fin 5) (x y : Fin 4) :
    Decidable (SourceAudit.BeforeIn closedBlockCycleRows r x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem closedBlockCycleRows_fullFree (cutoff : ℕ) :
    BridgeFree (SourceAudit.BeforeIn closedBlockCycleRows) cutoff := by
  have outgoing : ∀ (r s : Fin 5) (x y z : Fin 4), x ≠ 1 →
      SourceAudit.BeforeIn closedBlockCycleRows r x y →
      SourceAudit.BeforeIn closedBlockCycleRows s x z → r = s := by decide +kernel
  have incoming : ∀ (r s : Fin 5) (x y z : Fin 4), x = 1 →
      SourceAudit.BeforeIn closedBlockCycleRows r x y →
      SourceAudit.BeforeIn closedBlockCycleRows s z y → r = s := by decide +kernel
  intro k _
  refine ⟨fun b => ?_⟩
  by_cases root : b.vertex 0 = 1
  · have last := b.arcStep (Fin.last k)
    exact b.river_ne_arc (Fin.last k) (incoming _ _ _ _ _ root b.riverStep last)
  · exact b.river_ne_arc 0 (outgoing _ _ _ _ _ root b.riverStep (b.arcStep 0))

/-- A full-bridge-free example has an incidence six-cycle and an actual
rectangle. One deletion is necessary and sufficient for unique
intersections, so the repair retains nine of ten incidences. -/
theorem exists_nine_incidence_optimum_with_closed_blocks_and_six_cycle :
    ∃ paths kept : Fin 5 → List (Fin 4),
      (∀ i, (paths i).Nodup) ∧ (∀ cutoff, BridgeFree (SourceAudit.BeforeIn paths) cutoff) ∧
      IncidenceRectangleBlockCover paths ∧ (commonVertexPairRectangles paths).Nonempty ∧
      ¬ NoIncidenceHexagon paths ∧
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      (∑ i, (paths i).length) = 10 ∧ (∑ i, (kept i).length) = 9 ∧
      (∀ candidate : Fin 5 → List (Fin 4), (∀ i, (candidate i).Sublist (paths i)) →
        (∀ ⦃i j x y⦄, i ≠ j → x ∈ candidate i → x ∈ candidate j →
          y ∈ candidate i → y ∈ candidate j → x = y) →
        (∑ i, (candidate i).length) ≤ 9) := by
  let kept : Fin 5 → List (Fin 4) := ![[0, 1], [1], [1, 2], [2, 3], [3, 1]]
  have small : ∀ (i j : Fin 5), i ≠ j →
      ((kept i).toFinset ∩ (kept j).toFinset).card ≤ 1 := by decide +kernel
  have unique (i j : Fin 5) (x y : Fin 4) (ij : i ≠ j)
      (xi : x ∈ kept i) (xj : x ∈ kept j) (yi : y ∈ kept i) (yj : y ∈ kept j) : x = y :=
    card_le_one_iff.mp (small i j ij)
      (mem_inter.mpr ⟨List.mem_toFinset.mpr xi, List.mem_toFinset.mpr xj⟩)
      (mem_inter.mpr ⟨List.mem_toFinset.mpr yi, List.mem_toFinset.mpr yj⟩)
  have rect : commonVertexPairRectangle (0 : Fin 5) 1 (0 : Fin 4) 1 ∈
      commonVertexPairRectangles closedBlockCycleRows :=
    commonVertexPairRectangle_mem (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  refine ⟨closedBlockCycleRows, kept, by decide +kernel, closedBlockCycleRows_fullFree,
    incidenceRectangleBlockCover_of_support_at_most_two closedBlockCycleRows (by decide +kernel),
    ⟨_, rect⟩, ?_, by decide +kernel, fun _ _ _ _ => unique _ _ _ _,
    by decide +kernel, by decide +kernel, ?_⟩
  · intro free
    exact @free 2 3 4 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro candidate sub unique
    obtain ⟨mask, supported, equal⟩ := exists_supported_erasePieceIncidences_eq_of_sublist
      closedBlockCycleRows candidate (by decide +kernel) sub
    have hit := hits_commonVertexPairRectangles_of_unique_erased closedBlockCycleRows mask
      (by rw [equal]; exact @unique)
    have nonzero : 0 < mask.card :=
      card_pos.mpr ((hit _ rect).mono inter_subset_right)
    have counts := erasePieceIncidences_mass_add_loss (pieces := closedBlockCycleRows)
      (by decide +kernel) univ mask
    rw [equal, inter_eq_right.mpr supported,
      show (∑ i, (closedBlockCycleRows i).length) = 10 by decide +kernel] at counts
    omega

private def mixedRectangleRows : Fin 3 → List (Fin 3) :=
  ![[1, 0], [0, 1, 2], [2, 1]]

private instance (r : Fin 3) (x y : Fin 3) :
    Decidable (SourceAudit.BeforeIn mixedRectangleRows r x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem mixedRectangleRows_fullFree (cutoff : ℕ) :
    BridgeFree (SourceAudit.BeforeIn mixedRectangleRows) cutoff := by
  have parallel : ∀ (r s : Fin 3) (x y : Fin 3),
      SourceAudit.BeforeIn mixedRectangleRows r x y →
      SourceAudit.BeforeIn mixedRectangleRows s x y → r = s := by decide +kernel
  have triangle : ∀ (r a b : Fin 3) (x y z : Fin 3),
      (r ≠ a ∧ r ≠ b ∧ a ≠ b) ∧ SourceAudit.BeforeIn mixedRectangleRows r x z ∧
      SourceAudit.BeforeIn mixedRectangleRows a x y ∧
      SourceAudit.BeforeIn mixedRectangleRows b y z → False := by decide +kernel
  intro k _
  refine ⟨fun bridge => ?_⟩
  have small := Fintype.card_le_of_injective bridge.vertex bridge.distinctVertices
  simp only [Fintype.card_fin] at small
  have limit : k ≤ 1 := by omega
  interval_cases k
  · exact bridge.river_ne_arc 0 (parallel _ _ _ _ bridge.riverStep (bridge.arcStep 0))
  · exact triangle _ _ _ _ _ _
      ⟨⟨bridge.river_ne_arc 0, bridge.river_ne_arc 1,
         fun equal => (by decide : (0 : Fin 2) ≠ 1) (bridge.distinctArcs equal)⟩,
       bridge.riverStep, bridge.arcStep 0, bridge.arcStep 1⟩

/-- Full bridge exclusion does not imply the closed-rectangle-block
condition, even when every bridge size is excluded. -/
theorem exists_full_bridgeFree_without_closed_rectangle_blocks :
    ∃ paths : Fin 3 → List (Fin 3),
      (∀ i, (paths i).Nodup) ∧ (∀ cutoff, BridgeFree (SourceAudit.BeforeIn paths) cutoff) ∧
      ¬ IncidenceRectangleBlockCover paths := by
  refine ⟨mixedRectangleRows, by decide +kernel, mixedRectangleRows_fullFree, ?_⟩
  intro cover
  have aligned := cover.rectanglesAligned (i := 1) (x := 1) (by decide)
  have either := @aligned 0 2 0 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬ ((0 : Fin 3) = 2 ∨ (0 : Fin 3) = 2)) either

private theorem reverse_step_on_shared_pair {I V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} (two : HalfBridgeFree (SourceAudit.BeforeIn paths) 2)
    {i j : I} {x y : V} (ij : i ≠ j) (step : SourceAudit.BeforeIn paths i x y)
    (xj : x ∈ paths j) (yj : y ∈ paths j) : SourceAudit.BeforeIn paths j y x := by
  rcases listBefore_total xj yj (listBefore_ne step) with forward | backward
  · exact (no_parallel_list_steps two le_rfl ij step forward).elim
  · exact backward

/-- Two rectangles sharing only one row and one vertex force either a
full three-bridge or a directed triangle on three distinct rows. -/
theorem mixed_rectangle_three_bridge_or_row_triangle {n p : ℕ}
    {paths : Fin p → List (Fin n)} (two : HalfBridgeFree (SourceAudit.BeforeIn paths) 2)
    {i j k : Fin p} {x y z : Fin n}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xi : x ∈ paths i) (xj : x ∈ paths j) (xk : x ∈ paths k)
    (yi : y ∈ paths i) (yj : y ∈ paths j) (zi : z ∈ paths i) (zk : z ∈ paths k) :
    Nonempty (Bridge (SourceAudit.BeforeIn paths) 1) ∨ Nonempty (DirectedRowTriangle paths) := by
  rcases listBefore_total xi yi xy with xyStep | yxStep <;>
    rcases listBefore_total xi zi xz with xzStep | zxStep
  · have reverseY := reverse_step_on_shared_pair two ij xyStep xj yj
    have reverseZ := reverse_step_on_shared_pair two ik xzStep xk zk
    rcases listBefore_total yi zi yz with yzStep | zyStep
    · exact Or.inl ⟨threeListBridge ik ij.symm jk yzStep reverseZ reverseY⟩
    · exact Or.inl ⟨threeListBridge ij ik.symm jk.symm zyStep reverseY reverseZ⟩
  · have zyStep : SourceAudit.BeforeIn paths i z y := ⟨zi, yi, zxStep.2.2.trans xyStep.2.2⟩
    exact Or.inr ⟨DirectedRowTriangle.ofSteps ij ik jk zyStep
      (reverse_step_on_shared_pair two ij xyStep xj yj)
      (reverse_step_on_shared_pair two ik zxStep zk xk)⟩
  · have yzStep : SourceAudit.BeforeIn paths i y z := ⟨yi, zi, yxStep.2.2.trans xzStep.2.2⟩
    exact Or.inr ⟨DirectedRowTriangle.ofSteps ik ij jk.symm yzStep
      (reverse_step_on_shared_pair two ik xzStep xk zk)
      (reverse_step_on_shared_pair two ij yxStep yj xj)⟩
  · have reverseY := reverse_step_on_shared_pair two ij yxStep yj xj
    have reverseZ := reverse_step_on_shared_pair two ik zxStep zk xk
    rcases listBefore_total yi zi yz with yzStep | zyStep
    · exact Or.inl ⟨threeListBridge ij.symm jk.symm ik.symm reverseY yzStep reverseZ⟩
    · exact Or.inl ⟨threeListBridge ik.symm jk ij.symm reverseZ zyStep reverseY⟩

/-- Excluding full three-bridges and directed triangles on three rows
ensures all rectangles are covered by closed blocks. -/
theorem incidenceRectangleBlockCover_of_full_three_and_no_row_triangle {n p : ℕ}
    {paths : Fin p → List (Fin n)}
    (full : BridgeFree (SourceAudit.BeforeIn paths) 3)
    (triangleFree : IsEmpty (DirectedRowTriangle paths)) :
    IncidenceRectangleBlockCover paths := by
  apply IncidenceRectanglesAligned.rectangleBlockCover
  intro i x xi j k y z ij ik xy xz xj xk yi yj zi zk
  have two : HalfBridgeFree (SourceAudit.BeforeIn paths) 2 :=
    fun _ small => full.halfFree (small.trans (by decide))
  by_contra! different
  rcases mixed_rectangle_three_bridge_or_row_triangle two ij ik different.1 xy xz
    different.2 xi xj xk yi yj zi zk with hasBridge | hasTriangle
  · obtain ⟨bridge⟩ := hasBridge
    exact (full (k := 1) (by decide)).false bridge
  · obtain ⟨triangle⟩ := hasTriangle
    exact triangleFree.false triangle

/-- Without directed comparison triangles, two rectangles meeting at a
corner must have the same other vertex, since both directions of each
repeated pair occur in the input. This gives closed blocks under the
half-two condition, including systems with full three-bridges. -/
theorem incidenceRectangleBlockCover_of_no_directed_comparison_triangle {n p : ℕ}
    {paths : Fin p → List (Fin n)}
    (two : HalfBridgeFree (SourceAudit.BeforeIn paths) 2)
    (triangleFree : NoDirectedComparisonTriangle paths) :
    IncidenceRectangleBlockCover paths := by
  apply IncidenceRectanglesAligned.rectangleBlockCover
  intro i x xi j k y z ij ik xy xz xj xk yi yj zi zk
  have both {r : Fin p} {v : Fin n} (ir : i ≠ r) (xv : x ≠ v)
      (vi : v ∈ paths i) (xr : x ∈ paths r) (vr : v ∈ paths r) :
      (∃ a, SourceAudit.BeforeIn paths a x v) ∧ ∃ b, SourceAudit.BeforeIn paths b v x := by
    rcases listBefore_total xi vi xv with forward | backward
    · exact ⟨⟨i, forward⟩, ⟨r, reverse_step_on_shared_pair two ir forward xr vr⟩⟩
    · exact ⟨⟨r, reverse_step_on_shared_pair two ir backward vr xr⟩, ⟨i, backward⟩⟩
  apply Or.inr
  by_contra yz
  obtain ⟨⟨_, xyStep⟩, ⟨_, yxStep⟩⟩ := both ij xy yi xj yj
  obtain ⟨⟨_, xzStep⟩, ⟨_, zxStep⟩⟩ := both ik xz zi xk zk
  rcases listBefore_total yi zi yz with yzStep | zyStep
  · exact triangleFree xyStep yzStep zxStep
  · exact triangleFree xzStep zyStep yxStep

/-- Closed rectangle blocks give a sublist repair that keeps at least
half the total mass and preserves both interval tests when they hold
on the input. -/
theorem exists_interval_safe_repair_of_closed_blocks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (cover : IncidenceRectangleBlockCover paths) (safe : HalfSixIntervalTrianglesSafe paths) :
    ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (paths i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
        y ∈ kept i → y ∈ kept j → x = y) ∧
      HalfSixIntervalTrianglesSafe kept ∧
      (∑ i, (paths i).length) ≤ 2 * (∑ i, (kept i).length) := by
  obtain ⟨kept, sub, unique, rows, _, _⟩ :=
    exists_optimal_balanced_intersection_repair_of_closed_blocks paths simple cover
  refine ⟨kept, sub, @unique, ?_, ?_⟩
  · exact safe.of_projection (OrderIso.refl (Fin p)).toOrderEmbedding id
      (fun {i _ _} => listBefore_of_sublist (simple i) (sub i))
  · rw [mul_sum]
    exact sum_le_sum fun i _ => rows i

/-- With closed rectangle blocks and the two interval tests on the
input, the half-six cleaner uses both original budgets and output
averages at loss factor 784. -/
theorem regularization_list_output_average_half_six_of_closed_blocks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (cover : IncidenceRectangleBlockCover paths) (safe : HalfSixIntervalTrianglesSafe paths)
    (free : HalfBridgeFree (SourceAudit.BeforeIn paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (SourceAudit.BeforeIn clean) 6 ∧
      M ≤ 784 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨kept, sub, unique, keptSafe, retained⟩ :=
    exists_interval_safe_repair_of_closed_blocks paths simple cover safe
  exact regularization_list_output_average_half_six_of_triangle_interval_repair
    paths kept simple free sub (fun {i j x y} => @unique i j x y) keptSafe hn hp dense long retained

/-- The distinct nonempty output version of the closed-block cleaner
has loss factor 14112. -/
theorem regularization_literal_output_average_half_six_of_closed_blocks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (cover : IncidenceRectangleBlockCover paths) (safe : HalfSixIntervalTrianglesSafe paths)
    (free : HalfBridgeFree (SourceAudit.BeforeIn paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (SourceAudit.BeforeIn clean) 6 ∧ M ≤ 14112 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨kept, sub, unique, keptSafe, retained⟩ :=
    exists_interval_safe_repair_of_closed_blocks paths (fun i => (valid i).2) cover safe
  exact regularization_literal_output_average_half_six_of_triangle_interval_repair
    paths kept distinct valid free sub (fun {i j x y} => @unique i j x y) keptSafe hn hp dense retained

end OnlineReachabilityPreservers
