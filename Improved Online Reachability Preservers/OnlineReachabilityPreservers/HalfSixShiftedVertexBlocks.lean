import OnlineReachabilityPreservers.HalfSixRankedVertexBlocks
import OnlineReachabilityPreservers.HalfSixTerminalBlockTest
import OnlineReachabilityPreservers.ShiftedBlockBound

/-! Shift degree blocks while retaining the half-six cutoff. -/

namespace OnlineReachabilityPreservers

open Finset

section VertexBlocks

variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
local notation "Before" => SourceAudit.BeforeIn

/-- The number of earlier rows containing an original vertex. -/
def listVertexArrivalRank (paths : I → List V) (i : I) (v : V) : ℕ :=
  (predecessors (occurrences (fun j => (paths j).toFinset) v) i).card

/-- Assign a separate block offset to each vertex. -/
def shiftedListVertexPaths (paths : I → List V) (D : ℕ) (shift : V → ℕ) (i : I) :
    List (V × ℕ) :=
  (paths i).map fun v => (v, (listVertexArrivalRank paths i v + shift v) / D)

/-- The membership test needs only the original occurrence and its block. -/
theorem mem_shiftedListVertexPaths {paths : I → List V} {D : ℕ} {shift : V → ℕ} {i : I}
    {v : V} {k : ℕ} : (v,k) ∈ shiftedListVertexPaths paths D shift i ↔
      v ∈ paths i ∧ (listVertexArrivalRank paths i v + shift v) / D = k := by
  simp [shiftedListVertexPaths]

/-- An occupied predecessor index is below the vertex degree. -/
theorem listVertexArrivalRank_lt_degree {paths : I → List V} {i : I} {v : V}
    (on : v ∈ paths i) :
    listVertexArrivalRank paths i v < (occurrences (fun j => (paths j).toFinset) v).card := by
  let rows := occurrences (fun j => (paths j).toFinset) v
  have rowMem : i ∈ rows := mem_occurrences.mpr (List.mem_toFinset.mpr on)
  change (predecessors rows i).card < rows.card
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun eq => ?_⟩
  have impossible : i ∈ predecessors rows i := eq.symm ▸ rowMem
  have both : i ∈ rows ∧ i < i := by
    simpa only [predecessors, mem_filter] using impossible
  exact (lt_irrefl i) both.2

/-- A shifted block holds at most its width many incident rows. -/
theorem shiftedListVertexPaths_degree_le (paths : I → List V) (D : ℕ) (shift : V → ℕ)
    (positive : 0 < D) (w : V × ℕ) :
    (occurrences (fun i => (shiftedListVertexPaths paths D shift i).toFinset) w).card ≤ D := by
  classical
  obtain ⟨v,k⟩ := w
  let on := occurrences (fun i => (shiftedListVertexPaths paths D shift i).toFinset) (v,k)
  let old := occurrences (fun i => (paths i).toFinset) v
  let slot (i : I) := listVertexArrivalRank paths i v + shift v
  have ranks {i : I} (h : i ∈ on) : i ∈ old ∧ slot i / D = k := by
    have entry : (v,k) ∈ shiftedListVertexPaths paths D shift i :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun j : I =>
        (shiftedListVertexPaths paths D shift j).toFinset)).mp h)
    obtain ⟨present, rank⟩ := mem_shiftedListVertexPaths.mp entry
    exact ⟨mem_occurrences.mpr (List.mem_toFinset.mpr present), rank⟩
  calc
    on.card ≤ (range D).card := by
      apply card_le_card_of_injOn (fun i => slot i % D)
      · exact fun i _ => mem_range.mpr (Nat.mod_lt _ positive)
      · intro i hi j hj same
        change slot i % D = slot j % D at same
        obtain ⟨iOld, iRank⟩ := ranks hi
        obtain ⟨jOld, jRank⟩ := ranks hj
        have eq : slot i = slot j := calc
          slot i = slot i % D + D * (slot i / D) := (Nat.mod_add_div _ _).symm
          _ = slot j % D + D * (slot j / D) := by rw [same, iRank, jRank]
          _ = slot j := Nat.mod_add_div _ _
        exact predecessor_count_injective old iOld jOld (Nat.add_right_cancel eq)
    _ = D := card_range D

/-- Arrival-monotone shifted blocks preserve half-six exclusion as soon
as every backward terminal keeps its river and final prefix arc in the
same block. -/
theorem shiftedListVertexPaths_halfFree_six_of_terminal_pairs {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (D : ℕ) (shift : V → ℕ)
    (keeps : ∀ v (p : HalfSixTerminalPattern paths v), p.cycle 2 < p.cycle 0 →
      (listVertexArrivalRank paths p.triangle.river v + shift v)/D =
        (listVertexArrivalRank paths (p.triangle.arc 1) v + shift v)/D) :
    HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 6 := by
  let assigned (i : I) (v : V) := (listVertexArrivalRank paths i v + shift v)/D
  have monotone (v : V) : Monotone (fun i => assigned i v) := fun _ _ eq =>
    Nat.div_le_div_right (Nat.add_le_add_right (predecessor_count_mono _ eq) _)
  exact rankedListVertexPaths_halfFree_six_of_terminal_joins simple free (fun {_ _ _ _} => unique)
    assigned monotone (fun v p back _ _ => (keeps v p back).symm)

/-- Only distinct predecessor intervals of backward terminal patterns
are needed when choosing the shift at a vertex. -/
noncomputable def backwardTerminalRankIntervals (paths : I → List V) (v : V) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((univ : Finset (I × I)).filter (fun pair =>
    ∃ p : HalfSixTerminalPattern paths v, p.cycle 2 < p.cycle 0 ∧
      pair.1 = p.triangle.river ∧ pair.2 = p.triangle.arc 1)).image
    (fun pair => (listVertexArrivalRank paths pair.1 v, listVertexArrivalRank paths pair.2 v))

/-- The shifts that cut any of the designated predecessor intervals. -/
noncomputable def backwardTerminalForbiddenShifts (paths : I → List V) (v : V) (D : ℕ) :
    Finset ℕ :=
  ((backwardTerminalRankIntervals paths v).biUnion fun pair => Ioc pair.1 pair.2).image (shiftAtBoundary D)

/-- If each vertex of degree greater than the cap admits a shift keeping
its terminal intervals together, choose the shifts independently. -/
theorem exists_shiftedListVertexPaths_halfFree_six {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    {D : ℕ} (positive : 0 < D)
    (room : ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
      (backwardTerminalForbiddenShifts paths v D).card < D) :
    ∃ shift : V → ℕ, (∀ v, shift v < D) ∧
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D → shift v = 0) ∧
      HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 6 := by
  classical
  have hasShift (v : V) : ∃ s < D,
      ((occurrences (fun i => (paths i).toFinset) v).card ≤ D → s = 0) ∧
      ∀ (p : HalfSixTerminalPattern paths v), p.cycle 2 < p.cycle 0 →
        (listVertexArrivalRank paths p.triangle.river v + s)/D =
          (listVertexArrivalRank paths (p.triangle.arc 1) v + s)/D := by
    by_cases low : (occurrences (fun i => (paths i).toFinset) v).card ≤ D
    · refine ⟨0, positive, fun _ => rfl, fun p _ => ?_⟩
      have last : v ∈ paths (p.triangle.arc 1) :=
        (congrArg (fun z => z ∈ paths (p.triangle.arc 1)) p.terminal).mp (p.triangle.arcStep 1).2.1
      have river : v ∈ paths p.triangle.river :=
        (congrArg (fun z => z ∈ paths p.triangle.river) p.terminal).mp p.triangle.riverStep.2.1
      simp only [Nat.add_zero, Nat.div_eq_of_lt ((listVertexArrivalRank_lt_degree river).trans_le low),
        Nat.div_eq_of_lt ((listVertexArrivalRank_lt_degree last).trans_le low)]
    have ordered : ∀ pair ∈ backwardTerminalRankIntervals paths v, pair.1 ≤ pair.2 := by
      intro pair member
      obtain ⟨rows, on, rfl⟩ := mem_image.mp member
      obtain ⟨p, _, r, a⟩ := (mem_filter.mp on).2
      dsimp only
      rw [r,a]
      exact predecessor_count_mono _ (le_of_not_gt (free (by decide) p.triangle))
    obtain ⟨s, hs, keeping⟩ := (exists_block_shift_iff_boundary_image_small
      (backwardTerminalRankIntervals paths v) Prod.fst Prod.snd positive ordered).mpr
      (room v (Nat.lt_of_not_ge low))
    refine ⟨s, hs, fun h => (low h).elim, fun p back => ?_⟩
    exact keeping _ (mem_image.mpr ⟨(p.triangle.river, p.triangle.arc 1),
      mem_filter.mpr ⟨mem_univ _, p, back, rfl, rfl⟩, rfl⟩)
  choose shift fit noShift keeps using hasShift
  exact ⟨shift, fit, noShift, shiftedListVertexPaths_halfFree_six_of_terminal_pairs simple free
    (fun {_ _ _ _} => unique) D shift keeps⟩

/-- If low-degree vertices use zero shift, the number of used copies
exceeds the original support by at most twice the incidence mass
divided by the width. -/
theorem shiftedListVertexPaths_support_charge [Fintype V] (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup) {D : ℕ} (positive : 0 < D) (shift : V → ℕ)
    (fit : ∀ v, shift v < D)
    (noShift : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D → shift v = 0) :
    D * (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card ≤
      D * (univ.biUnion fun i => (paths i).toFinset).card + 2*(∑ i, (paths i).length) := by
  classical
  let used : Finset V := univ.biUnion fun i => (paths i).toFinset
  let deg (v : V) := (occurrences (fun i => (paths i).toFinset) v).card
  let count (v : V) := (deg v - 1 + shift v) / D + 1
  let labels (v : V) := (range (count v)).image fun k => (v,k)
  have within : (univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset) ⊆
      used.biUnion labels := by
    intro val member
    obtain ⟨v,k⟩ := val
    obtain ⟨i, _, on⟩ := mem_biUnion.mp member
    obtain ⟨present, rank⟩ := mem_shiftedListVertexPaths.mp (List.mem_toFinset.mp on)
    have less := listVertexArrivalRank_lt_degree present
    change listVertexArrivalRank paths i v < deg v at less
    have fitCount : k < count v := by
      rw [← rank]
      apply Nat.lt_succ_of_le
      exact Nat.div_le_div_right (Nat.add_le_add_right (by omega : listVertexArrivalRank paths i v ≤ deg v - 1) _)
    exact mem_biUnion.mpr ⟨v, mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr present⟩,
      mem_image.mpr ⟨k, mem_range.mpr fitCount, rfl⟩⟩
  have perVertex (v : V) : D * count v ≤ D + 2*deg v := by
    by_cases low : deg v ≤ D
    · have small : deg v - 1 < D := by omega
      simp only [count, noShift v low, Nat.add_zero, Nat.div_eq_of_lt small, Nat.zero_add, Nat.mul_one]
      omega
    · have sh := fit v
      have mass := Nat.div_mul_le_self (deg v - 1 + shift v) D
      dsimp only [count]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm D]
      omega
  have degreeMass : (∑ v ∈ used, deg v) ≤ ∑ i, (paths i).length := calc
    _ ≤ ∑ v, deg v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp only [deg, sum_occurrences, List.toFinset_card_of_nodup (simple _)]
  calc
    _ ≤ D * (used.biUnion labels).card := Nat.mul_le_mul_left _ (card_le_card within)
    _ ≤ D * (∑ v ∈ used, count v) := Nat.mul_le_mul_left _ <|
      card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le.trans_eq (card_range _))
    _ = ∑ v ∈ used, D * count v := mul_sum ..
    _ ≤ ∑ v ∈ used, (D + 2*deg v) := sum_le_sum fun v _ => perVertex v
    _ = D * used.card + 2*(∑ v ∈ used, deg v) := by
      rw [sum_add_distrib, mul_sum]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ degreeMass) _

/-- The forbidden-shift tests and a support charge give a shifted vertex
split within the vertex budget, retaining every incidence and the
original rows. -/
theorem exists_shiftedListVertexPaths_halfFree_six_within_budget [Fintype V] {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    {D n : ℕ} (positive : 0 < D)
    (room : ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
      (backwardTerminalForbiddenShifts paths v D).card < D)
    (budget : D * (univ.biUnion fun i => (paths i).toFinset).card +
      2*(∑ i, (paths i).length) ≤ D*n) :
    ∃ shift : V → ℕ, let copies := shiftedListVertexPaths paths D shift
      (∀ i, (copies i).Nodup ∧ (copies i).length = (paths i).length) ∧
        (∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤ D) ∧
        (univ.biUnion fun i => (copies i).toFinset).card ≤ n ∧
        HalfBridgeFree (Before copies) 6 := by
  obtain ⟨shift, fit, noShift, safe⟩ := exists_shiftedListVertexPaths_halfFree_six
    simple free (fun {_ _ _ _} => unique) positive room
  refine ⟨shift, ?_, shiftedListVertexPaths_degree_le paths D shift positive,
    Nat.le_of_mul_le_mul_left ((shiftedListVertexPaths_support_charge paths simple positive
      shift fit noShift).trans budget) positive, safe⟩
  intro i
  exact ⟨(simple i).map (fun _ _ eq => congrArg Prod.fst eq), List.length_map _⟩

end VertexBlocks

local notation "Before" => SourceAudit.BeforeIn

/-- Index only the labels that occur in the rows. -/
noncomputable def indexListPathsOnOccupied {W : Type*} [DecidableEq W] {p : ℕ}
    (rows : Fin p → List W) (i : Fin p) :
    List (Fin (univ.biUnion fun j => (rows j).toFinset).card) :=
  let A : Finset W := univ.biUnion fun j => (rows j).toFinset
  let code := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  (rows i).attach.map fun x =>
    code ⟨x.val,mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr x.property⟩⟩

/-- Indexing an occupied alphabet preserves row lengths, upper degree bounds, and
half-bridge exclusion. -/
theorem indexListPathsOnOccupied_halfFree_spec {W : Type*} [DecidableEq W] {p D k : ℕ}
    (rows : Fin p → List W) (simple : ∀ i, (rows i).Nodup)
    (safe : HalfBridgeFree (Before rows) k)
    (degrees : ∀ w, (occurrences (fun i => (rows i).toFinset) w).card ≤ D) :
    let indexed := indexListPathsOnOccupied rows
    (∀ i, (indexed i).Nodup ∧ (indexed i).length = (rows i).length) ∧
      HalfBridgeFree (Before indexed) k ∧
      ∀ x, (occurrences (fun i => (indexed i).toFinset) x).card ≤ D := by
  classical
  let A : Finset W := univ.biUnion fun i => (rows i).toFinset
  let code := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let unlabel (x : Fin A.card) : W := (code.symm x).val
  let indexed := indexListPathsOnOccupied rows
  have project (i : Fin p) : (indexed i).map unlabel = rows i := by
    simp only [indexed,indexListPathsOnOccupied,List.map_map,Function.comp_def,unlabel,code,A,
      Equiv.symm_apply_apply,List.attach_map_subtype_val]
  have newSimple (i : Fin p) : (indexed i).Nodup :=
    List.Nodup.of_map unlabel ((project i).symm ▸ simple i)
  have newLength (i : Fin p) : (indexed i).length = (rows i).length := by
    have count := congrArg List.length (project i)
    rw [List.length_map] at count
    exact count
  have newDegree (x : Fin A.card) :
      (occurrences (fun i => (indexed i).toFinset) x).card ≤ D := by
    apply le_trans _ (degrees (unlabel x))
    apply card_le_card
    intro i on
    have xOn : x ∈ indexed i := List.mem_toFinset.mp
      ((mem_occurrences (marks := fun j : Fin p => (indexed j).toFinset)).mp on)
    have inRow : unlabel x ∈ (indexed i).map unlabel := List.mem_map_of_mem xOn
    rw [project i] at inRow
    exact mem_occurrences.mpr (List.mem_toFinset.mpr inRow)
  have newSafe : HalfBridgeFree (Before indexed) k := by
    intro j hj b early
    let unindexed := b.mapVertices unlabel (Subtype.val_injective.comp code.symm.injective)
      (fun i _ _ step => by
        have mapped := listBefore_map unlabel ((project i).symm ▸ simple i) step
        rw [funext project] at mapped
        exact mapped)
    exact safe hj unindexed early
  exact ⟨fun i => ⟨newSimple i,newLength i⟩,newSafe,newDegree⟩

/-- Upper-capped rows over arbitrary copy labels can be restricted and
peeled once the occupied support satisfies the stated ratio. -/
theorem regularization_list_frozen_half_of_copied_rows_ratio {W : Type*} [DecidableEq W] {n p k retention vNum vDen : ℕ}
    (copies : Fin p → List W) (simple : ∀ i, (copies i).Nodup)
    (safe : HalfBridgeFree (Before copies) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (copies i).length) (long : p ≤ ∑ i, (copies i).length)
    (lengthCap : ∀ i, (copies i).length ≤ 4*(∑ j, (copies j).length)/p)
    (degrees : ∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤ 4*(∑ i, (copies i).length)/n)
    (ratioPositive : 0 < vDen) (ratioOrder : vNum ≤ vDen)
    (labels : vNum * (univ.biUnion fun i => (copies i).toFinset).card ≤ vDen * n)
    (enough : vDen * (retention + 2) ≤ 2 * vNum * retention) :
    let M := ∑ i, (copies i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) k ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let A : Finset W := univ.biUnion fun i => (copies i).toFinset
  let relabel := indexListPathsOnOccupied copies
  obtain ⟨valid,newSafe,newDegree⟩ := indexListPathsOnOccupied_halfFree_spec copies simple safe degrees
  let newSimple := fun i => (valid i).1
  let newLength := fun i => (valid i).2
  exact regularization_list_frozen_after_caps_with_ratios (half := true) (k := k) (retention := retention)
    (vNum := vNum) (vDen := vDen) (pNum := 1) (pDen := 1) relabel newSimple newSafe hn hp dense long
    ratioPositive (by decide) ratioOrder le_rfl (by simpa using labels) (by simp)
    (fun i => (newLength i).symm ▸ lengthCap i) newDegree (sum_congr rfl fun i _ => newLength i) (by simpa using enough)

/-- The occupied-support peeling lemma at half cutoff six. -/
theorem regularization_list_frozen_half_six_of_fitting_rows {W : Type*} [DecidableEq W] {n p : ℕ}
    (copies : Fin p → List W) (simple : ∀ i, (copies i).Nodup)
    (safe : HalfBridgeFree (Before copies) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (copies i).length) (long : p ≤ ∑ i, (copies i).length)
    (lengthCap : ∀ i, (copies i).length ≤ 4*(∑ j, (copies j).length)/p)
    (degrees : ∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤ 4*(∑ i, (copies i).length)/n)
    (labels : (univ.biUnion fun i => (copies i).toFinset).card ≤ n) :
    let M := ∑ i, (copies i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 2*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_half_of_copied_rows_ratio copies simple safe hn hp dense long
    lengthCap degrees (vNum := 1) (vDen := 1) (by decide) le_rfl
    (by simpa using labels) (by decide)

/-- A half-six-free shifted family fitting the vertex budget gives all
four original caps by peeling when the original length cap holds. -/
theorem regularization_list_frozen_half_six_of_fitting_vertex_shift {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (shift : Fin n → ℕ)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths paths (4*(∑ i, (paths i).length)/n) shift)) 6)
    (labels : (univ.biUnion fun i => (shiftedListVertexPaths paths (4*(∑ i, (paths i).length)/n)
      shift i).toFinset).card ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 2*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  have Dpos : 0 < D := Nat.div_pos (by dsimp [M] at *; omega) hn
  let copies := shiftedListVertexPaths paths D shift
  have simpleLength (i : Fin p) : (copies i).Nodup ∧ (copies i).length = (paths i).length :=
    ⟨(simple i).map (fun _ _ eq => congrArg Prod.fst eq), List.length_map _⟩
  have degrees := shiftedListVertexPaths_degree_le paths D shift Dpos
  have mass : (∑ i, (copies i).length) = M := sum_congr rfl fun i _ => (simpleLength i).2
  have length : ∀ i, (copies i).length ≤ 4*(∑ j, (copies j).length)/p := by
    intro i
    rw [mass, (simpleLength i).2]
    exact lengthCap i
  have degree : ∀ v, (occurrences (fun i => (copies i).toFinset) v).card ≤ 4*(∑ i, (copies i).length)/n := by
    intro v
    rw [mass]
    exact degrees v
  have result := regularization_list_frozen_half_six_of_fitting_rows copies
    (fun i => (simpleLength i).1) safe hn hp (mass.symm ▸ dense) (mass.symm ▸ long) length degree labels
  simpa only [mass] using result

/-- If the terminal shifts fit the support charge, keep the original
length cap and peel within both budgets. -/
theorem regularization_list_frozen_half_six_of_shifted_vertex_blocks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
        (backwardTerminalForbiddenShifts paths v D).card < D)
    (budget : let M := ∑ i, (paths i).length
      let D := 4*M/n
      D * (univ.biUnion fun i => (paths i).toFinset).card + 2*M ≤ D*n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 2*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have Dpos : 0 < 4*(∑ i, (paths i).length)/n := Nat.div_pos (by omega) hn
  obtain ⟨shift, _, _, labels, safe⟩ := exists_shiftedListVertexPaths_halfFree_six_within_budget
    simple free (fun {_ _ _ _} => unique) Dpos room budget
  exact regularization_list_frozen_half_six_of_fitting_vertex_shift
    paths simple shift hn hp dense long lengthCap safe labels

/-- The shifted-block criterion also gives a distinct nonempty witness
for distinct nonempty input. -/
theorem regularization_literal_frozen_half_six_of_shifted_vertex_blocks {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
        (backwardTerminalForbiddenShifts paths v D).card < D)
    (budget : let M := ∑ i, (paths i).length
      let D := 4*M/n
      D * (univ.biUnion fun i => (paths i).toFinset).card + 2*M ≤ D*n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,rows,oneToOne,nonempty,simple,safe,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => by
        obtain ⟨v,vFit,q,qFit,rows,simple,safe,retained,upper,caps⟩ :=
          regularization_list_frozen_half_six_of_shifted_vertex_blocks paths
            (fun i => (valid i).2) free (fun {_ _ _ _} => unique) hn hp dense long lengthCap room budget
        exact ⟨v,vFit,q,qFit,rows,simple,safe,retained.trans (by omega),upper,caps⟩)
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,simple i⟩,safe,lower,upper,caps⟩

namespace SourceAudit

private def fixtureShift (v : Fin 16) : ℕ := if v = 2 then 3 else 0

private def fixtureCopyLabel : Fin 9 → Fin 16 × ℕ :=
  ![(0,0), (1,0), (2,0), (2,1), (2,2), (3,0), (4,0), (5,0), (6,0)]

/-- Active labels for the width-four split that shifts only vertex two. -/
def shiftedTerminalRows (i : Fin 8) : List (Fin 9) :=
  ![[6,2], [0,3], [3,7], [3,8], [0,1], [1,3], [4,5], [5,6]] i

/-- All sixteen incidences in the eight-row fixture fit within the
original budgets and caps after shifting only the terminal. -/
theorem uniqueTerminalRows_shifted_width_four_cleaning :
    (9 : ℕ) ≤ 16 ∧ Function.Injective shiftedTerminalRows ∧
      (∀ i, shiftedTerminalRows i ≠ [] ∧ (shiftedTerminalRows i).Nodup) ∧
      (∑ i, (shiftedTerminalRows i).length) = ∑ i, (uniqueTerminalRows i).length ∧
      HalfBridgeFree (Before shiftedTerminalRows) 6 ∧ frozenListCaps 16 8 16 shiftedTerminalRows := by
  have maps (i : Fin 8) :
      (shiftedTerminalRows i).map fixtureCopyLabel =
        shiftedListVertexPaths uniqueTerminalRows 4 fixtureShift i := by
    fin_cases i <;> decide +kernel
  have labelInj : Function.Injective fixtureCopyLabel := by
    intro i j same
    exact (by decide +kernel : ∀ i j : Fin 9, fixtureCopyLabel i = fixtureCopyLabel j → i = j) i j same
  have stable : HalfBridgeFree (Before (shiftedListVertexPaths uniqueTerminalRows 4 fixtureShift)) 6 := by
    apply shiftedListVertexPaths_halfFree_six_of_terminal_pairs (fun i => (uniqueTerminalRows_widths.2.1 i).2)
      (uniqueTerminalRows_halfFree 6) (fun {_ _ _ _} => uniqueTerminalRows_unique)
    intro v p _
    obtain ⟨r,vPair,aPair⟩ := uniqueTerminalRows_terminal_pattern_pair p
    rw [vPair, aPair, r]
    decide +kernel
  have rowsSimple : ∀ i, shiftedTerminalRows i ≠ [] ∧ (shiftedTerminalRows i).Nodup := by decide +kernel
  have rowInj : Function.Injective shiftedTerminalRows := by
    intro i j same
    exact (by decide +kernel : ∀ i j : Fin 8, shiftedTerminalRows i = shiftedTerminalRows j → i=j) i j same
  refine ⟨by decide, rowInj, rowsSimple, by decide +kernel, ?_, ?_⟩
  · intro k hk b early
    let mapBridge := b.mapVertices fixtureCopyLabel labelInj (fun i _ _ step => by
      have before := listBefore_map fixtureCopyLabel ((rowsSimple i).2.map labelInj) step
      simpa only [maps] using before)
    exact stable hk mapBridge early
  · have degrees : ∀ v : Fin 9,
        1 ≤ (occurrences (fun i => (shiftedTerminalRows i).toFinset) v).card ∧
          (occurrences (fun i => (shiftedTerminalRows i).toFinset) v).card ≤ 4 := by
      decide +kernel
    have lengths : ∀ i : Fin 8, (shiftedTerminalRows i).length = 2 := by decide +kernel
    constructor
    · intro v
      obtain ⟨lower, upper⟩ := degrees v
      constructor
      · norm_num
        have one : (1 : ℝ) ≤ (occurrences (fun i => (shiftedTerminalRows i).toFinset) v).card := by
          exact_mod_cast lower
        exact (by norm_num : (1/4 : ℝ) ≤ 1).trans one
      · norm_num
        exact_mod_cast upper
    · intro i
      rw [lengths]
      norm_num

end SourceAudit

end OnlineReachabilityPreservers
