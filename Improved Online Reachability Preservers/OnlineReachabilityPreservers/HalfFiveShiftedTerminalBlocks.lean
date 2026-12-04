import OnlineReachabilityPreservers.HalfFiveTerminalRank
import OnlineReachabilityPreservers.HalfSixShiftedSupportExact

/-! Local collisions in shifted consecutive degree blocks. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Prod.Lex

section
variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
local notation "Before" => SourceAudit.BeforeIn

/-- A shift has a separated terminal and both equalities at that terminal.
The three remaining joins lie at other labels and need not survive. -/
def HalfFiveTerminalPattern.ShiftCollision {paths : I → List V} {v : V}
    (h : HalfFiveTerminalPattern paths v) (D s : ℕ) : Prop :=
  let block (i : I) := (listVertexArrivalRank paths i v + s)/D
  block (h.triangle.arc 1) = block h.outRow ∧
    block h.inRow = block h.triangle.river ∧
    block h.triangle.river < block (h.triangle.arc 1)

private theorem terminal_shift_mono (paths : I → List V) (v : V) (D s : ℕ) :
    Monotone (fun i => (listVertexArrivalRank paths i v + s)/D) :=
  fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right (predecessor_count_mono _ h) _)

/-- An interval of ranks is cut when one of its interior boundaries, including
the upper endpoint, lands on the shifted width grid. -/
noncomputable def terminalBoundaryShifts (D r a : ℕ) : Finset ℕ :=
  (Ioc r a).image (shiftAtBoundary D)

private theorem mem_terminalBoundaryShifts {D r a s : ℕ} (positive : 0 < D) (fit : s < D) :
    s ∈ terminalBoundaryShifts D r a ↔ (r+s)/D < (a+s)/D := by
  have eq := block_shift_keeps_intervals_iff ({()} : Finset Unit)
    (fun _ => r) (fun _ => a) positive
  by_cases ordered : r ≤ a
  · have iff : (r+s)/D = (a+s)/D ↔ s ∉ terminalBoundaryShifts D r a := by
      simpa [terminalBoundaryShifts] using eq (fun _ _ => ordered) fit
    have mono : (r+s)/D ≤ (a+s)/D := Nat.div_le_div_right (Nat.add_le_add_right ordered _)
    exact ⟨fun on => mono.lt_of_ne (fun same => (iff.mp same) on),
      fun lt => not_not.mp (fun off => lt.ne (iff.mpr off))⟩
  · have empty : Ioc r a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun t on => ordered ((mem_Ioc.mp on).1.le.trans (mem_Ioc.mp on).2)
    have mono : (a+s)/D ≤ (r+s)/D :=
      Nat.div_le_div_right (Nat.add_le_add_right (le_of_not_ge ordered) _)
    simp [terminalBoundaryShifts, empty, not_lt_of_ge mono]

/-- A terminal collision cuts its river-to-final interval and leaves both
pairs of ranks that must share a copy in the same respective blocks. -/
theorem HalfFiveTerminalPattern.shiftCollision_iff_boundary_sets {paths : I → List V} {v : V}
    (h : HalfFiveTerminalPattern paths v) {D s : ℕ} (positive : 0 < D) (fit : s < D) :
    let r := listVertexArrivalRank paths h.triangle.river v
    let f := listVertexArrivalRank paths (h.triangle.arc 1) v
    let a := listVertexArrivalRank paths h.inRow v
    let b := listVertexArrivalRank paths h.outRow v
    h.ShiftCollision D s ↔
      s ∈ terminalBoundaryShifts D r f \
        (terminalBoundaryShifts D a r ∪ terminalBoundaryShifts D (min b f) (max b f)) := by
  dsimp only [HalfFiveTerminalPattern.ShiftCollision]
  simp only [mem_sdiff, mem_union, not_or, mem_terminalBoundaryShifts positive fit]
  have pre := terminal_shift_mono paths v D s h.earlier.le
  dsimp only at pre
  generalize listVertexArrivalRank paths (h.triangle.arc 1) v = f
  generalize listVertexArrivalRank paths h.outRow v = b
  by_cases order : b ≤ f
  · rw [min_eq_left order, max_eq_right order]
    have bLe : (b+s)/D ≤ (f+s)/D := Nat.div_le_div_right (Nat.add_le_add_right order _)
    omega
  · have order' := le_of_not_ge order
    rw [min_eq_right order', max_eq_left order']
    have bLe : (f+s)/D ≤ (b+s)/D := Nat.div_le_div_right (Nat.add_le_add_right order' _)
    omega

/-- The offsets with no local terminal collision at this vertex. -/
noncomputable def halfFiveTerminalCollisionFreeShifts (paths : I → List V) (v : V) (D : ℕ) :
    Finset ℕ := by
  classical
  exact (range D).filter fun s => ∀ h : HalfFiveTerminalPattern paths v, ¬ h.ShiftCollision D s

theorem mem_halfFiveTerminalCollisionFreeShifts {paths : I → List V} {v : V} {D s : ℕ} :
    s ∈ halfFiveTerminalCollisionFreeShifts paths v D ↔
      s < D ∧ ∀ h : HalfFiveTerminalPattern paths v, ¬ h.ShiftCollision D s := by
  classical
  simp only [halfFiveTerminalCollisionFreeShifts, mem_filter, mem_range]

/-- Vertices already below the width need no shift. -/
theorem zero_mem_halfFiveTerminalCollisionFreeShifts {paths : I → List V} {v : V} {D : ℕ}
    (positive : 0 < D) (degree : (occurrences (fun i => (paths i).toFinset) v).card ≤ D) :
    0 ∈ halfFiveTerminalCollisionFreeShifts paths v D := by
  refine mem_halfFiveTerminalCollisionFreeShifts.mpr ⟨positive, fun h collision => ?_⟩
  have onFinal : v ∈ paths (h.triangle.arc 1) :=
    (congrArg (fun w => w ∈ paths (h.triangle.arc 1)) h.terminal).mp (h.triangle.arcStep 1).2.1
  have onRiver : v ∈ paths h.triangle.river :=
    (congrArg (fun w => w ∈ paths h.triangle.river) h.terminal).mp h.triangle.riverStep.2.1
  have a := (listVertexArrivalRank_lt_degree onFinal).trans_le degree
  have b := (listVertexArrivalRank_lt_degree onRiver).trans_le degree
  have impossible := collision.2.2
  simp only [Nat.add_zero, Nat.div_eq_of_lt a, Nat.div_eq_of_lt b, lt_self_iff_false] at impossible

/-- Preventing local collisions suffices before checking any other joins.
The choices of permitted shifts are therefore independent across vertices. -/
theorem shiftedListVertexPaths_halfFree_five_of_no_terminal_collisions {paths : I → List V}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (D : ℕ) (shift : V → ℕ)
    (safe : ∀ v (h : HalfFiveTerminalPattern paths v), ¬ h.ShiftCollision D (shift v)) :
    HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 5 := by
  let assigned (i : I) (v : V) := (listVertexArrivalRank paths i v + shift v)/D
  have lexSafe := (halfFiveRankedVertexCopies_halfFree_iff_no_realized_terminal_pattern
    simple free assigned).mpr (by
      intro v h realized
      exact safe v h ⟨realized.terminalJoin, realized.riverEnd,
        (terminal_shift_mono paths v D (shift v)
          (le_of_not_gt (free (by decide) h.triangle))).lt_of_ne realized.copiesApart.symm⟩)
  intro k small b early
  let transfer (x : V × ℕ) : V ×ₗ ℕ := toLex x
  have injective : Function.Injective transfer := toLex.injective
  have shape (i : I) : ((shiftedListVertexPaths paths D shift i).map transfer) =
      halfFiveRankedVertexCopies paths assigned i := by
    simp only [shiftedListVertexPaths, halfFiveRankedVertexCopies, List.map_map, Function.comp_def]
    rfl
  have step {i x y} (cmp : Before (shiftedListVertexPaths paths D shift) i x y) :
      Before (halfFiveRankedVertexCopies paths assigned) i (transfer x) (transfer y) := by
    have copiesSimple := halfFiveRankedVertexCopies_simple simple assigned i
    have projected := listBefore_map transfer ((shape i).symm ▸ copiesSimple) cmp
    simpa only [SourceAudit.BeforeIn, shape] using projected
  exact lexSafe small (b.mapVertices transfer injective (fun _ _ _ => step)) early

/-- Minimize the occupied support over the offsets passing the local
terminal test. Unused vertices need no local test. -/
theorem exists_minimum_shiftedListVertexPaths_halfFree_five
    {paths : I → List V} (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    {D : ℕ} (positive : 0 < D)
    (possible : ∀ v ∈ univ.biUnion (fun i => (paths i).toFinset),
      (halfFiveTerminalCollisionFreeShifts paths v D).Nonempty) :
    let allowed (v : V) := halfFiveTerminalCollisionFreeShifts paths v D
    let support (shift : V → ℕ) := (univ.biUnion fun i =>
      (shiftedListVertexPaths paths D shift i).toFinset).card
    ∃ shift : V → ℕ, (∀ v, shift v < D) ∧
      (∀ v ∈ univ.biUnion (fun i => (paths i).toFinset), shift v ∈ allowed v) ∧
      support shift = minimumShiftedVertexSupport paths D allowed ∧
      HalfBridgeFree (Before (shiftedListVertexPaths paths D shift)) 5 ∧
      ∀ other : V → ℕ, (∀ v, other v < D) →
        (∀ v ∈ univ.biUnion (fun i => (paths i).toFinset), other v ∈ allowed v) →
        support shift ≤ support other := by
  have fits (v : V) : halfFiveTerminalCollisionFreeShifts paths v D ⊆ range D :=
    fun s on => mem_range.mpr (mem_halfFiveTerminalCollisionFreeShifts.mp on).1
  obtain ⟨shift, fit, allowed, formula, minimal⟩ :=
    exists_minimum_shifted_vertex_support paths positive _ fits possible
  refine ⟨shift, fit, allowed, formula, ?_, minimal⟩
  apply shiftedListVertexPaths_halfFree_five_of_no_terminal_collisions simple free
  intro v h
  have on : v ∈ univ.biUnion (fun i => (paths i).toFinset) :=
    mem_biUnion.mpr ⟨h.inRow, mem_univ _, List.mem_toFinset.mpr h.inStep.2.1⟩
  exact (mem_halfFiveTerminalCollisionFreeShifts.mp (allowed v on)).2 h

end
local notation "Before" => SourceAudit.BeforeIn

private theorem half_five_frozen_of_minimum_shifted_support_ratio {n p retention vNum vDen : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v ∈ univ.biUnion (fun i => (paths i).toFinset),
        (halfFiveTerminalCollisionFreeShifts paths v D).Nonempty)
    (ratioPositive : 0 < vDen) (ratioOrder : vNum ≤ vDen)
    (budget : let D := 4*(∑ i, (paths i).length)/n
      vNum * minimumShiftedVertexSupport paths D (fun v => halfFiveTerminalCollisionFreeShifts paths v D) ≤
        vDen * n)
    (enough : vDen * (retention + 2) ≤ 2 * vNum * retention) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  have positive : 0 < D := (four_average_width hn dense).1
  obtain ⟨shift, _, _, count, safe, _⟩ :=
    exists_minimum_shiftedListVertexPaths_halfFree_five simple free positive room
  let copies := shiftedListVertexPaths paths D shift
  have simpleCopies (i : Fin p) : (copies i).Nodup :=
    (simple i).map (fun _ _ eq => congrArg Prod.fst eq)
  have sameLength (i : Fin p) : (copies i).length = (paths i).length := List.length_map _
  have sameMass : (∑ i, (copies i).length) = M := sum_congr rfl fun i _ => sameLength i
  have upperLength (i : Fin p) : (copies i).length ≤ 4*(∑ j, (copies j).length)/p := by
    rw [sameLength, sameMass]
    exact lengthCap i
  have upperDegree (v : Fin n × ℕ) :
      (occurrences (fun i => (copies i).toFinset) v).card ≤ 4*(∑ i, (copies i).length)/n := by
    rw [sameMass]
    exact shiftedListVertexPaths_degree_le paths D shift positive v
  have witness := regularization_list_frozen_half_of_copied_rows_ratio copies simpleCopies safe
    hn hp (sameMass.symm ▸ dense) (sameMass.symm ▸ long) upperLength upperDegree
    ratioPositive ratioOrder ((congrArg (vNum * ·) count).trans_le budget) enough
  simpa only [sameMass] using witness

/-- If the original path lengths fit and the least support of
the locally permitted offsets fits the original vertex budget, degree
copying and peeling retain at least half the incidences. -/
theorem regularization_list_frozen_half_five_of_minimum_shifted_support {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v ∈ univ.biUnion (fun i => (paths i).toFinset),
        (halfFiveTerminalCollisionFreeShifts paths v D).Nonempty)
    (budget : let D := 4*(∑ i, (paths i).length)/n
      minimumShiftedVertexSupport paths D (fun v => halfFiveTerminalCollisionFreeShifts paths v D) ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  half_five_frozen_of_minimum_shifted_support_ratio paths simple free hn hp dense long
    lengthCap room (vNum := 1) (vDen := 1) (by decide) le_rfl
    (by simpa only [Nat.one_mul] using budget) (by decide)

private theorem shifted_extra_blocks_bound {D d s : ℕ} (positive : 0 < D) (fit : s < D)
    (zero : d ≤ D → s = 0) : (D+1)*((d-1+s)/D) ≤ 2*d := by
  by_cases low : d ≤ D
  · have small : d-1 < D := by omega
    simp only [zero low, Nat.add_zero, Nat.div_eq_of_lt small, Nat.mul_zero, Nat.zero_le]
  let b := (d-1+s)/D
  change (D+1)*b ≤ 2*d
  by_cases small : b ≤ 1
  · exact (Nat.mul_le_mul_left (D+1) small).trans (by omega)
  have block : D*b + 2 ≤ d+D := by
    have paid := Nat.mul_div_le (d-1+s) D
    change D*b ≤ d-1+s at paid
    omega
  have two : 2 ≤ b := by omega
  have compare : (D+1)*b+2*D ≤ 2*(D*b)+4 := by
    obtain ⟨D', hD⟩ : ∃ D', D = D'+1 := ⟨D-1, by omega⟩
    obtain ⟨b', hb⟩ : ∃ b', b = b'+2 := ⟨b-2, by omega⟩
    simp only [hD, hb, Nat.add_mul, Nat.mul_add]
    omega
  omega

/-- Each shifted occupied copy after the first costs at least half a
width plus half an incidence in the degree budget. -/
theorem shiftedListVertexPaths_support_charge_succ {I V : Type*} [LinearOrder I] [Fintype I]
    [DecidableEq V] [Fintype V] (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    {D : ℕ} (positive : 0 < D) (shift : V → ℕ) (fit : ∀ v, shift v < D)
    (zero : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D → shift v = 0) :
    (D+1)*(univ.biUnion fun i => (shiftedListVertexPaths paths D shift i).toFinset).card ≤
      (D+1)*(univ.biUnion fun i => (paths i).toFinset).card + 2*(∑ i, (paths i).length) := by
  let A := univ.biUnion fun i => (paths i).toFinset
  let d (v : V) := (occurrences (fun i => (paths i).toFinset) v).card
  have mass : (∑ v ∈ A, d v) ≤ ∑ i, (paths i).length := calc
    _ ≤ ∑ v, d v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp only [d, sum_occurrences, List.toFinset_card_of_nodup (simple _)]
  rw [shiftedListVertexPaths_support_exact paths positive shift fit, mul_sum]
  calc
    _ ≤ ∑ v ∈ A, ((D+1) + 2*d v) := by
      apply sum_le_sum
      intro v _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (D+1)]
      exact Nat.add_le_add_right (shifted_extra_blocks_bound positive (fit v) (zero v)) _
    _ = (D+1)*A.card + 2*(∑ v ∈ A, d v) := by rw [sum_add_distrib, ← mul_sum]; simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 2 mass) _

/-- A locally permitted shift at each overfull vertex suffices when
path lengths are already capped. If the copied support exceeds the
original vertex budget, restrict it before peeling. -/
theorem regularization_list_frozen_half_five_of_terminal_shifts {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
        (halfFiveTerminalCollisionFreeShifts paths v D).Nonempty) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 6*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  have positive : 0 < D := (four_average_width hn dense).1
  let allowed (v : Fin n) := halfFiveTerminalCollisionFreeShifts paths v D
  let degree (v : Fin n) := (occurrences (fun i => (paths i).toFinset) v).card
  have existsShift (v : Fin n) : ∃ s ∈ allowed v, (degree v ≤ D → s = 0) := by
    by_cases low : degree v ≤ D
    · exact ⟨0, zero_mem_halfFiveTerminalCollisionFreeShifts positive low, fun _ => rfl⟩
    · obtain ⟨s, member⟩ := room v (lt_of_not_ge low)
      exact ⟨s, member, fun h => (low h).elim⟩
  choose shift permitted noShift using existsShift
  have fit (v : Fin n) : shift v < D :=
    (mem_halfFiveTerminalCollisionFreeShifts.mp (permitted v)).1
  have possible : ∀ v ∈ univ.biUnion (fun i => (paths i).toFinset), (allowed v).Nonempty :=
    fun v _ => ⟨shift v, permitted v⟩
  obtain ⟨_, _, _, count, _, minimal⟩ :=
    exists_minimum_shiftedListVertexPaths_halfFree_five simple free positive possible
  have activeBound : (univ.biUnion fun i => (paths i).toFinset).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (univ.biUnion fun i => (paths i).toFinset)
  have charge := (shiftedListVertexPaths_support_charge_succ paths simple positive shift fit noShift).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (D+1) activeBound) (2*M))
  have supportBound : (D+1) * minimumShiftedVertexSupport paths D allowed ≤ (D+1)*n+2*M := by
    rw [← count]
    exact (Nat.mul_le_mul_left (D+1) (minimal shift fit (fun v _ => permitted v))).trans charge
  have capacity : 4*M ≤ (D+1)*n := by
    have width := four_average_width_product hn (M := M)
    change 4*M < D*n+n at width
    rw [Nat.add_mul, Nat.one_mul]
    exact width.le
  have paid : (D+1)*(2*minimumShiftedVertexSupport paths D allowed) ≤ (D+1)*(3*n) := by
    linarith only [Nat.mul_le_mul_left 2 supportBound, capacity,
      show (D+1)*(2*minimumShiftedVertexSupport paths D allowed) =
        2*((D+1)*minimumShiftedVertexSupport paths D allowed) by ring,
      show (D+1)*(3*n) = 3*((D+1)*n) by ring]
  exact half_five_frozen_of_minimum_shifted_support_ratio paths simple free hn hp dense long
    lengthCap possible (vNum := 2) (vDen := 3) (by decide) (by decide)
    (Nat.le_of_mul_le_mul_left paid (Nat.succ_pos D)) (by decide)


/-- Distinct nonempty inputs have a distinct nonempty witness under the
same degree-offset and path-cap conditions. -/
theorem regularization_literal_frozen_half_five_of_minimum_shifted_support {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v ∈ univ.biUnion (fun i => (paths i).toFinset),
        (halfFiveTerminalCollisionFreeShifts paths v D).Nonempty)
    (budget : let D := 4*(∑ i, (paths i).length)/n
      minimumShiftedVertexSupport paths D (fun v => halfFiveTerminalCollisionFreeShifts paths v D) ≤ n) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,rows,injective,nonempty,rowsSimple,safe,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => by
        obtain ⟨v,vFit,q,qFit,rows,simple,safe,retained,upper,caps⟩ :=
          regularization_list_frozen_half_five_of_minimum_shifted_support paths
            (fun i => (valid i).2) free hn hp dense long lengthCap room budget
        exact ⟨v,vFit,q,qFit,rows,simple,safe,retained.trans (by omega),upper,caps⟩)
  exact ⟨v,vFit,q,qFit,rows,injective,fun i => ⟨nonempty i,rowsSimple i⟩,safe,lower,upper,caps⟩

/-- The offset existence condition also gives the original-average
witness for distinct nonempty rows, with at least an eighth of the mass. -/
theorem regularization_literal_frozen_half_five_of_terminal_shifts {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (lengthCap : ∀ i, (paths i).length ≤ 4*(∑ j, (paths j).length)/p)
    (room : let D := 4*(∑ i, (paths i).length)/n
      ∀ v, D < (occurrences (fun i => (paths i).toFinset) v).card →
        (halfFiveTerminalCollisionFreeShifts paths v D).Nonempty) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,rows,injective,nonempty,rowsSimple,safe,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => by
        obtain ⟨v,vFit,q,qFit,rows,simple,safe,retained,upper,caps⟩ :=
          regularization_list_frozen_half_five_of_terminal_shifts
            paths (fun i => (valid i).2) free hn hp dense long lengthCap room
        exact ⟨v,vFit,q,qFit,rows,simple,safe,retained.trans (by omega),upper,caps⟩)
  exact ⟨v,vFit,q,qFit,rows,injective,fun i => ⟨nonempty i,rowsSimple i⟩,safe,lower,upper,caps⟩

end OnlineReachabilityPreservers
