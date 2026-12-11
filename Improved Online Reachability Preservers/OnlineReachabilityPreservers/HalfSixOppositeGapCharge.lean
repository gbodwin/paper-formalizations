import OnlineReachabilityPreservers.HalfFiveMixedRectangleRepair
import OnlineReachabilityPreservers.HalfSixShiftedVertexBlocks
import OnlineReachabilityPreservers.HalfSixRankedVertexBlocks
import OnlineReachabilityPreservers.HalfSixVertexPhaseBudget

/-! Arrival rank gaps across the shared vertices of two half-two-free rows. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators
local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]

private def interiorArrivalRows (paths : I → List V) (i j : I) (x : V) : Finset I :=
  (occurrences (fun r => (paths r).toFinset) x).filter fun r => i < r ∧ r < j

private theorem mem_interiorArrivalRows_iff {paths : I → List V} {i j r : I} {x : V} :
    r ∈ interiorArrivalRows paths i j x ↔ x ∈ paths r ∧ i < r ∧ r < j := by
  simp [interiorArrivalRows,mem_occurrences]

/-- When a vertex occurs in the first row, the arrival rank gap
counts that row and the strictly intervening occurrences. -/
private theorem listVertexArrivalRank_gap_eq_interior_count {paths : I → List V} {i j : I}
    (early : i < j) {x : V} (on : x ∈ paths i) :
    listVertexArrivalRank paths j x-listVertexArrivalRank paths i x =
      (interiorArrivalRows paths i j x).card+1 := by
  let src := occurrences (fun r => (paths r).toFinset) x
  let left := predecessors src i
  let inside := interiorArrivalRows paths i j x
  have split : predecessors src j = insert i (left ∪ inside) := by
    ext r
    simp only [left,src,inside,predecessors,mem_filter,mem_insert,mem_union,mem_occurrences,List.mem_toFinset,
      mem_interiorArrivalRows_iff]
    constructor
    · rintro ⟨hit,less⟩
      rcases lt_trichotomy r i with ri | same | ir
      · exact Or.inr (Or.inl ⟨hit,ri⟩)
      · exact Or.inl same
      · exact Or.inr (Or.inr ⟨hit,ir,less⟩)
    · rintro (rfl | ⟨hit,less⟩ | ⟨hit,_,less⟩)
      · exact ⟨on,early⟩
      · exact ⟨hit,less.trans early⟩
      · exact ⟨hit,less⟩
  have disjoint : Disjoint left inside := by
    apply disjoint_left.mpr
    intro r before between
    exact (lt_asymm (mem_filter.mp before).2 (mem_interiorArrivalRows_iff.mp between).2.1)
  have absent : i ∉ left ∪ inside := by
    rw [mem_union]
    rintro (leftHit | insideHit)
    · exact (lt_irrefl _) (mem_filter.mp leftHit).2
    · exact (lt_irrefl _) (mem_interiorArrivalRows_iff.mp insideHit).2.1
  change (predecessors src j).card - left.card = inside.card+1
  rw [split,card_insert_of_notMem absent,card_union_of_disjoint disjoint]
  omega

/-- Intervening occurrences of the shared vertices are disjoint across
vertices in a half-two-free family. Each intervening row can meet the
shared set in at most one vertex. -/
theorem sum_sharedVertexArrivalGaps_eq_touching_rows {paths : I → List V}
    (free : HalfBridgeFree (Before paths) 2) {i j : I} (early : i < j) :
    let shared := (paths i).toFinset ∩ (paths j).toFinset
    (∑ x ∈ shared, (listVertexArrivalRank paths j x-listVertexArrivalRank paths i x)) =
      shared.card + (univ.filter fun r => (i < r ∧ r < j) ∧
        ((paths r).toFinset ∩ shared).Nonempty).card := by
  let shared := (paths i).toFinset ∩ (paths j).toFinset
  let inside := interiorArrivalRows paths i j
  have pairwise : (shared : Set V).PairwiseDisjoint inside := by
    intro x xOn y yOn distinct
    obtain ⟨xi,xj⟩ := mem_inter.mp xOn
    obtain ⟨yi,yj⟩ := mem_inter.mp yOn
    apply disjoint_left.mpr
    intro r xInside yInside
    obtain ⟨xr,ir,rj⟩ := mem_interiorArrivalRows_iff.mp xInside
    obtain ⟨yr,_,_⟩ := mem_interiorArrivalRows_iff.mp yInside
    exact halfTwoFree_no_third_common_row free early.ne ir.ne rj.ne' distinct
      (List.mem_toFinset.mp xi) (List.mem_toFinset.mp xj) xr
      (List.mem_toFinset.mp yi) (List.mem_toFinset.mp yj) yr
  have touches : shared.biUnion inside = univ.filter fun r => (i < r ∧ r < j) ∧
      ((paths r).toFinset ∩ shared).Nonempty := by
    ext r
    simp only [mem_biUnion,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,common,hit⟩
      obtain ⟨xr,ir,rj⟩ := mem_interiorArrivalRows_iff.mp hit
      exact ⟨⟨ir,rj⟩,x,mem_inter.mpr ⟨List.mem_toFinset.mpr xr,common⟩⟩
    · rintro ⟨⟨ir,rj⟩,x,on⟩
      obtain ⟨xr,common⟩ := mem_inter.mp on
      exact ⟨x,common,mem_interiorArrivalRows_iff.mpr ⟨List.mem_toFinset.mp xr,ir,rj⟩⟩
  change (∑ x ∈ shared, _) = shared.card + _
  calc
    (∑ x ∈ shared, _) = ∑ x ∈ shared, ((inside x).card+1) := by
      apply sum_congr rfl
      intro x hit
      exact listVertexArrivalRank_gap_eq_interior_count early (List.mem_toFinset.mp (mem_inter.mp hit).1)
    _ = shared.card + (shared.biUnion inside).card := by
      rw [card_biUnion pairwise,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.add_comm]
      rfl
    _ = _ := by rw [touches]

/-- The original labels shared by an ordered pair of rows. -/
def sharedRowLabels (paths : I → List V) (pair : I × I) : Finset V :=
  (paths pair.1).toFinset ∩ (paths pair.2).toFinset

/-- Only pairs sharing at least two labels can make opposite comparisons. -/
def repeatedIntersectionRowPairs (paths : I → List V) : Finset (I × I) :=
  univ.filter fun pair => pair.1 < pair.2 ∧ 2 ≤ (sharedRowLabels paths pair).card

private theorem repeatedIntersection_mem_of_two_shared {paths : I → List V} {a b : I} {u v : V}
    (early : a < b) (distinct : u ≠ v) (ua : u ∈ paths a) (ub : u ∈ paths b)
    (va : v ∈ paths a) (vb : v ∈ paths b) :
    (a,b) ∈ repeatedIntersectionRowPairs paths ∧ u ∈ sharedRowLabels paths (a,b) := by
  have uOn : u ∈ sharedRowLabels paths (a,b) := mem_inter.mpr
    ⟨List.mem_toFinset.mpr ua,List.mem_toFinset.mpr ub⟩
  have vOn : v ∈ sharedRowLabels paths (a,b) := mem_inter.mpr
    ⟨List.mem_toFinset.mpr va,List.mem_toFinset.mpr vb⟩
  have fits : ({u,v} : Finset V) ⊆ sharedRowLabels paths (a,b) := by
    intro label hit
    rcases mem_insert.mp hit with rfl | hit
    · exact uOn
    · exact (mem_singleton.mp hit).symm ▸ vOn
  exact ⟨mem_filter.mpr ⟨mem_univ _,early,by simpa only [card_pair distinct] using card_le_card fits⟩,uOn⟩

/-- A charge for the distinct row-pair occurrences whose copied labels
must agree when we keep every repeated intersection together. -/
def repeatedIntersectionGapCharge (paths : I → List V) : ℕ :=
  ∑ pair ∈ repeatedIntersectionRowPairs paths, ((sharedRowLabels paths pair).card +
    (univ.filter fun r => (pair.1 < r ∧ r < pair.2) ∧
      ((paths r).toFinset ∩ sharedRowLabels paths pair).Nonempty).card)

/-- If the total charge is below the width, one common vertex offset
keeps every opposite comparison together at both ends. -/
theorem exists_common_shift_aligning_opposite_returns {paths : I → List V} {D : ℕ}
    (free : HalfBridgeFree (Before paths) 2) (charge : repeatedIntersectionGapCharge paths < D) :
    ∃ s : Fin D, RankedOppositeReturnsStayTogether paths
      (fun i x => (listVertexArrivalRank paths i x + s.val)/D) := by
  let pairs := repeatedIntersectionRowPairs paths
  let intervals : Finset (Σ _ : I × I, V) := pairs.sigma (sharedRowLabels paths)
  let lo (a : Σ _ : I × I, V) := listVertexArrivalRank paths a.fst.1 a.snd
  let hi (a : Σ _ : I × I, V) := listVertexArrivalRank paths a.fst.2 a.snd
  have ordered (a) (on : a ∈ intervals) : lo a ≤ hi a := by
    have early := (mem_filter.mp (mem_sigma.mp on).1).2.1
    exact predecessor_count_mono _ early.le
  have length : (∑ a ∈ intervals, (hi a-lo a)) = repeatedIntersectionGapCharge paths := by
    rw [show intervals = pairs.sigma (sharedRowLabels paths) from rfl, sum_sigma]
    apply sum_congr rfl
    intro pair found
    exact sum_sharedVertexArrivalGaps_eq_touching_rows free (mem_filter.mp found).2.1
  obtain ⟨s,inside,same⟩ := exists_block_shift_of_short_intervals intervals lo hi ordered (length ▸ charge)
  refine ⟨⟨s,inside⟩,?_⟩
  intro i j x y first last _
  have both {a b : I} {u v : V} (early : a < b) (distinct : u ≠ v)
      (ua : u ∈ paths a) (ub : u ∈ paths b) (va : v ∈ paths a) (vb : v ∈ paths b) :
      (listVertexArrivalRank paths a u+s)/D = (listVertexArrivalRank paths b u+s)/D := by
    exact same ⟨(a,b),u⟩ (mem_sigma.mpr (repeatedIntersection_mem_of_two_shared early distinct ua ub va vb))
  rcases lt_trichotomy i j with earlier | equal | later
  · exact both earlier (listBefore_ne first) first.1 last.2.1 first.2.1 last.1
  · subst j
    rfl
  · exact (both later (listBefore_ne first) last.2.1 first.1 last.1 first.2.1).symm

/-- The rank intervals at one vertex that align repeated comparisons
or keep a backward terminal pair together. -/
noncomputable def halfSixAlignmentTerminalRankIntervals (paths : I → List V) (x : V) : Finset (ℕ × ℕ) :=
  (((repeatedIntersectionRowPairs paths).filter fun ij => x ∈ sharedRowLabels paths ij).image
    fun ij => (listVertexArrivalRank paths ij.1 x,listVertexArrivalRank paths ij.2 x)) ∪
      backwardTerminalRankIntervals paths x

/-- A per-vertex width bound allows independent shifts that align all
opposite comparisons and keep all backward terminal pairs together. -/
theorem exists_shift_aligning_opposite_and_terminal_ranks_with_low_degree_zero {paths : I → List V} {D : ℕ}
    (half : HalfBridgeFree (Before paths) 3)
    (charge : ∀ x, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths x, (ranks.2-ranks.1)) < D) :
    ∃ shift : V → Fin D,
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D → (shift v).val = 0) ∧
      let rank (i : I) (x : V) := (listVertexArrivalRank paths i x+(shift x).val)/D
      RankedOppositeReturnsStayTogether paths rank ∧
        ∀ v (terminal : HalfSixTerminalPattern paths v), terminal.cycle 2 < terminal.cycle 0 →
          rank terminal.triangle.river v = rank (terminal.triangle.arc 1) v := by
  classical
  have ordered (v : V) (p : ℕ × ℕ) (on : p ∈ halfSixAlignmentTerminalRankIntervals paths v) : p.1 ≤ p.2 := by
    rcases mem_union.mp on with opposite | terminal
    · obtain ⟨pair,fit,rfl⟩ := mem_image.mp opposite
      exact predecessor_count_mono _ (mem_filter.mp (mem_filter.mp fit).1).2.1.le
    · obtain ⟨pair,fit,rfl⟩ := mem_image.mp terminal
      obtain ⟨p,_,river,prefixRow⟩ := (mem_filter.mp fit).2
      dsimp only
      rw [river,prefixRow]
      exact predecessor_count_mono _ (le_of_not_gt (half (by decide) p.triangle))
  have within (v : V) (a : ℕ × ℕ) (on : a ∈ halfSixAlignmentTerminalRankIntervals paths v) :
      a.1 < (occurrences (fun i => (paths i).toFinset) v).card ∧
        a.2 < (occurrences (fun i => (paths i).toFinset) v).card := by
    rcases mem_union.mp on with opposite | terminal
    · obtain ⟨pair,fit,rfl⟩ := mem_image.mp opposite
      obtain ⟨left,right⟩ := mem_inter.mp (mem_filter.mp fit).2
      exact ⟨listVertexArrivalRank_lt_degree (List.mem_toFinset.mp left),
        listVertexArrivalRank_lt_degree (List.mem_toFinset.mp right)⟩
    · obtain ⟨pair,fit,rfl⟩ := mem_image.mp terminal
      obtain ⟨p,_,river,prefixRow⟩ := (mem_filter.mp fit).2
      dsimp only
      rw [river,prefixRow]
      have onRiver : v ∈ paths p.triangle.river :=
        (congrArg (fun u => u ∈ paths p.triangle.river) p.terminal).mp p.triangle.riverStep.2.1
      have onPrefix : v ∈ paths (p.triangle.arc 1) :=
        (congrArg (fun u => u ∈ paths (p.triangle.arc 1)) p.terminal).mp (p.triangle.arcStep 1).2.1
      exact ⟨listVertexArrivalRank_lt_degree onRiver,listVertexArrivalRank_lt_degree onPrefix⟩
  have available (v : V) : ∃ s : Fin D,
      ((occurrences (fun i => (paths i).toFinset) v).card ≤ D → s.val = 0) ∧
      ∀ a ∈ halfSixAlignmentTerminalRankIntervals paths v, (a.1+s.val)/D = (a.2+s.val)/D := by
    by_cases low : (occurrences (fun i => (paths i).toFinset) v).card ≤ D
    · have positive : 0 < D := (Nat.zero_le _).trans_lt (charge v)
      let zero : Fin D := ⟨0,positive⟩
      refine ⟨zero,fun _ => rfl,?_⟩
      intro a on
      obtain ⟨left,right⟩ := within v a on
      simp only [zero,Nat.add_zero,Nat.div_eq_of_lt (left.trans_le low),Nat.div_eq_of_lt (right.trans_le low)]
    · obtain ⟨s,fit,keeps⟩ := exists_block_shift_of_short_intervals
        (halfSixAlignmentTerminalRankIntervals paths v) Prod.fst Prod.snd (ordered v) (charge v)
      exact ⟨⟨s,fit⟩,fun h => (low h).elim,keeps⟩
  choose shift noShift keeps using available
  refine ⟨shift,noShift,?_,?_⟩
  · intro i j x y first last _
    have both {a b : I} {u v : V} (early : a < b) (distinct : u ≠ v)
        (ua : u ∈ paths a) (ub : u ∈ paths b) (va : v ∈ paths a) (vb : v ∈ paths b) :
        (listVertexArrivalRank paths a u+(shift u).val)/D = (listVertexArrivalRank paths b u+(shift u).val)/D := by
      obtain ⟨pairOn,vertexOn⟩ := repeatedIntersection_mem_of_two_shared early distinct ua ub va vb
      exact keeps u _ (mem_union.mpr (Or.inl (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨pairOn,vertexOn⟩,rfl⟩)))
    rcases lt_trichotomy i j with earlier | equal | later
    · exact both earlier (listBefore_ne first) first.1 last.2.1 first.2.1 last.1
    · subst j
      rfl
    · exact (both later (listBefore_ne first) last.2.1 first.1 last.1 first.2.1).symm
  · intro v terminal back
    exact keeps v _ (mem_union.mpr (Or.inr (mem_image.mpr ⟨(terminal.triangle.river,terminal.triangle.arc 1),
      mem_filter.mpr ⟨mem_univ _,terminal,back,rfl,rfl⟩,rfl⟩)))

/-- A per-vertex width bound allows independent shifts that align all
opposite comparisons and keep all backward terminal pairs together. -/
theorem exists_shift_aligning_opposite_and_terminal_ranks {paths : I → List V} {D : ℕ}
    (half : HalfBridgeFree (Before paths) 3)
    (charge : ∀ x, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths x, (ranks.2-ranks.1)) < D) :
    ∃ shift : V → Fin D,
      let rank (i : I) (x : V) := (listVertexArrivalRank paths i x+(shift x).val)/D
      RankedOppositeReturnsStayTogether paths rank ∧
        ∀ v (terminal : HalfSixTerminalPattern paths v), terminal.cycle 2 < terminal.cycle 0 →
          rank terminal.triangle.river v = rank (terminal.triangle.arc 1) v := by
  obtain ⟨shift,_,aligned,keeps⟩ := exists_shift_aligning_opposite_and_terminal_ranks_with_low_degree_zero half charge
  exact ⟨shift,aligned,keeps⟩

/-- The selected aligned shifts preserve half-six exclusion without
requiring unique pairwise row intersections. -/
theorem exists_shiftedListVertexPaths_halfFree_six_of_alignment_terminal_charge_with_low_degree_zero {paths : I → List V} {D : ℕ}
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (charge : ∀ x, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths x, (ranks.2-ranks.1)) < D) :
    ∃ shift : V → Fin D,
      (∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D → (shift v).val = 0) ∧
      RankedOppositeReturnsStayTogether paths (fun i x => (listVertexArrivalRank paths i x+(shift x).val)/D) ∧
        HalfBridgeFree (Before (shiftedListVertexPaths paths D (fun x => (shift x).val))) 6 := by
  have halfThree : HalfBridgeFree (Before paths) 3 := fun _ fits => half (fits.trans (by decide))
  obtain ⟨shift,zero,align,keeps⟩ := exists_shift_aligning_opposite_and_terminal_ranks_with_low_degree_zero halfThree charge
  refine ⟨shift,zero,align,?_⟩
  let rank (i : I) (x : V) := (listVertexArrivalRank paths i x+(shift x).val)/D
  apply rankedListVertexPaths_halfFree_six_of_aligned_opposite_returns simple half rank align
  intro v terminal ⟨⟨_,_,out,_,_,incoming,apart⟩,_⟩
  apply apart
  by_cases backward : terminal.cycle 2 < terminal.cycle 0
  · exact (keeps v terminal backward).symm
  · have monotone : Monotone (fun i => rank i v) := fun _ _ order =>
      Nat.div_le_div_right (Nat.add_le_add_right (predecessor_count_mono _ order) _)
    have upper : rank (terminal.triangle.arc 1) v ≤ rank terminal.triangle.river v := by
      rw [out,← incoming]
      exact monotone (le_of_not_gt backward)
    have lower : rank terminal.triangle.river v ≤ rank (terminal.triangle.arc 1) v :=
      monotone (le_of_not_gt (half (by decide) terminal.triangle))
    exact le_antisymm upper lower

/-- The selected aligned shifts preserve half-six exclusion without
requiring unique pairwise row intersections. -/
theorem exists_shiftedListVertexPaths_halfFree_six_of_alignment_terminal_charge {paths : I → List V} {D : ℕ}
    (simple : ∀ i, (paths i).Nodup) (half : HalfBridgeFree (Before paths) 6)
    (charge : ∀ x, (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths x, (ranks.2-ranks.1)) < D) :
    ∃ shift : V → Fin D,
      RankedOppositeReturnsStayTogether paths (fun i x => (listVertexArrivalRank paths i x+(shift x).val)/D) ∧
        HalfBridgeFree (Before (shiftedListVertexPaths paths D (fun x => (shift x).val))) 6 := by
  obtain ⟨shift,_,align,safe⟩ := exists_shiftedListVertexPaths_halfFree_six_of_alignment_terminal_charge_with_low_degree_zero simple half charge
  exact ⟨shift,align,safe⟩

namespace SourceAudit

/-- The singleton gives the two endpoints of one opposite comparison
different arrival ranks. -/
def independentlyAlignableOppositeRows (i : Fin 5) : List (Fin 5) :=
  ![[0],[0,1],[1,0],[2,3],[3,2]] i

private instance (i : Fin 5) (x y : Fin 5) : Decidable (Before independentlyAlignableOppositeRows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

/-- Independent width-two phases can align the opposite comparisons
inside five labels. Neither common offset aligns them. -/
theorem independentlyAlignableOppositeRows_no_common_shift :
    (∃ shift : Fin 5 → Fin 2,
      RankedOppositeReturnsStayTogether independentlyAlignableOppositeRows
        (fun i x => (listVertexArrivalRank independentlyAlignableOppositeRows i x+(shift x).val)/2) ∧
      (univ.biUnion fun i =>
        (shiftedListVertexPaths independentlyAlignableOppositeRows 2 (fun x => (shift x).val) i).toFinset).card ≤ 5) ∧
    ¬ ∃ offset : Fin 2, RankedOppositeReturnsStayTogether independentlyAlignableOppositeRows
        (fun i x => (listVertexArrivalRank independentlyAlignableOppositeRows i x+offset.val)/2) := by
  constructor
  · let shift (x : Fin 5) : Fin 2 := if x = 0 then 1 else 0
    refine ⟨shift,?_,?_⟩
    · intro i j x y
      revert i j x y
      decide +kernel
    · rw [shiftedListVertexPaths_occupied_count_eq_sum independentlyAlignableOppositeRows (by decide) shift]
      decide +kernel
  · rintro ⟨offset,aligned⟩
    fin_cases offset
    · have bad := aligned (i := 1) (j := 2) (x := 0) (y := 1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact (by decide +kernel : ¬ (listVertexArrivalRank independentlyAlignableOppositeRows 1 0 + 0)/2 =
        (listVertexArrivalRank independentlyAlignableOppositeRows 2 0 + 0)/2) bad
    · have bad := aligned (i := 2) (j := 1) (x := 1) (y := 0)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact (by decide +kernel : ¬ (listVertexArrivalRank independentlyAlignableOppositeRows 2 1 + 1)/2 =
        (listVertexArrivalRank independentlyAlignableOppositeRows 1 1 + 1)/2) bad

end SourceAudit

end OnlineReachabilityPreservers
