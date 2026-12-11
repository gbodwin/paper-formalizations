import OnlineReachabilityPreservers.HalfSixOppositeGapCharge

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators

/-- Delete rows by making them empty while retaining the arrival order. -/
def keepArrivalRows {I V : Type*} [DecidableEq I] (paths : I → List V) (kept : Finset I) (i : I) : List V :=
  if i ∈ kept then paths i else []

/-- Compress an original rank by counting the surviving ranks below it. -/
def compressArrivalRank (keptRanks : Finset ℕ) (rank : ℕ) : ℕ :=
  (keptRanks.filter (· < rank)).card

/-- Rank compression cannot increase the distance between two ranks. -/
theorem compressArrivalRank_gap_le (keptRanks : Finset ℕ) {i j : ℕ} (early : i ≤ j) :
    compressArrivalRank keptRanks j-compressArrivalRank keptRanks i ≤ j-i := by
  let low := keptRanks.filter (· < i)
  let high := keptRanks.filter (· < j)
  have inclusion : low ⊆ high := fun x on =>
    mem_filter.mpr ⟨(mem_filter.mp on).1,(mem_filter.mp on).2.trans_le early⟩
  have inGap : high \ low ⊆ Ico i j := by
    intro x on
    obtain ⟨bound,miss⟩ := mem_sdiff.mp on
    obtain ⟨inSet,less⟩ := mem_filter.mp bound
    exact mem_Ico.mpr ⟨le_of_not_gt fun before => miss (mem_filter.mpr ⟨inSet,before⟩),less⟩
  change high.card-low.card ≤ j-i
  rw [← card_sdiff_of_subset inclusion,← Nat.card_Ico]
  exact card_le_card inGap

/-- After deleting incidences, the arrival rank is the compression of
its original rank by the surviving occupied ranks. -/
theorem listVertexArrivalRank_sublist_eq_compressed {I V : Type*}
    [LinearOrder I] [Fintype I] [DecidableEq V] {paths small : I → List V} (sub : ∀ j, (small j).Sublist (paths j)) (v : V) (i : I) :
    let survived := (occurrences (fun j => (small j).toFinset) v).image (fun j => listVertexArrivalRank paths j v)
    listVertexArrivalRank small i v =
      compressArrivalRank survived (listVertexArrivalRank paths i v) := by
  let old := occurrences (fun j => (paths j).toFinset) v
  let retained := occurrences (fun j => (small j).toFinset) v
  let prior := retained.filter (· < i)
  let rank (j : I) := listVertexArrivalRank paths j v
  have ordered {j : I} (on : j ∈ old) : rank j < rank i ↔ j < i := by
    constructor
    · intro fine
      exact lt_of_not_ge fun rev => not_lt_of_ge (predecessor_count_mono old rev) fine
    · exact fun early => predecessor_count_strict on early
  have support : retained ⊆ old := by
    intro j on
    have present : v ∈ small j := List.mem_toFinset.mp ((mem_occurrences (marks := fun a => (small a).toFinset)).mp on)
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset present))
  have filterImage : (retained.image rank).filter (· < rank i) = prior.image rank := by
    ext k
    constructor
    · intro on
      obtain ⟨some,fit⟩ := mem_filter.mp on
      obtain ⟨j,hit,rfl⟩ := mem_image.mp some
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hit,(ordered (support hit)).mp fit⟩,rfl⟩
    · intro on
      obtain ⟨j,hit,rfl⟩ := mem_image.mp on
      obtain ⟨found,early⟩ := mem_filter.mp hit
      exact mem_filter.mpr ⟨mem_image_of_mem rank found,(ordered (support found)).mpr early⟩
  change prior.card = ((retained.image rank).filter (· < rank i)).card
  rw [filterImage]
  have inj : Set.InjOn rank prior := fun _ a _ b eq =>
    predecessor_count_injective old (support (mem_filter.mp a).1) (support (mem_filter.mp b).1) eq
  exact (card_image_of_injOn inj).symm

/-- After deleting rows, the arrival rank is the compression of its
original rank by the surviving occupied ranks. -/
theorem listVertexArrivalRank_keepRows_eq_compressed {I V : Type*}
    [LinearOrder I] [Fintype I] [DecidableEq V] (paths : I → List V) (kept : Finset I) (v : V) (i : I) :
    let old := occurrences (fun j => (paths j).toFinset) v
    let survived := (old ∩ kept).image (fun j => listVertexArrivalRank paths j v)
    listVertexArrivalRank (keepArrivalRows paths kept) i v =
      compressArrivalRank survived (listVertexArrivalRank paths i v) := by
  have sub (j : I) : (keepArrivalRows paths kept j).Sublist (paths j) := by
    by_cases on : j ∈ kept <;> simp [keepArrivalRows,on]
  have same : occurrences (fun j => (keepArrivalRows paths kept j).toFinset) v =
      occurrences (fun j => (paths j).toFinset) v ∩ kept := by
    ext j
    by_cases on : j ∈ kept <;> simp [keepArrivalRows,on,mem_occurrences]
  simpa only [same] using listVertexArrivalRank_sublist_eq_compressed sub v i

local notation "Before" => SourceAudit.BeforeIn

def HalfSixTerminalPattern.liftThroughSublists {I V : Type*} [LinearOrder I] [DecidableEq V] {paths small : I → List V}
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (small i).Sublist (paths i)) {v : V}
    (p : HalfSixTerminalPattern small v) : HalfSixTerminalPattern paths v where
  triangle := p.triangle.mapPaths id Function.injective_id (fun i _ _ step => listBefore_of_sublist (simple i) (sub i) step)
  terminal := p.terminal
  cycle := p.cycle
  distinctCycleRows := p.distinctCycleRows
  river_ne_cycle := p.river_ne_cycle
  arc_ne_cycle := p.arc_ne_cycle
  firstCorner := p.firstCorner
  secondCorner := p.secondCorner
  outStep := listBefore_of_sublist (simple _) (sub _) p.outStep
  middleStep := listBefore_of_sublist (simple _) (sub _) p.middleStep
  inStep := listBefore_of_sublist (simple _) (sub _) p.inStep
  earlier := p.earlier

/-- Incidence restriction maps the remaining constraints through one
rank compression at each vertex. -/
theorem halfSixAlignmentTerminalRankIntervals_sublist_subset_image {I V : Type*}
    [LinearOrder I] [Fintype I] [DecidableEq V] {paths small : I → List V}
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (small i).Sublist (paths i)) (v : V) :
    let kept := (occurrences (fun j => (small j).toFinset) v).image (fun j => listVertexArrivalRank paths j v)
    let compress := compressArrivalRank kept
    halfSixAlignmentTerminalRankIntervals small v ⊆
      (halfSixAlignmentTerminalRankIntervals paths v).image (fun p => (compress p.1,compress p.2)) := by
  classical
  dsimp only
  intro ranks member
  rcases mem_union.mp member with opposite | terminal
  · obtain ⟨rows,found,rfl⟩ := mem_image.mp opposite
    obtain ⟨selected,onSmall⟩ := mem_filter.mp found
    obtain ⟨early,large⟩ := (mem_filter.mp selected).2
    have shareSubset : sharedRowLabels small rows ⊆ sharedRowLabels paths rows := by
      intro x hit
      obtain ⟨left,right⟩ := mem_inter.mp hit
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr ((sub rows.1).subset (List.mem_toFinset.mp left)),
        List.mem_toFinset.mpr ((sub rows.2).subset (List.mem_toFinset.mp right))⟩
    refine mem_image.mpr ⟨(listVertexArrivalRank paths rows.1 v,listVertexArrivalRank paths rows.2 v),?_,?_⟩
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨rows,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,early,large.trans (card_le_card shareSubset)⟩,shareSubset onSmall⟩,rfl⟩))
    · rw [listVertexArrivalRank_sublist_eq_compressed sub v rows.1,listVertexArrivalRank_sublist_eq_compressed sub v rows.2]
  · obtain ⟨rows,found,rfl⟩ := mem_image.mp terminal
    obtain ⟨p,back,river,prefixRow⟩ := (mem_filter.mp found).2
    refine mem_image.mpr ⟨(listVertexArrivalRank paths rows.1 v,listVertexArrivalRank paths rows.2 v),?_,?_⟩
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨rows,
        mem_filter.mpr ⟨mem_univ _,HalfSixTerminalPattern.liftThroughSublists simple sub p,back,river,prefixRow⟩,rfl⟩))
    · rw [listVertexArrivalRank_sublist_eq_compressed sub v rows.1,listVertexArrivalRank_sublist_eq_compressed sub v rows.2]

/-- Row, vertex, and incidence restriction cannot increase the total
charge for the aligned terminal intervals at a vertex. -/
theorem halfSixAlignmentTerminalRankCharge_sublist_le {I V : Type*}
    [LinearOrder I] [Fintype I] [DecidableEq V] {paths small : I → List V}
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (small i).Sublist (paths i)) (v : V) :
    (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals small v, (ranks.2-ranks.1)) ≤
      ∑ ranks ∈ halfSixAlignmentTerminalRankIntervals paths v, (ranks.2-ranks.1) := by
  let kept := (occurrences (fun j => (small j).toFinset) v).image (fun j => listVertexArrivalRank paths j v)
  let compress := compressArrivalRank kept
  let compressed (p : ℕ × ℕ) := (compress p.1,compress p.2)
  let weight (p : ℕ × ℕ) := p.2-p.1
  let big := halfSixAlignmentTerminalRankIntervals paths v
  calc
    (∑ ranks ∈ halfSixAlignmentTerminalRankIntervals small v, weight ranks) ≤
        ∑ ranks ∈ big.image compressed, weight ranks :=
      sum_le_sum_of_subset (halfSixAlignmentTerminalRankIntervals_sublist_subset_image simple sub v)
    _ ≤ ∑ ranks ∈ big, weight (compressed ranks) := sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    _ ≤ ∑ ranks ∈ big, weight ranks := by
      apply sum_le_sum
      intro ranks _
      by_cases early : ranks.1 ≤ ranks.2
      · exact compressArrivalRank_gap_le kept early
      · have reversed : compress ranks.2 ≤ compress ranks.1 := by
          apply card_le_card
          intro k on
          exact mem_filter.mpr ⟨(mem_filter.mp on).1,(mem_filter.mp on).2.trans (lt_of_not_ge early)⟩
        simpa only [weight,compressed,Nat.sub_eq_zero_of_le reversed] using Nat.zero_le (weight ranks)

end OnlineReachabilityPreservers
