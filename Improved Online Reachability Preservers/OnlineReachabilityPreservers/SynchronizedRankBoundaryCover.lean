import OnlineReachabilityPreservers.SynchronizedFullReturnErasure

/-! Charge short crossed returns to windows on the synchronized cut positions. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

section RankWindows

variable {I V : Type*} [LinearOrder I] [DecidableEq V]
variable {paths : I → List V}

private def packedIncidenceAt (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (rank : PackedBoundary paths) :
    PackedBlockIndex cuts × V :=
  let vertex := (indexes.rank rank.fst).symm rank.snd
  (⟨rank.fst, ⟨packedPathBlock indexes cuts rank.fst vertex.val,
    packedPathBlock_bound indexes cuts vertex.property⟩⟩, vertex.val)

private theorem packedIncidenceAt_eq (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) {j : PackedBlockIndex cuts} {x : V}
    (inside : x ∈ packedPathPiece indexes cuts j) :
    packedIncidenceAt indexes cuts
      ⟨j.fst, indexes.rank j.fst ⟨x, ((mem_packedPathPiece indexes cuts j x).mp inside).1⟩⟩ =
      (j, x) := by
  obtain ⟨i, b⟩ := j
  have data := (mem_packedPathPiece indexes cuts ⟨i,b⟩ x).mp inside
  dsimp only [packedIncidenceAt]
  simp only [Equiv.symm_apply_apply]
  exact Prod.ext
    (congrArg (fun k => (⟨i,k⟩ : PackedBlockIndex cuts)) (Fin.ext data.2)) rfl

private def rankBeforeCut (cut : PackedBoundary paths) (offset : ℕ) :
    PackedBoundary paths :=
  ⟨cut.fst, ⟨cut.snd.val - offset, (Nat.sub_le _ _).trans_lt cut.snd.isLt⟩⟩

/-- Mark up to `margin cut` incidences ending at each cut's left-hand rank.
The union counts an incidence once even when its windows overlap. -/
def packedRankWindowIncidences (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (margin : PackedBoundary paths → ℕ) :
    Finset (PackedBlockIndex cuts × V) :=
  cuts.biUnion fun cut =>
    (univ : Finset (Fin (margin cut))).image fun offset =>
      packedIncidenceAt indexes cuts (rankBeforeCut cut offset.val)

theorem packedRankWindowIncidences_card (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (margin : PackedBoundary paths → ℕ) :
    (packedRankWindowIncidences indexes cuts margin).card ≤ ∑ cut ∈ cuts, margin cut := by
  apply card_biUnion_le.trans
  exact sum_le_sum fun cut _ => card_image_le.trans (by simp)

/-- A cut on the same row can mark an endpoint when its rank is in the
left-hand window. The rank belongs to the packed order of the row. -/
def InPackedRankWindow (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (margin : PackedBoundary paths → ℕ) {j : PackedBlockIndex cuts} {x : V}
    (inside : x ∈ packedPathPiece indexes cuts j) : Prop :=
  let rank := indexes.rank j.fst ⟨x, ((mem_packedPathPiece indexes cuts j x).mp inside).1⟩
  ∃ c : Fin (paths j.fst).length, ⟨j.fst,c⟩ ∈ cuts ∧ rank ≤ c ∧
    c.val - rank.val < margin ⟨j.fst,c⟩

theorem mem_packedRankWindowIncidences (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (margin : PackedBoundary paths → ℕ)
    {j : PackedBlockIndex cuts} {x : V} (inside : x ∈ packedPathPiece indexes cuts j)
    (near : InPackedRankWindow indexes cuts margin inside) :
    (j,x) ∈ packedRankWindowIncidences indexes cuts margin := by
  let rank := indexes.rank j.fst ⟨x, ((mem_packedPathPiece indexes cuts j x).mp inside).1⟩
  obtain ⟨c, found, earlier, distance⟩ := near
  let offset : Fin (margin ⟨j.fst,c⟩) := ⟨c.val - rank.val, distance⟩
  refine mem_biUnion.mpr ⟨⟨j.fst,c⟩, found, mem_image.mpr ⟨offset, mem_univ _, ?_⟩⟩
  have exactRank : rankBeforeCut (⟨j.fst,c⟩ : PackedBoundary paths) offset.val =
      ⟨j.fst,rank⟩ := by
    apply congrArg (Sigma.mk j.fst)
    apply Fin.ext
    change c.val - (c.val - rank.val) = rank.val
    change rank.val ≤ c.val at earlier
    omega
  rw [exactRank]
  exact packedIncidenceAt_eq indexes cuts inside

/-- For each actual crossed return, a window must reach at least one of its
endpoints on the repeated row. -/
def CrossedReturnsReachRankWindows (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (margin : PackedBoundary paths → ℕ) (radius : ℕ) : Prop :=
  ∀ ⦃i j : PackedBlockIndex cuts⦄ {d : ℕ}, i ≠ j → i.fst = j.fst → d ≤ radius →
    ∀ (v : Fin (d+1) → V) (a : Fin d → PackedBlockIndex cuts),
      (∀ t, i.fst ≠ (a t).fst) → Function.Injective (fun t => (a t).fst) →
      ∀ (first : v 0 ∈ packedPathPiece indexes cuts i)
        (last : v (Fin.last d) ∈ packedPathPiece indexes cuts j),
      Before paths i.fst (v (Fin.last d)) (v 0) →
      (∀ t, Before (packedPathPiece indexes cuts) (a t) (v t.castSucc) (v t.succ)) →
      InPackedRankWindow indexes cuts margin first ∨ InPackedRankWindow indexes cuts margin last

theorem packedRankWindowIncidences_cover (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (margin : PackedBoundary paths → ℕ) {radius : ℕ}
    (reaches : CrossedReturnsReachRankWindows indexes cuts margin radius) :
    CrossedParentReturnIncidenceCover paths (packedPathPiece indexes cuts) (fun i => i.fst)
      radius (packedRankWindowIncidences indexes cuts margin) := by
  intro i j d apart same short v a other distinct first last backward along
  rcases reaches apart same short v a other distinct first last backward along with left | right
  · exact Or.inl (mem_packedRankWindowIncidences indexes cuts margin first left)
  · exact Or.inr (Or.inl (mem_packedRankWindowIncidences indexes cuts margin last right))

omit [DecidableEq V] in
private theorem exists_cut_between_ranks (cuts : Finset (PackedBoundary paths))
    {i : I} {r s : Fin (paths i).length} (ordered : r ≤ s)
    (different : rankBlock (fun a => (paths a).length) cuts i r ≠
      rankBlock (fun a => (paths a).length) cuts i s) :
    ∃ c : Fin (paths i).length, ⟨i,c⟩ ∈ cuts ∧ r ≤ c ∧ c < s := by
  by_contra absent
  apply different
  unfold rankBlock
  congr 1
  ext c
  simp only [mem_filter]
  constructor
  · rintro ⟨present, row, early⟩
    exact ⟨present, row, early.trans_le ordered⟩
  · rintro ⟨present, row, late⟩
    refine ⟨present, row, ?_⟩
    by_contra! beyond
    obtain ⟨a,b⟩ := c
    change a = i at row
    subst a
    exact absent ⟨b,present,beyond,late⟩

private theorem near_cut_of_ordered_piece_ranks (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) {i j : PackedBlockIndex cuts} {x y : V}
    (first : x ∈ packedPathPiece indexes cuts i) (last : y ∈ packedPathPiece indexes cuts j)
    (same : i.fst = j.fst) (apart : i ≠ j) (margin : ℕ)
    (near :
      let r := indexes.rank i.fst ⟨x, ((mem_packedPathPiece indexes cuts i x).mp first).1⟩
      let s := indexes.rank j.fst ⟨y, ((mem_packedPathPiece indexes cuts j y).mp last).1⟩
      r.val ≤ s.val ∧ s.val - r.val ≤ margin) :
    InPackedRankWindow indexes cuts (fun _ => margin) first := by
  obtain ⟨row,a⟩ := i
  obtain ⟨other,b⟩ := j
  change row = other at same
  subst other
  have atX := (mem_packedPathPiece indexes cuts ⟨row,a⟩ x).mp first
  have atY := (mem_packedPathPiece indexes cuts ⟨row,b⟩ y).mp last
  let r := indexes.rank row ⟨x,atX.1⟩
  let s := indexes.rank row ⟨y,atY.1⟩
  have different : rankBlock (fun a => (paths a).length) cuts row r ≠
      rankBlock (fun a => (paths a).length) cuts row s := by
    intro equal
    have sameSlot : a.val = b.val := by
      calc
        a.val = packedPathBlock indexes cuts row x := atX.2.symm
        _ = rankBlock (fun a => (paths a).length) cuts row r := packedPathBlock_mem indexes cuts atX.1
        _ = rankBlock (fun a => (paths a).length) cuts row s := equal
        _ = packedPathBlock indexes cuts row y := (packedPathBlock_mem indexes cuts atY.1).symm
        _ = b.val := atY.2
    exact apart (congrArg (fun k => (⟨row,k⟩ : PackedBlockIndex cuts)) (Fin.ext sameSlot))
  change r.val ≤ s.val ∧ s.val - r.val ≤ margin at near
  obtain ⟨c, mark, low, high⟩ := exists_cut_between_ranks cuts near.1 different
  change r.val ≤ c.val at low
  change c.val < s.val at high
  have distance : c.val - r.val < margin := by omega
  exact ⟨c, mark, low, distance⟩

/-- The absolute packed-rank separation of the two endpoints is bounded
for each actual crossed return. -/
def CrossedReturnsRankSpanBound (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (margin radius : ℕ) : Prop :=
  ∀ ⦃i j : PackedBlockIndex cuts⦄ {d : ℕ}, i ≠ j → i.fst = j.fst → d ≤ radius →
    ∀ (v : Fin (d+1) → V) (a : Fin d → PackedBlockIndex cuts),
      (∀ t, i.fst ≠ (a t).fst) → Function.Injective (fun t => (a t).fst) →
      ∀ (first : v 0 ∈ packedPathPiece indexes cuts i)
        (last : v (Fin.last d) ∈ packedPathPiece indexes cuts j),
      Before paths i.fst (v (Fin.last d)) (v 0) →
      (∀ t, Before (packedPathPiece indexes cuts) (a t) (v t.castSucc) (v t.succ)) →
      let r := indexes.rank i.fst ⟨v 0, ((mem_packedPathPiece indexes cuts i _).mp first).1⟩
      let s := indexes.rank j.fst ⟨v (Fin.last d), ((mem_packedPathPiece indexes cuts j _).mp last).1⟩
      r.val - s.val ≤ margin ∧ s.val - r.val ≤ margin

theorem crossedReturnsReachRankWindows_of_rankSpan (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) {radius margin : ℕ}
    (bounded : CrossedReturnsRankSpanBound indexes cuts margin radius) :
    CrossedReturnsReachRankWindows indexes cuts (fun _ => margin) radius := by
  intro i j d apart same short v a other distinct first last backward along
  have bounds := bounded apart same short v a other distinct first last backward along
  let r := indexes.rank i.fst ⟨v 0, ((mem_packedPathPiece indexes cuts i _).mp first).1⟩
  let s := indexes.rank j.fst ⟨v (Fin.last d), ((mem_packedPathPiece indexes cuts j _).mp last).1⟩
  change r.val - s.val ≤ margin ∧ s.val - r.val ≤ margin at bounds
  rcases le_total r.val s.val with ordered | reversed
  · exact Or.inl (near_cut_of_ordered_piece_ranks indexes cuts first last same apart margin ⟨ordered,bounds.2⟩)
  · exact Or.inr (near_cut_of_ordered_piece_ranks indexes cuts last first same.symm apart.symm margin ⟨reversed,bounds.1⟩)

end RankWindows

/-- Synchronized cut windows whose total width is at most one fifth of the
original incidence mass meet the cover budget for full cleaning. -/
theorem hasSynchronizedCrossedReturnCover_of_rankWindows {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (indexes : PackedPathRanks paths)
    (margin : PackedBoundary paths → ℕ)
    (windows :
      let width := 4*(∑ i, (paths i).length)/p
      let selected := baseRankCuts (fun i => (paths i).length) width
      let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
      CrossedReturnsReachRankWindows indexes cuts margin (cutoff-5) ∧
        (∑ cut ∈ cuts, margin cut) ≤ (∑ i, (paths i).length)/5) :
    HasSynchronizedCrossedReturnCover paths cutoff ((∑ i, (paths i).length)/5) := by
  let width := 4*(∑ i, (paths i).length)/p
  let selected := baseRankCuts (fun i => (paths i).length) width
  let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
  let deleted := packedRankWindowIncidences indexes cuts margin
  refine ⟨indexes, deleted, packedRankWindowIncidences_cover indexes cuts margin windows.1, ?_⟩
  exact (card_le_card inter_subset_right).trans
    ((packedRankWindowIncidences_card indexes cuts margin).trans windows.2)

/-- A common window of at most one tenth of the block width pays for
both the base and mirrored cuts. -/
theorem hasSynchronizedCrossedReturnCover_of_rankSpan {n p cutoff margin : ℕ}
    (paths : Fin p → List (Fin n)) (indexes : PackedPathRanks paths)
    (hp : 0 < p) (long : p ≤ ∑ i, (paths i).length)
    (narrow : 10*margin ≤ 4*(∑ i, (paths i).length)/p)
    (bounded :
      let width := 4*(∑ i, (paths i).length)/p
      let selected := baseRankCuts (fun i => (paths i).length) width
      let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
      CrossedReturnsRankSpanBound indexes cuts margin (cutoff-5)) :
    HasSynchronizedCrossedReturnCover paths cutoff ((∑ i, (paths i).length)/5) := by
  let M := ∑ i, (paths i).length
  let width := 4*M/p
  let selected := baseRankCuts (fun i => (paths i).length) width
  let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
  apply hasSynchronizedCrossedReturnCover_of_rankWindows paths indexes (fun _ => margin)
  refine ⟨crossedReturnsReachRankWindows_of_rankSpan indexes cuts bounded, ?_⟩
  have positive : 0 < width := (four_average_width hp long).1
  have base : selected.card ≤ M/width := baseRankCuts_card (fun i => (paths i).length) positive
  have count : cuts.card ≤ 2*(M/width) := (synchronizedCuts_card selected (oppositeCutPartner indexes)).trans
    (Nat.mul_le_mul_left _ base)
  have charged : cuts.card * margin * 5 ≤ M := by
    calc
      _ ≤ (2*(M/width))*margin*5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ count)
      _ = (M/width)*(10*margin) := by ring
      _ ≤ (M/width)*width := Nat.mul_le_mul_left _ narrow
      _ ≤ M := Nat.div_mul_le_self _ _
  change (∑ cut ∈ cuts, margin) ≤ M/5
  simpa only [sum_const, smul_eq_mul] using (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr charged

/-- Cut positions can be chosen to fit the return windows. Control the
number of cuts and the original width of the resulting pieces. -/
theorem regularization_list_frozen_full_of_packed_rank_windows {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) cutoff)
    (large : 7≤cutoff) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (long : p≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤16*p)
    (width : ∀ j : PackedBlockIndex cuts, (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (margin : PackedBoundary paths → ℕ)
    (reaches : CrossedReturnsReachRankWindows indexes cuts margin (cutoff-5))
    (budget : (∑ cut ∈ cuts, margin cut)≤(∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by omega) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have vertexDense : 8*n≤M := (Nat.mul_le_mul_left 8 (le_max_left _ _)).trans (Nat.lt_of_not_ge low).le
  let deleted := packedRankWindowIncidences indexes cuts margin
  exact regularization_list_frozen_full_of_packed_return_erasure paths simple free large hn hp vertexDense long
    indexes cuts cutCount width deleted (packedRankWindowIncidences_cover indexes cuts margin reaches)
    ((card_le_card inter_subset_right).trans ((packedRankWindowIncidences_card indexes cuts margin).trans budget))

/-- The adaptive packed split also works in the distinct nonempty
convention, with the same incidence charge and starting averages. -/
theorem regularization_literal_frozen_full_of_packed_rank_windows {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) cutoff)
    (large : 7≤cutoff) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤16*p)
    (width : ∀ j : PackedBlockIndex cuts, (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (margin : PackedBoundary paths → ℕ)
    (reaches : CrossedReturnsReachRankWindows indexes cuts margin (cutoff-5))
    (budget : (∑ cut ∈ cuts, margin cut)≤(∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := cutoff) (retention := 104)
    paths distinct nonempty simple free (by omega) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_of_packed_rank_windows paths simple free large hn hp dense long
        indexes cuts cutCount width margin reaches budget

end OnlineReachabilityPreservers
