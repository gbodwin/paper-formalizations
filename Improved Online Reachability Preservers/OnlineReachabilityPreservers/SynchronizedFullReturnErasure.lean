import OnlineReachabilityPreservers.FullReturnIncidenceCover
import OnlineReachabilityPreservers.SynchronizedFullCleaning

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- At the original path width, a cover hits the crossed returns of the
actual synchronized pieces, with a bound on the number of erased incidences. -/
def HasSynchronizedCrossedReturnCover {n p : ℕ} (paths : Fin p → List (Fin n)) (cutoff limit : ℕ) : Prop :=
  ∃ indexes : PackedPathRanks paths,
    let width := 4*(∑ i, (paths i).length)/p
    let selected := baseRankCuts (fun i => (paths i).length) width
    let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
    let pieces := packedPathPiece indexes cuts
    ∃ deleted : Finset (PackedBlockIndex cuts × Fin n),
      CrossedParentReturnIncidenceCover paths pieces (fun i => i.fst) (cutoff-5) deleted ∧
      (pieceIncidences pieces univ ∩ deleted).card≤limit

/-- The row-selection loss uses the actual cut count and actual mass
remaining after erasure. -/
theorem regularization_list_frozen_full_of_repaired_packed_pieces_of_mass_ratio {n p cutoff retention : ℕ}
    {share : ℝ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (hn : 0<n) (hp : 0<p)
    (vertexDense : 8*n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) (keeps : 0 < retention)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (deleted : Finset (PackedBlockIndex cuts × Fin n))
    (keptFree : BridgeFree (Before (erasePieceIncidences (packedPathPiece indexes cuts) deleted)) cutoff)
    (paid : let M := ∑ i, (paths i).length
      let K := ∑ i, (erasePieceIncidences (packedPathPiece indexes cuts) deleted i).length
      share*(M:ℝ)*(p+cuts.card:ℕ) ≤ p*(K:ℝ))
    (score : 1/(retention:ℝ)+1/2≤share-(2/31)*share^2) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let pieces := packedPathPiece indexes cuts
  let kept := erasePieceIncidences pieces deleted
  let K := ∑ i, (kept i).length
  let count := p+cuts.card
  have pieceSimple := packedPathPiece_simple simple indexes cuts
  have piecesMass : (∑ i, (pieces i).length)=M := packedPathPiece_sum simple indexes cuts
  have upper : K ≤ M := by
    rw [← piecesMass]
    exact sum_le_sum (fun i _ => (erasePieceIncidences_sublist pieces deleted i).length_le)
  have rowCount : (univ : Finset (PackedBlockIndex cuts)).card = count := by
    rw [card_univ, packedBlockIndex_card, Fintype.card_fin]
  obtain ⟨B,_,rowFit,keptMass⟩ := trim_weights_ratio univ (fun i => (kept i).length)
    (a := p) (b := count) (Nat.le_add_right _ _) (by rw [rowCount, Nat.mul_comm])
  let rows (i : B) := kept i.val
  let retained := ∑ i, (rows i).length
  have retainedEq : retained=∑ i ∈ B, (kept i).length := B.sum_coe_sort (fun i => (kept i).length)
  have retainedUpper : retained≤M := by
    rw [retainedEq]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)).trans upper
  rw [← retainedEq] at keptMass
  change p*K≤count*retained at keptMass
  have realKept : (p:ℝ)*(K:ℝ) ≤ (count:ℝ)*(retained:ℝ) := by exact_mod_cast keptMass
  have countPositive : (0:ℝ) < (count:ℝ) := by positivity
  have weight : share*(M:ℝ) ≤ retained :=
    (mul_le_mul_iff_right₀ countPositive).mp (by simpa only [mul_comm (count:ℝ)] using paid.trans realKept)
  have rowSimple (i : B) : (rows i).Nodup :=
    (erasePieceIncidences_sublist pieces deleted i.val).nodup (pieceSimple i.val)
  have rowFree : BridgeFree (Before rows) cutoff := by
    intro k short
    exact ⟨fun bridge => (keptFree short).false
      (bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))⟩
  have length (i : B) : (rows i).length≤4*M/p :=
    (erasePieceIncidences_sublist pieces deleted i.val).length_le.trans (width i.val)
  exact regularization_list_frozen_full_of_width_capped_rows rows rowSimple rowFree hn hp vertexDense long
    keeps (by simpa only [Fintype.card_coe] using rowFit) length retainedUpper weight score

/-- A cut count at most 8p/31 leaves room to erase one third of the
original mass before the frozen trims. -/
theorem regularization_list_frozen_full_of_repaired_pieces_third_budget {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (hn : 0<n) (hp : 0<p)
    (vertexDense : 8*n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤8*p)
    (width : ∀ j : PackedBlockIndex cuts,
      (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (deleted : Finset (PackedBlockIndex cuts × Fin n))
    (keptFree : BridgeFree (Before (erasePieceIncidences (packedPathPiece indexes cuts) deleted)) cutoff)
    (budget : (pieceIncidences (packedPathPiece indexes cuts) univ ∩ deleted).card≤(∑ i, (paths i).length)/3) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let pieces := packedPathPiece indexes cuts
  let kept := erasePieceIncidences pieces deleted
  let K := ∑ i, (kept i).length
  let loss := (pieceIncidences pieces univ ∩ deleted).card
  have count : K+loss=M :=
    (erasePieceIncidences_mass_add_loss (packedPathPiece_simple simple indexes cuts) univ deleted).trans
      (packedPathPiece_sum simple indexes cuts)
  have charged : loss*3≤M := (Nat.le_div_iff_mul_le (by decide)).mp budget
  have enough : 2*M≤3*K := by omega
  have piecesCount : 31*(p+cuts.card)≤39*p := by omega
  have keptReal : 2*(M:ℝ)≤3*(K:ℝ) := by exact_mod_cast enough
  have cutsReal : 31*((p+cuts.card:ℕ):ℝ)≤39*(p:ℝ) := by exact_mod_cast piecesCount
  have paid : (62:ℝ)/117*(M:ℝ)*(p+cuts.card:ℕ)≤p*(K:ℝ) := by
    have one := mul_le_mul_of_nonneg_left cutsReal (Nat.cast_nonneg (α := ℝ) M)
    have two := mul_le_mul_of_nonneg_right keptReal (Nat.cast_nonneg (α := ℝ) p)
    nlinarith only [one,two]
  exact regularization_list_frozen_full_of_repaired_packed_pieces_of_mass_ratio
    (share := (62:ℝ)/117) paths simple hn hp vertexDense long (by decide) indexes cuts width deleted
    keptFree paid (by norm_num)

/-- Trim the heaviest pieces of an admissible erasure, then trim the
degree copies at the original width. The cap and cover charges give
the original-average witness. -/
theorem regularization_list_frozen_full_of_repaired_packed_pieces {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (hn : 0<n) (hp : 0<p)
    (vertexDense : 8*n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤16*p)
    (width : ∀ j : PackedBlockIndex cuts, (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (deleted : Finset (PackedBlockIndex cuts × Fin n))
    (keptFree : BridgeFree (Before (erasePieceIncidences (packedPathPiece indexes cuts) deleted)) cutoff)
    (budget : (pieceIncidences (packedPathPiece indexes cuts) univ ∩ deleted).card≤(∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let pieces := packedPathPiece indexes cuts
  let kept := erasePieceIncidences pieces deleted
  let K := ∑ i, (kept i).length
  let loss := (pieceIncidences pieces univ ∩ deleted).card
  have count : K+loss=M :=
    (erasePieceIncidences_mass_add_loss (packedPathPiece_simple simple indexes cuts) univ deleted).trans
      (packedPathPiece_sum simple indexes cuts)
  have charged : loss*5≤M := (Nat.le_div_iff_mul_le (by decide)).mp budget
  have enough : 4*M≤5*K := by omega
  have piecesCount : 31*(p+cuts.card)≤47*p := by omega
  have keptReal : 4*(M:ℝ)≤5*(K:ℝ) := by exact_mod_cast enough
  have cutsReal : 31*((p+cuts.card:ℕ):ℝ)≤47*(p:ℝ) := by exact_mod_cast piecesCount
  have paid : (124:ℝ)/235*(M:ℝ)*(p+cuts.card:ℕ)≤p*(K:ℝ) := by
    have one := mul_le_mul_of_nonneg_left cutsReal (Nat.cast_nonneg (α := ℝ) M)
    have two := mul_le_mul_of_nonneg_right keptReal (Nat.cast_nonneg (α := ℝ) p)
    nlinarith only [one,two]
  exact regularization_list_frozen_full_of_repaired_packed_pieces_of_mass_ratio
    (share := (124:ℝ)/235) paths simple hn hp vertexDense long (by decide) indexes cuts width deleted
    keptFree paid (by norm_num)

/-- A packed split can choose the cut positions. Its pieces need the
original width cap and the stated bound on the total number of cuts.
A cover of the actual crossed returns then pays for full cleaning. -/
theorem regularization_list_frozen_full_of_packed_return_erasure {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) cutoff)
    (large : 7≤cutoff) (hn : 0<n) (hp : 0<p)
    (vertexDense : 8*n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (indexes : PackedPathRanks paths) (cuts : Finset (PackedBoundary paths))
    (cutCount : 31*cuts.card≤16*p)
    (width : ∀ j : PackedBlockIndex cuts, (packedPathPiece indexes cuts j).length≤4*(∑ i, (paths i).length)/p)
    (deleted : Finset (PackedBlockIndex cuts × Fin n))
    (cover : CrossedParentReturnIncidenceCover paths (packedPathPiece indexes cuts) (fun i => i.fst) (cutoff-5) deleted)
    (budget : (pieceIncidences (packedPathPiece indexes cuts) univ ∩ deleted).card≤(∑ i, (paths i).length)/5) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let pieces := packedPathPiece indexes cuts
  have steps {i x y} (comparison : Before pieces i x y) : Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun j : PackedBlockIndex cuts => paths j.fst)
      (simple i.fst) List.filter_sublist comparison
  have keptFree := fullBridgeFree_after_crossed_parent_return_erasure (fun i : PackedBlockIndex cuts => i.fst)
      (packedPathPiece_simple simple indexes cuts) (fun {_ _ _} => steps)
      (fun {_ _ _} apart same left right => apart (packedPathPiece_disjoint indexes cuts same left right))
      free large deleted cover
  exact regularization_list_frozen_full_of_repaired_packed_pieces paths simple hn hp vertexDense long
    indexes cuts cutCount width deleted keptFree budget

/-- A cover of the actual crossed returns costing at most one fifth
of the original mass gives the original-budget full witness. Other
comparison cycles can remain in the original paths. -/
theorem regularization_list_frozen_full_of_synchronized_return_erasure {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) cutoff)
    (large : 7≤cutoff) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length)
    (repair : HasSynchronizedCrossedReturnCover paths cutoff ((∑ i, (paths i).length)/5)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by omega) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have high : 8*max n p≤M := (Nat.lt_of_not_ge low).le
  have vertexDense : 8*n≤M := (Nat.mul_le_mul_left 8 (le_max_left _ _)).trans high
  have rowDense : 8*p≤M := (Nat.mul_le_mul_left 8 (le_max_right _ _)).trans high
  obtain ⟨indexes,deleted,cover,budget⟩ := repair
  let width := 4*M/p
  let selected := baseRankCuts (fun i => (paths i).length) width
  let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
  have positive : 0<width := (four_average_width hp long).1
  have base : selected.card≤M/width := baseRankCuts_card (fun i => (paths i).length) positive
  have mirrored : cuts.card≤2*(M/width) := (synchronizedCuts_card selected (oppositeCutPartner indexes)).trans
    (Nat.mul_le_mul_left _ base)
  have room : 31*(M/width)≤8*p := large_average_width_budget hp rowDense
  have cutCount : 31*cuts.card≤16*p := by omega
  exact regularization_list_frozen_full_of_packed_return_erasure paths simple free large hn hp vertexDense long
    indexes cuts cutCount
    (fun j => packedPathPiece_length simple indexes cuts j positive (fun _ h => mem_union_left _ h))
    deleted cover budget

/-- The actual crossed-return cover also gives a distinct nonempty output
for distinct nonempty input, at the same original averages. -/
theorem regularization_literal_frozen_full_of_synchronized_return_erasure {n p cutoff : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths) (nonempty : ∀ i, paths i≠[])
    (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) cutoff)
    (large : 7≤cutoff) (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length)
    (repair : HasSynchronizedCrossedReturnCover paths cutoff ((∑ i, (paths i).length)/5)) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[]) ∧ (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := cutoff) (retention := 104)
    paths distinct nonempty simple free (by omega) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_of_synchronized_return_erasure paths simple free large hn hp dense long repair

end OnlineReachabilityPreservers
