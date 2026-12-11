import OnlineReachabilityPreservers.HalfFiveWeightedPartition

/-! Half-five cleaning with one opposite partner per vertex.
Support cohorts can exceed the width. Their shared ordering gives
the same rank cuts on paired rows, and a full-width chunk cannot
merge with another chunk in the fitted path partition. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

theorem OppositeAtVertex.mem_both {I V : Type*} [DecidableEq V] {rows : I → List V}
    {x : V} {i j : I} (h : OppositeAtVertex rows x i j) : x ∈ rows i ∧ x ∈ rows j := by
  obtain ⟨_, opposite | opposite⟩ := h
  · exact ⟨opposite.1.1, opposite.2.2.1⟩
  · exact ⟨opposite.2.2.1, opposite.1.1⟩

theorem OppositeAtVertex.ne_rows {I V : Type*} [DecidableEq V] {rows : I → List V}
    {x : V} {i j : I} (h : OppositeAtVertex rows x i j) : i ≠ j := by
  rintro rfl
  obtain ⟨_, ⟨forward, backward⟩ | ⟨forward, backward⟩⟩ := h <;>
    exact forward.2.2.asymm backward.2.2

/-- Half-two exclusion forces the entire common set of an opposite pair
to participate. Its common order is reversed in the two rows. -/
theorem oppositeAtVertex_of_common_of_opposite {I V : Type*} [LinearOrder I] [LinearOrder V]
    {rows : I → List V} (free : HalfBridgeFree (Before rows) 2)
    {i j : I} {x y : V} (seed : OppositeAtVertex rows x i j)
    (onI : y ∈ rows i) (onJ : y ∈ rows j) : OppositeAtVertex rows y i j := by
  by_cases same : y = x
  · exact same.symm ▸ seed
  obtain ⟨xI, xJ⟩ := seed.mem_both
  rcases listBefore_total onI xI same with iFirst | iSecond <;>
    rcases listBefore_total onJ xJ same with jFirst | jSecond
  · exact (no_parallel_list_steps free (by decide) seed.ne_rows iFirst jFirst).elim
  · exact ⟨x, Or.inl ⟨iFirst,jSecond⟩⟩
  · exact ⟨x, Or.inr ⟨jFirst,iSecond⟩⟩
  · exact (no_parallel_list_steps free (by decide) seed.ne_rows iSecond jSecond).elim

/-- Once a pair has an opposite comparison, the two local cohorts
use the same vertex set. -/
theorem localOppositeCohort_support_eq_inter {I V : Type*} [LinearOrder I] [LinearOrder V]
    {rows : I → List V} (free : HalfBridgeFree (Before rows) 2)
    {i j : I} {x : V} (seed : OppositeAtVertex rows x i j) :
    (by classical exact (rows i).toFinset.filter (fun y => OppositeAtVertex rows y i j)) =
      (rows i).toFinset ∩ (rows j).toFinset := by
  classical
  ext y
  simp only [mem_filter, List.mem_toFinset, mem_inter]
  exact ⟨fun h => ⟨h.1,h.2.mem_both.2⟩,
    fun h => ⟨h.1, oppositeAtVertex_of_common_of_opposite free seed h.1 h.2⟩⟩


/-- Of two different rank blocks containing members of the same cohort,
at least one is full. The final remainder is unique. -/
theorem at_least_one_full_orderBlock_of_ne {V : Type*} [LinearOrder V]
    (cohort : Finset V) {L : ℕ} (positive : 0 < L) {a b : ℕ}
    (aBound : a ≤ cohort.card / L) (bBound : b ≤ cohort.card / L) (different : a ≠ b) :
    (orderBlock cohort L a).card = L ∨ (orderBlock cohort L b).card = L := by
  rcases lt_or_gt_of_ne different with lt | gt
  · exact Or.inl (orderBlock_card_of_full _ positive (lt.trans_le bBound))
  · exact Or.inr (orderBlock_card_of_full _ positive (gt.trans_le aBound))

/-- A width-sized protected chunk is an entire packed piece. -/
theorem packed_piece_eq_of_full_protected_subset {V I J : Type*} [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {parent : J → I}
    (linked : I → V → V → Prop) {L : ℕ}
    (covers : ∀ ⦃i x⦄, x ∈ rows i → ∃ j, parent j = i ∧ x ∈ pieces j)
    (together : ∀ ⦃a b x y⦄, parent a = parent b →
      x ∈ pieces a → y ∈ pieces b → linked (parent a) x y → a = b)
    {a : J} (width : (pieces a).length ≤ L) {block : Finset V} {x : V}
    (full : block.card = L) (inside : block ⊆ (rows (parent a)).toFinset)
    (linksWithin : ∀ y ∈ block, linked (parent a) x y)
    (onA : x ∈ pieces a) : (pieces a).toFinset = block := by
  classical
  have contained : block ⊆ (pieces a).toFinset := by
    intro y on
    obtain ⟨b, same, onB⟩ := covers (List.mem_toFinset.mp (inside on))
    have eq := together same.symm onA onB (linksWithin y on)
    exact List.mem_toFinset.mpr (eq.symm ▸ onB)
  exact (eq_of_subset_of_card_le contained ((List.toFinset_card_le _).trans (width.trans_eq full.symm))).symm

private noncomputable def localOppositeCohortSet {I V : Type*} [LinearOrder V]
    (rows : I → List V) [DecidableEq I] (i : I) (key : I ⊕ V) : Finset V :=
  (rows i).toFinset.filter (fun x => localOppositeCohort rows i x = key)

private theorem localOppositeCohortSet_shared {I V : Type*} [LinearOrder I] [LinearOrder V]
    {rows : I → List V} (free : HalfBridgeFree (Before rows) 2)
    (unique : UniqueOppositePartnersAtVertices rows) {i j : I} {x : V}
    (seed : OppositeAtVertex rows x i j) :
    localOppositeCohortSet rows i (Sum.inl j) = (rows i).toFinset ∩ (rows j).toFinset := by
  ext y
  simp only [localOppositeCohortSet, mem_filter, List.mem_toFinset, mem_inter]
  constructor
  · rintro ⟨onI, key⟩
    exact ⟨onI, (oppositeAtVertex_of_cohort key).mem_both.2⟩
  · rintro ⟨onI, onJ⟩
    exact ⟨onI, localOppositeCohort_partner unique (oppositeAtVertex_of_common_of_opposite free seed onI onJ)⟩

private noncomputable def oppositeChunkKey {I V : Type*} [LinearOrder I] [LinearOrder V]
    (rows : I → List V) (L : ℕ) (i : I) (x : V) : (I ⊕ V) × ℕ :=
  let key := localOppositeCohort rows i x
  (key, (predecessors (localOppositeCohortSet rows i key) x).card / L)

private theorem mem_oppositeChunk {I V : Type*} [LinearOrder I] [LinearOrder V]
    (rows : I → List V) (L : ℕ) (i : I) (key : I ⊕ V) (a : ℕ) (x : V) :
    x ∈ orderBlock (localOppositeCohortSet rows i key) L a ↔
      x ∈ rows i ∧ oppositeChunkKey rows L i x = (key, a) := by
  constructor
  · intro h
    obtain ⟨inCohort, rank⟩ := mem_filter.mp h
    obtain ⟨on, same⟩ := mem_filter.mp inCohort
    refine ⟨List.mem_toFinset.mp on, Prod.ext same ?_⟩
    change (predecessors (localOppositeCohortSet rows i (localOppositeCohort rows i x)) x).card / L = a
    rwa [same]
  · rintro ⟨on, same⟩
    have keyEq : localOppositeCohort rows i x = key := congrArg Prod.fst same
    have rank := congrArg Prod.snd same
    change (predecessors (localOppositeCohortSet rows i (localOppositeCohort rows i x)) x).card / L = a at rank
    rw [keyEq] at rank
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr on, keyEq⟩, rank⟩


/-- Packing cannot put two distinct chunks of one cohort together:
at least one is a full-width chunk and occupies the packed row by itself. -/
private theorem packedCoincidence_iff_same_chunk {n p : ℕ} {J : Type*}
    (rows : Fin p → List (Fin n)) {pieces : J → List (Fin n)} {parent : J → Fin p}
    {L : ℕ} (positive : 0 < L) (width : ∀ i, (pieces i).length ≤ L)
    (covers : ∀ ⦃i x⦄, x ∈ rows i → ∃ j, parent j = i ∧ x ∈ pieces j)
    (together : ∀ ⦃a b x y⦄, parent a = parent b →
      x ∈ pieces a → y ∈ pieces b → oppositeChunkKey rows L (parent a) x =
        oppositeChunkKey rows L (parent a) y → a = b)
    {i : Fin p} {x y : Fin n} (onX : x ∈ rows i) (onY : y ∈ rows i)
    (same : localOppositeCohort rows i x = localOppositeCohort rows i y) :
    (∃ a, parent a = i ∧ x ∈ pieces a ∧ y ∈ pieces a) ↔
      oppositeChunkKey rows L i x = oppositeChunkKey rows L i y := by
  let key := localOppositeCohort rows i x
  let S := localOppositeCohortSet rows i key
  let rank (v : Fin n) := (predecessors S v).card / L
  have xKey : oppositeChunkKey rows L i x = (key, rank x) := rfl
  have yKey : oppositeChunkKey rows L i y = (key, rank y) := by
    have keyEq : localOppositeCohort rows i y = key := same.symm
    unfold oppositeChunkKey
    simp only [keyEq]
    rfl
  constructor
  · rintro ⟨a, ap, xa, ya⟩
    by_contra different
    have rankDifferent : rank x ≠ rank y := by
      intro eq
      exact different (xKey.trans ((congrArg (fun r => (key, r)) eq).trans yKey.symm))
    have separate {u v : Fin n} (uKey : oppositeChunkKey rows L i u = (key, rank u))
        (vKey : oppositeChunkKey rows L i v = (key, rank v))
        (ua : u ∈ pieces a) (va : v ∈ pieces a)
        (full : (orderBlock S L (rank u)).card = L) (ne : rank u ≠ rank v) : False := by
      let block := orderBlock S L (rank u)
      have blockInside : block ⊆ (rows (parent a)).toFinset := by
        intro t on
        rw [ap]
        exact List.mem_toFinset.mpr ((mem_oppositeChunk rows L i key (rank u) t).mp on).1
      have carries (t : Fin n) (on : t ∈ block) :
          oppositeChunkKey rows L (parent a) u = oppositeChunkKey rows L (parent a) t := by
        rw [ap, uKey]
        exact ((mem_oppositeChunk rows L i key (rank u) t).mp on).2.symm
      have eq := packed_piece_eq_of_full_protected_subset
        (fun i x y => oppositeChunkKey rows L i x = oppositeChunkKey rows L i y)
        (fun {_ _} h => covers h) (fun {_ _ _ _} a b c d => together a b c d)
        (width a) full blockInside carries ua
      have vBlock : v ∈ block := by
        change v ∈ orderBlock S L (rank u)
        rw [← eq]
        exact List.mem_toFinset.mpr va
      have overlap : oppositeChunkKey rows L i v = (key, rank u) :=
        ((mem_oppositeChunk rows L i key (rank u) v).mp vBlock).2
      exact ne ((congrArg Prod.snd (overlap.symm.trans vKey)))
    obtain full | full := at_least_one_full_orderBlock_of_ne S positive
      (Nat.div_le_div_right (card_filter_le _ _)) (Nat.div_le_div_right (card_filter_le _ _)) rankDifferent
    · exact separate xKey yKey xa ya full rankDifferent
    · exact separate yKey xKey ya xa full rankDifferent.symm
  · intro eq
    obtain ⟨a, ap, xa⟩ := covers onX
    obtain ⟨b, bp, yb⟩ := covers onY
    have samePiece := together (ap.trans bp.symm) xa yb (ap.symm ▸ eq)
    exact ⟨a, ap, xa, samePiece.symm ▸ yb⟩

private theorem exists_capped_path_partition_of_chunk_keys {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (width : 0 < L) (i : Fin p) :
    ∃ groups, CappedPathPartition (rows i).toFinset
      (fun x y => x ∈ rows i ∧ y ∈ rows i ∧ oppositeChunkKey rows L i x = oppositeChunkKey rows L i y)
      L groups := by
  classical
  refine CappedPathPartition.of_labels _ _ (oppositeChunkKey rows L i) _ ?_ ?_
  · rintro ⟨key, rank⟩
    have same : ((rows i).toFinset.filter (fun x => oppositeChunkKey rows L i x = (key, rank))) =
        orderBlock (localOppositeCohortSet rows i key) L rank := by
      ext x
      rw [mem_filter, List.mem_toFinset, mem_oppositeChunk]
    rw [same]
    exact orderBlock_card _ width _
  · intro x y on
    exact ⟨List.mem_toFinset.mpr on.1, List.mem_toFinset.mpr on.2.1, on.2.2⟩

private theorem alignedOppositePieces_of_packed_chunks {n p : ℕ} {J : Type*}
    (rows : Fin p → List (Fin n)) {pieces : J → List (Fin n)} {parent : J → Fin p}
    (free : HalfBridgeFree (Before rows) 2) (unique : UniqueOppositePartnersAtVertices rows)
    {L : ℕ} (positive : 0 < L) (width : ∀ i, (pieces i).length ≤ L)
    (covers : ∀ ⦃i x⦄, x ∈ rows i → ∃ j, parent j = i ∧ x ∈ pieces j)
    (together : ∀ ⦃a b x y⦄, parent a = parent b →
      x ∈ pieces a → y ∈ pieces b → oppositeChunkKey rows L (parent a) x =
        oppositeChunkKey rows L (parent a) y → a = b) :
    AlignedOppositePieces rows pieces parent := by
  intro i j x y forward backward
  have atX : OppositeAtVertex rows x i j := ⟨y, Or.inl ⟨forward,backward⟩⟩
  have atY : OppositeAtVertex rows y i j := ⟨x, Or.inr ⟨backward,forward⟩⟩
  have ix := localOppositeCohort_partner unique atX
  have iy := localOppositeCohort_partner unique atY
  have jx := localOppositeCohort_partner unique atX.symm
  have jy := localOppositeCohort_partner unique atY.symm
  have ci := localOppositeCohortSet_shared free unique atX
  have cj := localOppositeCohortSet_shared free unique atX.symm
  rw [packedCoincidence_iff_same_chunk rows positive width (fun {_ _} h => covers h)
        (fun {_ _ _ _} a b c d => together a b c d) forward.1 forward.2.1 (ix.trans iy.symm),
    packedCoincidence_iff_same_chunk rows positive width (fun {_ _} h => covers h)
        (fun {_ _ _ _} a b c d => together a b c d) backward.2.1 backward.1 (jx.trans jy.symm)]
  simp only [oppositeChunkKey, ix, iy, jx, jy, ci, cj, Prod.mk.injEq, true_and]
  rw [inter_comm (rows j).toFinset (rows i).toFinset]

/-- Split local opposite partners into aligned path pieces, preserving
mass and vertex occurrence counts, with at most one short piece per row on average. -/
theorem split_of_local_opposite_partners_with_profile_and_degrees {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      UniqueOppositePartnersAtVertices pieces ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  classical
  let links (i : Fin p) (x y : Fin n) :=
    x ∈ rows i ∧ y ∈ rows i ∧ oppositeChunkKey rows L i x = oppositeChunkKey rows L i y
  have pools : ∀ i, ∃ groups, CappedPathPartition (rows i).toFinset (links i) L groups :=
    exists_capped_path_partition_of_chunk_keys rows positive
  obtain ⟨sizes, pieces, simplePieces, safe, width, mass, degrees, remainder⟩ :=
    split_of_capped_path_partitions_preserving simple links pools
      (fun _ pieces => (∀ i, (pieces i).length ≤ L) →
        HalfBridgeFree (Before pieces) 5 ∧ UniqueOppositePartnersAtVertices pieces)
      (fun sizes pieces pieceSimple members covers steps apart together width => by
        have parentMono : Monotone (fun (i : Σₗ i : Fin p, Fin (sizes i)) => i.fst) := by
          intro i j h
          rcases Sigma.Lex.le_def.mp h with hlt | ⟨eq, _⟩
          · exact hlt.le
          · exact eq.le
        have aligned := alignedOppositePieces_of_packed_chunks rows
          (fun _ size => free (size.trans (by decide))) unique positive width
          (fun {_ _} h => covers h) (fun {_ _ _ _} ap xa ya eq =>
            together ap xa ya ⟨members xa, ap.symm ▸ members ya, eq⟩)
        exact ⟨halfFive_of_alignedOppositePieces free pieceSimple parentMono
            (fun {_ _ _} h => steps h) (fun {_ _ _} a b c d => apart a b c d) aligned,
          uniqueOppositePartnersAtVertices_of_disjoint_pieces unique
            (fun {_ _ _} h => steps h) (fun {_ _ _} a b c d => apart a b c d)⟩)
  obtain ⟨freePieces, uniquePieces⟩ := safe width
  exact ⟨sizes, pieces, simplePieces, freePieces, uniquePieces, width, mass, degrees, remainder⟩

/-- Split local opposite partners into aligned path pieces, preserving
the mass and leaving at most one short piece per original row on average. -/
theorem split_of_local_opposite_partners_with_profile {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      UniqueOppositePartnersAtVertices pieces ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  obtain ⟨sizes, pieces, simplePieces, freePieces, uniquePieces, width, mass, _, rem⟩ :=
    split_of_local_opposite_partners_with_profile_and_degrees rows simple free unique positive
  exact ⟨sizes, pieces, simplePieces, freePieces, uniquePieces, width, mass, rem⟩

/-- At half cutoff five, the original-average caps hold whenever each
row has at most one opposite partner at a given vertex. The partner can
vary with the vertex, and its intersection can exceed a path width. -/
theorem regularization_list_frozen_half_five_of_local_opposite_partners {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  let L := 4 * M / p
  by_cases enough : 2 * p ≤ M
  · have positive : 0 < L := (four_average_width hp long).1
    obtain ⟨sizes, pieces, simplePieces, freePieces, uniquePieces, width, mass, remainder⟩ :=
      split_of_local_opposite_partners_with_profile rows simple free unique positive
    let full := (univ : Finset (Σₗ i : Fin p, Fin (sizes i))).filter
      (fun i => L / 2 < (pieces i).length)
    have rest : (univ \ full).card ≤ p := by
      have same : univ \ full = univ.filter (fun i => (pieces i).length ≤ L / 2) := by
        ext i
        simp [full]
      rw [same]
      exact remainder
    exact regularization_list_frozen_half_five_of_piece_profile pieces freePieces uniquePieces
      simplePieces hn hp dense enough mass width
      ⟨full, fun i on => (mem_filter.mp on).2.le, rest⟩
  · obtain ⟨v,vFit,q,qFit,clean,nodup,allowed,lower,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long (by omega)
    exact ⟨v,vFit,q,qFit,clean,nodup,fun _ bound b _ => (allowed bound).false b,lower,upper,caps⟩


/-- Distinct nonempty rows have a distinct nonempty witness retaining
one eighth of the mass when opposite partners are unique at each vertex. -/
theorem regularization_literal_frozen_half_five_of_local_opposite_partners {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (unique : UniqueOppositePartnersAtVertices rows) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_local_opposite_partners
        rows (fun i => (valid i).2) free unique hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩


/-- Saturate marked vertices under the aligned opposite-cohort chunks. -/
noncomputable def protectedAlignedPathVertices {n p : ℕ}
    (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) (marked : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (rows i).toFinset.filter fun x =>
    ∃ y ∈ marked, oppositeChunkKey rows L i x = oppositeChunkKey rows L i y

private noncomputable def protectedAlignedPathLabel {n p : ℕ} (rows : Fin p → List (Fin n))
    (L : ℕ) (marked : Fin p → Finset (Fin n)) (i : Fin p) (x : Fin n) :
    Option ((Fin p ⊕ Fin n) × ℕ) :=
  if (rows i).length ≤ L ∨ x ∈ protectedAlignedPathVertices rows L i (marked i)
    then none else some (oppositeChunkKey rows L i x)

private theorem protectedAlignedPathLabel_eq_of_chunk {n p L : ℕ} {rows : Fin p → List (Fin n)}
    {marked : Fin p → Finset (Fin n)} {i : Fin p} {x y : Fin n} (onX : x ∈ rows i)
    (onY : y ∈ rows i) (key : oppositeChunkKey rows L i x = oppositeChunkKey rows L i y) :
    protectedAlignedPathLabel rows L marked i x = protectedAlignedPathLabel rows L marked i y := by
  have together : x ∈ protectedAlignedPathVertices rows L i (marked i) ↔
      y ∈ protectedAlignedPathVertices rows L i (marked i) := by
    simp only [protectedAlignedPathVertices, mem_filter, List.mem_toFinset, onX, onY, true_and, key]
  simp only [protectedAlignedPathLabel, together, key]

private theorem protectedAlignedPathLabel_fiber_le {n p L : ℕ} (rows : Fin p → List (Fin n))
    (marked : Fin p → Finset (Fin n)) (i : Fin p) (positive : 0 < L)
    (fits : (protectedAlignedPathVertices rows L i (marked i)).card ≤ L)
    (label : Option ((Fin p ⊕ Fin n) × ℕ)) :
    ((rows i).toFinset.filter (fun x => protectedAlignedPathLabel rows L marked i x = label)).card ≤ L := by
  classical
  by_cases short : (rows i).length ≤ L
  · exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans short)
  cases label with
  | none =>
    refine (card_le_card (t := protectedAlignedPathVertices rows L i (marked i)) ?_).trans fits
    intro x mem
    have hit := (mem_filter.mp mem).2
    by_contra missing
    simp [protectedAlignedPathLabel, short, missing] at hit
  | some witness =>
    obtain ⟨key, rank⟩ := witness
    refine (card_le_card (t := orderBlock (localOppositeCohortSet rows i key) L rank) ?_).trans
      (orderBlock_card _ positive _)
    intro x mem
    obtain ⟨inRow, label⟩ := mem_filter.mp mem
    by_cases hit : x ∈ protectedAlignedPathVertices rows L i (marked i)
    · simp [protectedAlignedPathLabel, short, hit] at label
    · have same : oppositeChunkKey rows L i x = (key, rank) := by
        simpa [protectedAlignedPathLabel, short, hit] using label
      exact (mem_oppositeChunk rows L i key rank x).mpr ⟨List.mem_toFinset.mp inRow,same⟩

private theorem split_of_local_opposite_partners_with_labels {n p L : ℕ} {A : Type*} [DecidableEq A]
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L) (label : Fin p → Fin n → A)
    (fits : ∀ i a, ((rows i).toFinset.filter fun x => label i x = a).card ≤ L)
    (chunk : ∀ {i x y}, x ∈ rows i → y ∈ rows i →
      oppositeChunkKey rows L i x = oppositeChunkKey rows L i y → label i x = label i y)
    (short : ∀ {i x y}, x ∈ rows i → y ∈ rows i → (rows i).length ≤ L → label i x = label i y) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧
      AlignedOppositePieces rows pieces (fun i => i.fst) ∧
      (∀ ⦃i x⦄, x ∈ pieces i → x ∈ rows i.fst) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∀ ⦃i j x y⦄, i.fst = j.fst → x ∈ pieces i → y ∈ pieces j →
        label i.fst x = label i.fst y → i = j) ∧
      (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  classical
  let links (i : Fin p) (x y : Fin n) := x ∈ rows i ∧ y ∈ rows i ∧ label i x = label i y
  have pools (i : Fin p) : ∃ groups, CappedPathPartition (rows i).toFinset (links i) L groups := by
    refine CappedPathPartition.of_labels _ _ (label i) _ (fits i) ?_
    intro x y on
    exact ⟨List.mem_toFinset.mpr on.1, List.mem_toFinset.mpr on.2.1, on.2.2⟩
  obtain ⟨sizes, pieces, pieceSimple, profile, width, mass, degrees, remainder⟩ :=
    split_of_capped_path_partitions_preserving simple links pools
      (fun sizes pieces => (∀ i, (pieces i).length ≤ L) →
        AlignedOppositePieces rows pieces (fun i => i.fst) ∧
        (∀ ⦃i x⦄, x ∈ pieces i → x ∈ rows i.fst) ∧
        (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
        (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
        (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
        (∀ ⦃i j x y⦄, i.fst = j.fst → x ∈ pieces i → y ∈ pieces j →
          label i.fst x = label i.fst y → i = j))
      (fun sizes pieces pieceSimple members covers steps apart together width => by
        have aligned := alignedOppositePieces_of_packed_chunks rows free unique positive width
          (fun {_ _} h => covers h) (fun {_ _ _ _} same left right key =>
            together same left right ⟨members left, same.symm ▸ members right,
              chunk (members left) (same.symm ▸ members right) key⟩)
        refine ⟨aligned, fun {_ _} h => members h, fun {_ _ _} h => steps h, fun {_ _ _} h => apart h, ?_, ?_⟩
        · intro i j same narrow onI onJ
          obtain ⟨x, left⟩ := List.exists_mem_of_ne_nil (pieces i) onI
          obtain ⟨y, right⟩ := List.exists_mem_of_ne_nil (pieces j) onJ
          exact together same left right ⟨members left, same.symm ▸ members right,
            short (members left) (same.symm ▸ members right) narrow⟩
        · intro i j x y same left right equal
          exact together same left right ⟨members left, same.symm ▸ members right, equal⟩)
  obtain ⟨aligned, members, steps, apart, intact, cohabit⟩ := profile width
  exact ⟨sizes, pieces, pieceSimple, aligned, fun {i x} => @members i x, fun {i x y} => @steps i x y, fun {i j x} => @apart i j x,
    fun {i j} => @intact i j, fun {i j x y} => @cohabit i j x y, width, mass, degrees, remainder⟩

/-- Keep all marked vertices of each row in one aligned piece when
their chunk saturation fits the cap. Every short row stays intact,
and the mass, degrees, and short-piece count have the same guarantees. -/
theorem split_of_local_opposite_partners_with_protected_vertices {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L) (marked : Fin p → Finset (Fin n))
    (fits : ∀ i, (protectedAlignedPathVertices rows L i (marked i)).card ≤ L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧
      AlignedOppositePieces rows pieces (fun i => i.fst) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∀ ⦃i j x y⦄, i.fst = j.fst → x ∈ pieces i → y ∈ pieces j →
        x ∈ marked i.fst → y ∈ marked i.fst → i = j) ∧
      (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  obtain ⟨sizes,pieces,valid,aligned,members,steps,apart,intact,together,width,mass,degrees,remainder⟩ :=
    split_of_local_opposite_partners_with_labels rows simple free unique positive (protectedAlignedPathLabel rows L marked)
      (fun i => protectedAlignedPathLabel_fiber_le rows marked i positive (fits i))
      (fun {_ _ _} => protectedAlignedPathLabel_eq_of_chunk)
      (fun {_ _ _} _ _ short => by simp [protectedAlignedPathLabel, short])
  refine ⟨sizes,pieces,valid,aligned,fun {i x y} => @steps i x y,fun {i j x} => @apart i j x,
    fun {i j} => @intact i j,?_,width,mass,degrees,remainder⟩
  intro i j x y same left right markX markY
  have inRowX : x ∈ rows i.fst := members left
  have inRowY : y ∈ rows i.fst := same.symm ▸ members right
  have coreX : x ∈ protectedAlignedPathVertices rows L i.fst (marked i.fst) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr inRowX,x,markX,rfl⟩
  have coreY : y ∈ protectedAlignedPathVertices rows L i.fst (marked i.fst) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr inRowY,y,markY,rfl⟩
  exact together same left right (by simp [protectedAlignedPathLabel, coreX, coreY])

/-- Partner-unique opposite comparisons can be aligned without cutting
a row that already fits the width. The split preserves each original
vertex degree and has at most one short remainder per original row. -/
theorem split_of_local_opposite_partners_keeping_short_rows_intact {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧
      AlignedOppositePieces rows pieces (fun i => i.fst) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  have fits : ∀ i, (protectedAlignedPathVertices rows L i ∅).card ≤ L := by
    intro i
    simp [protectedAlignedPathVertices]
  obtain ⟨sizes,pieces,proper,aligned,steps,apart,intact,_,width,mass,degrees,remainder⟩ :=
    split_of_local_opposite_partners_with_protected_vertices rows simple free unique positive (fun _ => ∅) fits
  exact ⟨sizes,pieces,proper,aligned,fun {i x y} => @steps i x y,fun {i j x} => @apart i j x,
    fun {i j} => @intact i j,width,mass,degrees,remainder⟩

private def alignedPathLinkedPair {n p L : ℕ} (rows : Fin p → List (Fin n))
    (links : Fin p → Fin n → Fin n → Prop) (i : Fin p) (x y : Fin n) : Prop :=
  x ∈ rows i ∧ y ∈ rows i ∧
    ((rows i).length ≤ L ∨ oppositeChunkKey rows L i x = oppositeChunkKey rows L i y ∨ links i x y)

/-- The row component generated by requested pairs and whole aligned chunks.
Every nonempty row that fits the width has one occupied component. -/
noncomputable def linkedAlignedPathVertices {n p : ℕ} (rows : Fin p → List (Fin n)) (L : ℕ)
    (links : Fin p → Fin n → Fin n → Prop) (i : Fin p) (x : Fin n) : Finset (Fin n) := by
  classical
  exact (rows i).toFinset.filter fun y => Relation.EqvGen (alignedPathLinkedPair (L := L) rows links i) x y

private theorem linkedAlignedPathVertices_eq {n p L : ℕ} {rows : Fin p → List (Fin n)}
    {links : Fin p → Fin n → Fin n → Prop} {i : Fin p} {x y : Fin n}
    (step : alignedPathLinkedPair (L := L) rows links i x y) :
    linkedAlignedPathVertices rows L links i x = linkedAlignedPathVertices rows L links i y := by
  have connected := Relation.EqvGen.rel _ _ step
  ext z
  simp only [linkedAlignedPathVertices, mem_filter]
  exact and_congr_right fun _ => ⟨fun h => Relation.EqvGen.trans y x z (Relation.EqvGen.symm x y connected) h,
    fun h => Relation.EqvGen.trans x y z connected h⟩

/-- Pack the linked components when each fits the width. Independent
components can use different pieces within the same row. -/
theorem split_of_local_opposite_partners_with_linked_vertices {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L) (links : Fin p → Fin n → Fin n → Prop)
    (fits : ∀ i x, x ∈ rows i → (linkedAlignedPathVertices rows L links i x).card ≤ L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧
      AlignedOppositePieces rows pieces (fun i => i.fst) ∧
      (∀ ⦃i x y⦄, Before pieces i x y → Before rows i.fst x y) ∧
      (∀ ⦃i j x⦄, i ≠ j → i.fst = j.fst → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ ⦃i j⦄, i.fst = j.fst → (rows i.fst).length ≤ L → pieces i ≠ [] → pieces j ≠ [] → i = j) ∧
      (∀ ⦃i j x y⦄, i.fst = j.fst → x ∈ pieces i → y ∈ pieces j → links i.fst x y → i = j) ∧
      (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      (∀ v, (occurrences (fun i => (pieces i).toFinset) v).card =
        (occurrences (fun i => (rows i).toFinset) v).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L / 2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  classical
  let label := linkedAlignedPathVertices rows L links
  have cap (i : Fin p) (a : Finset (Fin n)) :
      ((rows i).toFinset.filter fun x => label i x = a).card ≤ L := by
    by_cases representative : ∃ x ∈ rows i, label i x = a
    · obtain ⟨x,on,same⟩ := representative
      refine (card_le_card (t := label i x) ?_).trans (fits i x on)
      intro y included
      obtain ⟨present,eq⟩ := mem_filter.mp included
      have reflexive : y ∈ label i y := mem_filter.mpr ⟨present,Relation.EqvGen.refl _⟩
      exact (eq.trans same.symm) ▸ reflexive
    · have empty : (rows i).toFinset.filter (fun x => label i x = a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x on
        obtain ⟨present,eq⟩ := mem_filter.mp on
        exact representative ⟨x,List.mem_toFinset.mp present,eq⟩
      simp [empty]
  obtain ⟨sizes,pieces,valid,aligned,members,steps,apart,intact,together,width,mass,degrees,remainder⟩ :=
    split_of_local_opposite_partners_with_labels rows simple free unique positive label cap
      (fun {_ _ _} x y chunk => linkedAlignedPathVertices_eq ⟨x,y,Or.inr (Or.inl chunk)⟩)
      (fun {_ _ _} x y short => linkedAlignedPathVertices_eq ⟨x,y,Or.inl short⟩)
  refine ⟨sizes,pieces,valid,aligned,fun {i x y} => @steps i x y,fun {i j x} => @apart i j x,
    fun {i j} => @intact i j,?_,width,mass,degrees,remainder⟩
  intro i j x y same left right link
  exact together same left right
    (linkedAlignedPathVertices_eq ⟨members left,same.symm ▸ members right,Or.inr (Or.inr link)⟩)

/-- Occupied labels that have an opposite partner on another row. -/
noncomputable def partneredLabels {n p : ℕ} (rows : Fin p → List (Fin n)) (i : Fin p) : Finset (Fin n) := by
  classical
  exact (rows i).toFinset.filter fun x => ∃ j, OppositeAtVertex rows x i j

/-- Double-count partnered labels for the load profile only. The actual
pieces still partition the original incidences and obey the same width. -/
theorem split_of_weighted_opposite_partners {n p L : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (positive : 0 < L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List (Fin n)),
      (∀ i, (pieces i).Nodup) ∧ HalfBridgeFree (Before pieces) 5 ∧
      UniqueOppositePartnersAtVertices pieces ∧ (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (rows i).length ∧
      ∃ load : (Σₗ i : Fin p, Fin (sizes i)) → ℕ, (∀ i, (pieces i).length ≤ load i) ∧
        (∑ i, load i) ≤ (∑ i, (rows i).length) + ∑ i, (partneredLabels rows i).card ∧
        ({i ∈ univ | load i < L} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  classical
  let heavy := partneredLabels rows
  let links (i : Fin p) (x y : Fin n) :=
    x ∈ heavy i ∧ y ∈ heavy i ∧ oppositeChunkKey rows L i x = oppositeChunkKey rows L i y
  have pools (i : Fin p) : ∃ groups, CappedPathPartition (rows i).toFinset (links i) L groups ∧
      ∀ a ∈ groups, ∀ b ∈ groups, cellLoad (heavy i) a < L → cellLoad (heavy i) b < L → a = b := by
    have sub : heavy i ⊆ (rows i).toFinset := filter_subset _ _
    apply weighted_partition positive sub
    apply CappedPathPartition.of_labels _ _ (oppositeChunkKey rows L i) _ _ (fun _ _ h => h)
    rintro ⟨key,rank⟩
    refine le_trans (card_le_card ?_) (orderBlock_card (localOppositeCohortSet rows i key) positive rank)
    intro x hx
    obtain ⟨on,eq⟩ := mem_filter.mp hx
    exact (mem_oppositeChunk rows L i key rank x).mpr ⟨List.mem_toFinset.mp (sub on),eq⟩
  obtain ⟨sizes,pieces,simplePieces,safe,width,mass,profile⟩ :=
    split_of_weighted_capped_path_partitions simple links heavy pools
      (fun _ pieces => HalfBridgeFree (Before pieces) 5 ∧ UniqueOppositePartnersAtVertices pieces)
      (fun sizes pieces pieceSimple width members covers steps apart together => by
        have parentMono : Monotone (fun (i : Σₗ i : Fin p, Fin (sizes i)) => i.fst) := by
          intro i j h
          rcases Sigma.Lex.le_def.mp h with hlt | ⟨eq, _⟩
          · exact hlt.le
          · exact eq.le
        have aligned : AlignedOppositePieces rows pieces (fun j => j.fst) := by
          apply alignedOppositePieces_of_packed_chunks rows (fun _ h => free (h.trans (by decide)))
            unique positive width (fun {_ _} h => covers h)
          intro a b x y parent xa yb eq
          have key : localOppositeCohort rows a.fst x = localOppositeCohort rows a.fst y :=
            congrArg Prod.fst eq
          have left := members xa
          have right : y ∈ rows a.fst := parent.symm ▸ members yb
          by_cases hx : ∃ j, OppositeAtVertex rows x a.fst j
          · obtain ⟨j,hj⟩ := hx
            have hy := oppositeAtVertex_of_cohort (key.symm.trans (localOppositeCohort_partner unique hj))
            exact together parent xa yb ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr left, j,hj⟩,
              mem_filter.mpr ⟨List.mem_toFinset.mpr right,j,hy⟩,eq⟩
          · have same : x = y := by
              unfold localOppositeCohort at key
              rw [dite_eq_right hx] at key
              split at key
              · contradiction
              · exact Sum.inr.inj key
            exact Classical.byContradiction fun ne => apart ne parent xa (same.symm ▸ yb)
        exact ⟨halfFive_of_alignedOppositePieces free pieceSimple parentMono
            (fun {_ _ _} h => steps h) (fun {_ _ _} a b c d => apart a b c d) aligned,
          uniqueOppositePartnersAtVertices_of_disjoint_pieces unique
            (fun {_ _ _} h => steps h) (fun {_ _ _} a b c d => apart a b c d)⟩)
  exact ⟨sizes,pieces,simplePieces,safe.1,safe.2,width,mass,profile⟩

end OnlineReachabilityPreservers
