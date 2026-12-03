import OnlineReachabilityPreservers.DegreeFirstSupportedCleaning
import OnlineReachabilityPreservers.HalfFivePairThresholdRepair

/-!
# Half-five path cuts and matching of occupied piece pairs

After degree threshold repair, the live path-cut conflicts are exactly
the disagreements in piece membership across the shared copies of two
rows. The occupied pairs of pieces carry incidence weights. Matching
them gives a second deletion set, and a fitting rectangle with positive
rounded margin gives a cleaner at the original averages.
-/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

variable {n p : ℕ}

/-- The path-piece indices of a shared degree copy in an ordered row pair. -/
def degreeFirstPairCell (paths : Fin p → List (Fin n)) (D L : ℕ) (a b : Fin p)
    (v : ListVertexBlockIndex paths D) : ℕ × ℕ :=
  (((splitListVertices paths D a).idxOf v)/L,((splitListVertices paths D b).idxOf v)/L)

/-- Equal degree copies shared by two input rows appear in reversed order.
The path-piece index increases weakly in one row and decreases in the other. -/
theorem degreeFirstPairCell_monotone {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2)
    {a b : Fin p} (rows : a ≠ b) {x y : ListVertexBlockIndex paths D}
    (step : Before (splitListVertices paths D) a x y)
    (otherX : x ∈ splitListVertices paths D b) (otherY : y ∈ splitListVertices paths D b) :
    (degreeFirstPairCell paths D L a b x).1 ≤ (degreeFirstPairCell paths D L a b y).1 ∧
    (degreeFirstPairCell paths D L a b y).2 ≤ (degreeFirstPairCell paths D L a b x).2 := by
  have reverse : Before (splitListVertices paths D) b y x := by
    rcases listBefore_total otherX otherY (listBefore_ne step) with forward | backward
    · exact (no_parallel_list_steps two le_rfl rows (splitListVertices_step (simple a) step)
         (splitListVertices_step (simple b) forward)).elim
    · exact backward
  exact ⟨Nat.div_le_div_right step.2.2.le,Nat.div_le_div_right reverse.2.2.le⟩

/-- In each row pair, the occupied piece pairs form a matching. Multiple
vertices can belong to the same piece pair. -/
def DegreeFirstPairCellMatching (paths : Fin p → List (Fin n)) (D L : ℕ)
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)) :
    Prop :=
  ∀ {j k q r : ListBlockIndex (splitListVertices paths D) L}
    {x y : ListVertexBlockIndex paths D}, j.fst < k.fst →
    (j,x) ∈ support → (k,x) ∈ support → (q,y) ∈ support → (r,y) ∈ support →
    q.fst = j.fst → r.fst = k.fst → (j = q ↔ k = r)

/-- With the original row order reversed on common vertices, a mismatch
between their piece-pair labels gives a supported path-cut conflict. -/
theorem degreeFirstPairCellMatching_of_no_supportedDegreeFirstConflict
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (clear : ∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L support a b) :
    DegreeFirstPairCellMatching paths D L support := by
  intro j k q r x y rows jOn kOn qOn rOn sameFirst sameLast
  let copies := splitListVertices paths D
  let raw := listRegularizedPaths paths D L
  have inPiece {i v} (on : (i,v) ∈ support) : v ∈ raw i := (mem_pieceIncidences.mp (valid on)).2
  have firstX : x ∈ copies j.fst := (mem_localPathBlock.mp (inPiece jOn)).1
  have lastX : x ∈ copies k.fst := (mem_localPathBlock.mp (inPiece kOn)).1
  have firstY : y ∈ copies j.fst := sameFirst ▸ (mem_localPathBlock.mp (inPiece qOn)).1
  have lastY : y ∈ copies k.fst := sameLast ▸ (mem_localPathBlock.mp (inPiece rOn)).1
  by_cases equal : x = y
  · subst y
    have joinFirst : q = j := by
      by_contra ne
      exact splitListPaths_disjoint ne sameFirst (inPiece qOn) (inPiece jOn)
    have joinLast : r = k := by
      by_contra ne
      exact splitListPaths_disjoint ne sameLast (inPiece rOn) (inPiece kOn)
    simp [joinFirst,joinLast]
  have reverse {u v : ListVertexBlockIndex paths D}
      (forward : Before copies j.fst u v) (lastU : u ∈ copies k.fst) (lastV : v ∈ copies k.fst) :
      Before copies k.fst v u := by
    rcases listBefore_total lastU lastV (listBefore_ne forward) with parallel | reverse
    · exact (no_parallel_list_steps two le_rfl rows.ne (splitListVertices_step (simple _) forward)
        (splitListVertices_step (simple _) parallel)).elim
    · exact reverse
  have inside {i : ListBlockIndex (splitListVertices paths D) L} {u v : ListVertexBlockIndex paths D}
      (h : Before copies i.fst u v) (onU : u ∈ raw i) (onV : v ∈ raw i) : Before raw i u v := by
    have sub : (raw i).Sublist (copies i.fst) := List.filter_sublist
    let parentRows (j : ListBlockIndex (splitListVertices paths D) L) := copies j.fst
    have step : Before parentRows i u v := h
    exact (listBefore_sublist_iff (paths := parentRows) (cut := raw) (i := i)
      (splitListVertices_simple paths D i.fst (simple _)) sub onU onV).mpr step
  obtain forward | backward := listBefore_total firstX firstY equal
  · have other := reverse forward lastX lastY
    constructor
    · intro join
      by_contra apart
      have rStep : Before raw j x y := inside forward (inPiece jOn) (join.symm ▸ inPiece qOn)
      exact clear (show SupportedDegreeFirstConflict paths D L support (q,y) (r,y) from
        ⟨qOn,rOn,by simpa only [sameFirst,sameLast] using rows,x,j,k,sameFirst.symm,sameLast.symm,
          jOn,kOn,sameFirst.symm ▸ forward,sameLast.symm ▸ other,Or.inr ⟨rfl,Or.inr
          ⟨apart,join ▸ rStep⟩⟩⟩)
    · intro join
      by_contra apart
      have rStep : Before raw k y x := inside other (join.symm ▸ inPiece rOn) (inPiece kOn)
      exact clear (show SupportedDegreeFirstConflict paths D L support (q,y) (r,y) from
        ⟨qOn,rOn,by simpa only [sameFirst,sameLast] using rows,x,j,k,sameFirst.symm,sameLast.symm,
          jOn,kOn,sameFirst.symm ▸ forward,sameLast.symm ▸ other,Or.inr ⟨rfl,Or.inl
          ⟨apart,join ▸ rStep⟩⟩⟩)
  · have other := reverse backward lastY lastX
    constructor
    · intro join
      by_contra apart
      have rStep : Before raw j y x := inside backward (join.symm ▸ inPiece qOn) (inPiece jOn)
      exact clear (show SupportedDegreeFirstConflict paths D L support (j,x) (k,x) from
        ⟨jOn,kOn,rows,y,q,r,sameFirst,sameLast,qOn,rOn,backward,other,Or.inr ⟨rfl,Or.inr
          ⟨fun equal => apart equal.symm,rStep⟩⟩⟩)
    · intro join
      by_contra apart
      have rStep : Before raw k x y := inside other (inPiece kOn) (join.symm ▸ inPiece rOn)
      exact clear (show SupportedDegreeFirstConflict paths D L support (j,x) (k,x) from
        ⟨jOn,kOn,rows,y,q,r,sameFirst,sameLast,qOn,rOn,backward,other,Or.inr ⟨rfl,Or.inl
          ⟨fun equal => apart equal.symm,rStep⟩⟩⟩)

/-- Matching the live piece pairs and deleting the degree threshold mask
clears every supported conflict of the degree-first split. -/
theorem no_supportedDegreeFirstConflict_of_threshold_of_pair_matching
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (threshold : Fin p → Fin p → ℕ)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (kept : ∀ {cell}, cell ∈ support →
      (cell.1.fst,cell.2) ∉ degreePairThresholdDeletion paths D threshold)
    (matching : DegreeFirstPairCellMatching paths D L support) :
    ∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L support a b := by
  intro a b edge
  obtain ⟨aOn,bOn,rows,x,q,r,qParent,rParent,qOn,rOn,forward,backward,kind⟩ := edge
  rcases kind with ⟨same,different⟩ | ⟨same,⟨qDiff,back⟩ | ⟨rDiff,ahead⟩⟩
  · let copies := splitListVertices paths D
    have onPair : (a.1.fst,b.1.fst) ∈ (univ : Finset (Fin p × Fin p)).filter fun j => j.1 < j.2 :=
      mem_filter.mpr ⟨mem_univ _,rows⟩
    have erase {v : ListVertexBlockIndex paths D}
        (mark : v ∈ degreePairThresholdVertices paths D a.1.fst b.1.fst (threshold a.1.fst b.1.fst)) :
        (a.1.fst,v) ∈ degreePairThresholdDeletion paths D threshold :=
      mem_biUnion.mpr ⟨(a.1.fst,b.1.fst),onPair,mem_image_of_mem _ mark⟩
    by_cases early : (copies a.1.fst).idxOf x < threshold a.1.fst b.1.fst
    · have marked := erase (mem_union_left _ (mem_filter.mpr
        ⟨mem_inter.mpr ⟨List.mem_toFinset.mpr forward.1,List.mem_toFinset.mpr backward.2.1⟩,early⟩))
      exact kept qOn (qParent.symm ▸ marked)
    · have mark : a.2 ∈ separatedDegreePairVertices paths D a.1.fst b.1.fst :=
        mem_filter.mpr ⟨List.mem_toFinset.mpr forward.2.1,b.2,
          List.mem_toFinset.mpr backward.1,same.symm,fun equal => different (congrArg (fun v => v.snd.val) equal.symm)⟩
      exact kept aOn (erase (mem_union_right _ (mem_filter.mpr
        ⟨mark,(le_of_not_gt early).trans forward.2.2.le⟩)))
  · have rSame : r = b.1 := by
      by_contra ne
      exact splitListPaths_disjoint ne rParent (mem_pieceIncidences.mp (valid rOn)).2 back.2.1
    exact qDiff ((matching rows aOn (same.symm ▸ bOn) qOn rOn qParent rParent).mpr rSame.symm).symm
  · have qSame : q = a.1 := by
      by_contra ne
      exact splitListPaths_disjoint ne qParent (mem_pieceIncidences.mp (valid qOn)).2 ahead.1
    exact rDiff ((matching rows aOn (same.symm ▸ bOn) qOn rOn qParent rParent).mp qSame.symm).symm

/-- After threshold repair, supported conflicts are absent exactly when
the occupied shared piece pairs form a matching on each row pair. -/
theorem no_supportedDegreeFirstConflict_iff_pair_matching_after_threshold
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2)
    (threshold : Fin p → Fin p → ℕ)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (kept : ∀ {cell}, cell ∈ support →
      (cell.1.fst,cell.2) ∉ degreePairThresholdDeletion paths D threshold) :
    (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L support a b) ↔
      DegreeFirstPairCellMatching paths D L support :=
  ⟨degreeFirstPairCellMatching_of_no_supportedDegreeFirstConflict simple two valid,
    no_supportedDegreeFirstConflict_of_threshold_of_pair_matching threshold valid kept⟩

/-- The copied labels with a retained incidence in both rows. -/
def sharedDegreeCopies {paths : Fin p → List (Fin n)} {D L : ℕ}
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))
    (a b : Fin p) : Finset (ListVertexBlockIndex paths D) :=
  ((support.filter fun c => c.1.fst = a).image Prod.snd) ∩
    ((support.filter fun c => c.1.fst = b).image Prod.snd)

theorem mem_sharedDegreeCopies {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    {a b : Fin p} {x : ListVertexBlockIndex paths D} :
    x ∈ sharedDegreeCopies support a b ↔
      (∃ j, j.fst = a ∧ (j,x) ∈ support) ∧ (∃ k, k.fst = b ∧ (k,x) ∈ support) := by
  simp only [sharedDegreeCopies, mem_inter, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨⟨j,_,⟨jOn,parentA⟩,rfl⟩,⟨k,_,⟨kOn,parentB⟩,rfl⟩⟩
    exact ⟨⟨j,parentA,jOn⟩,⟨k,parentB,kOn⟩⟩
  · rintro ⟨⟨j,parentA,jOn⟩,⟨k,parentB,kOn⟩⟩
    exact ⟨⟨j,x,⟨jOn,parentA⟩,rfl⟩,⟨k,x,⟨kOn,parentB⟩,rfl⟩⟩

/-- A set of piece pairs is a matching when neither coordinate can be
repeated on different pairs. -/
def PiecePairMatching (pairs : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃u v⦄, u ∈ pairs → v ∈ pairs → (u.1 = v.1 ↔ u.2 = v.2)

theorem PiecePairMatching.mono {small large : Finset (ℕ × ℕ)}
    (matching : PiecePairMatching large) (sub : small ⊆ large) : PiecePairMatching small :=
  fun _ _ ux vx => matching (sub ux) (sub vx)

private theorem degreeFirstPairCell_label_eq {paths : Fin p → List (Fin n)} {D L : ℕ}
    {j q : ListBlockIndex (splitListVertices paths D) L} {x y : ListVertexBlockIndex paths D}
    (sameRow : q.fst = j.fst)
    (xOn : x ∈ listRegularizedPaths paths D L j) (yOn : y ∈ listRegularizedPaths paths D L q) :
    (splitListVertices paths D j.fst).idxOf x/L = (splitListVertices paths D j.fst).idxOf y/L
      ↔ j = q := by
  rcases j with ⟨j, index⟩
  rcases q with ⟨q, other⟩
  change q = j at sameRow
  subst q
  have first : (splitListVertices paths D j).idxOf x/L = index.val := (mem_localPathBlock.mp xOn).2
  have last : (splitListVertices paths D j).idxOf y/L = other.val := (mem_localPathBlock.mp yOn).2
  constructor
  · intro equal
    exact congrArg (Sigma.mk j) (Fin.ext (first.symm.trans (equal.trans last)))
  · intro equal
    have same := congrArg (fun b : ListBlockIndex (splitListVertices paths D) L => b.snd.val) equal
    exact first.trans (same.trans last.symm)

/-- The matching criterion uses only the two numerical piece labels of
each shared copy. -/
theorem degreeFirstPairCellMatching_iff_piece_pair_matching {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ) :
    DegreeFirstPairCellMatching paths D L support ↔
      ∀ a b, a < b → PiecePairMatching ((sharedDegreeCopies support a b).image
        (degreeFirstPairCell paths D L a b)) := by
  have rawOn {j v} (on : (j,v) ∈ support) : v ∈ listRegularizedPaths paths D L j :=
    (mem_pieceIncidences.mp (valid on)).2
  constructor
  · intro matching a b rows _ _ ux vx
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ux
    obtain ⟨y,hy,rfl⟩ := mem_image.mp vx
    obtain ⟨⟨j,ja,jOn⟩,⟨k,kb,kOn⟩⟩ := mem_sharedDegreeCopies.mp hx
    obtain ⟨⟨q,qa,qOn⟩,⟨r,rb,rOn⟩⟩ := mem_sharedDegreeCopies.mp hy
    subst a
    subst b
    have agrees := matching rows jOn kOn qOn rOn qa rb
    have first := degreeFirstPairCell_label_eq qa (rawOn jOn) (rawOn qOn)
    have last := degreeFirstPairCell_label_eq rb (rawOn kOn) (rawOn rOn)
    exact first.trans (agrees.trans last.symm)
  · intro matching j k q r x y rows jOn kOn qOn rOn qa rb
    have hx := mem_sharedDegreeCopies.mpr ⟨⟨j,rfl,jOn⟩,⟨k,rfl,kOn⟩⟩
    have hy := mem_sharedDegreeCopies.mpr ⟨⟨q,qa,qOn⟩,⟨r,rb,rOn⟩⟩
    have agrees := matching _ _ rows (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have first := degreeFirstPairCell_label_eq qa (rawOn jOn) (rawOn qOn)
    have last := degreeFirstPairCell_label_eq rb (rawOn kOn) (rawOn rOn)
    exact first.symm.trans (agrees.trans last)

/-- Among the occupied pairs, a larger earlier-row piece index can
only be paired with a weakly smaller later-row piece index. -/
def PiecePairAntitone (pairs : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃u v⦄, u ∈ pairs → v ∈ pairs → u.1 < v.1 → v.2 ≤ u.2

theorem degreeFirstPairCells_antitone {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    {a b : Fin p} (rows : a ≠ b) :
    PiecePairAntitone ((sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b)) := by
  have inRow {i x} (on : (i,x) ∈ support) : x ∈ splitListVertices paths D i.fst :=
    (mem_localPathBlock.mp (mem_pieceIncidences.mp (valid on)).2).1
  intro u v uOn vOn increases
  obtain ⟨x,hx,rfl⟩ := mem_image.mp uOn
  obtain ⟨y,hy,rfl⟩ := mem_image.mp vOn
  obtain ⟨⟨j,ja,jOn⟩,⟨k,kb,kOn⟩⟩ := mem_sharedDegreeCopies.mp hx
  obtain ⟨⟨q,qa,qOn⟩,⟨r,rb,rOn⟩⟩ := mem_sharedDegreeCopies.mp hy
  have diff : x ≠ y := fun eq => (lt_irrefl _ (eq ▸ increases))
  rcases listBefore_total (ja ▸ inRow jOn) (qa ▸ inRow qOn) diff with forward | backward
  · exact (degreeFirstPairCell_monotone simple two rows forward (kb ▸ inRow kOn) (rb ▸ inRow rOn)).2
  · exact ((degreeFirstPairCell_monotone simple two rows backward (rb ▸ inRow rOn)
      (kb ▸ inRow kOn)).1.not_gt increases).elim

/-- The number of occupied reverse-ordered piece pairs is at most the
sum of the projection sizes minus one. -/
theorem PiecePairAntitone.card_le_projection_sum {pairs : Finset (ℕ × ℕ)}
    (ordered : PiecePairAntitone pairs) :
    pairs.card ≤ (pairs.image Prod.fst).card + (pairs.image Prod.snd).card - 1 := by
  let A := pairs.image Prod.fst
  let B := pairs.image Prod.snd
  let rankA (x : ℕ) := (A.filter fun a => a < x).card
  let rankB (y : ℕ) := (B.filter fun b => y < b).card
  let rank (c : ℕ × ℕ) := rankA c.1 + rankB c.2
  have decB {x y} (step : y ≤ x) : rankB x ≤ rankB y :=
    card_le_card fun _ on => mem_filter.mpr ⟨(mem_filter.mp on).1,step.trans_lt (mem_filter.mp on).2⟩
  have strictFilter {S : Finset ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
      (implies : ∀ z, P z → Q z) {z : ℕ} (seen : z ∈ S) (absent : ¬ P z) (present : Q z) :
      (S.filter P).card < (S.filter Q).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro w on
      exact mem_filter.mpr ⟨(mem_filter.mp on).1,implies w (mem_filter.mp on).2⟩
    · intro eq
      have right : z ∈ S.filter Q := mem_filter.mpr ⟨seen,present⟩
      have left : z ∈ S.filter P := eq.symm ▸ right
      exact absent (mem_filter.mp left).2
  have strictA {x y} (seen : x ∈ A) (step : x < y) : rankA x < rankA y :=
    strictFilter (fun _ h => h.trans step) seen (lt_irrefl x) step
  have strictB {x y} (seen : x ∈ B) (step : y < x) : rankB x < rankB y :=
    strictFilter (fun _ h => step.trans h) seen (lt_irrefl x) step
  have strictRank {u v} (uOn : u ∈ pairs) (vOn : v ∈ pairs) (ltFirst : u.1 < v.1) : rank u < rank v :=
    Nat.add_lt_add_of_lt_of_le (strictA (mem_image_of_mem _ uOn) ltFirst) (decB (ordered uOn vOn ltFirst))
  have upperA {x} (on : x ∈ A) : rankA x < A.card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro eq
    have inFilter : x ∈ A.filter (fun a => a < x) := eq.symm ▸ on
    exact (lt_irrefl x) (mem_filter.mp inFilter).2
  have upperB {y} (on : y ∈ B) : rankB y < B.card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro eq
    have inFilter : y ∈ B.filter (fun b => y < b) := eq.symm ▸ on
    exact (lt_irrefl y) (mem_filter.mp inFilter).2
  have size :
      pairs.card ≤ (range (A.card+B.card-1)).card := by
    apply card_le_card_of_injOn rank
    · intro c present
      have a := upperA (mem_image_of_mem Prod.fst present)
      have b := upperB (mem_image_of_mem Prod.snd present)
      change rankA c.1 + rankB c.2 ∈ range _
      exact mem_range.mpr (by omega)
    · intro u uOn v vOn equal
      rcases lt_trichotomy u.1 v.1 with less | same | more
      · exact ((strictRank uOn vOn less).ne equal).elim
      · apply Prod.ext same
        by_contra unequal
        have rankEq : rankB u.2 = rankB v.2 := by
          change rankA u.1 + rankB u.2 = rankA v.1 + rankB v.2 at equal
          rw [same] at equal
          omega
        rcases lt_or_gt_of_ne unequal with less | more
        · exact (strictB (mem_image_of_mem Prod.snd vOn) less).ne rankEq.symm
        · exact (strictB (mem_image_of_mem Prod.snd uOn) more).ne rankEq
      · exact ((strictRank vOn uOn more).ne equal.symm).elim
  simpa [A,B] using size

/-- Keeping all copies whose cell is selected has weight equal to the
sum of the selected cell sizes. -/
theorem piecePairWeight_eq_card {V : Type*} (shared : Finset V) (cell : V → ℕ × ℕ)
    (pairs : Finset (ℕ × ℕ)) :
    (∑ e ∈ pairs, (shared.filter fun v => cell v = e).card) =
      (shared.filter fun v => cell v ∈ pairs).card := by
  let kept := shared.filter fun v => cell v ∈ pairs
  calc
    _ = ∑ e ∈ pairs, (kept.filter fun v => cell v = e).card := by
      apply sum_congr rfl
      intro e he
      apply congrArg Finset.card
      ext v
      simp only [kept, mem_filter]
      exact ⟨fun ⟨hv,eq⟩ => ⟨⟨hv,eq ▸ he⟩,eq⟩,fun ⟨⟨hv,_⟩,eq⟩ => ⟨hv,eq⟩⟩
    _ = kept.card := (card_eq_sum_card_fiberwise (f := cell) (s := kept) (t := pairs)
      fun v hv => (mem_filter.mp hv).2).symm

/-- For a single pair, an optimal earlier-row mask keeps every shared
copy in a maximum-weight matching of its occupied piece pairs. -/
theorem exists_optimal_piece_pair_matching {V : Type*} (shared : Finset V) (cell : V → ℕ × ℕ) :
    ∃ matching ⊆ shared.image cell, PiecePairMatching matching ∧
      ∀ surviving ⊆ shared, PiecePairMatching (surviving.image cell) →
        surviving.card ≤ (∑ e ∈ matching, (shared.filter fun v => cell v = e).card) := by
  classical
  let choices := (shared.image cell).powerset.filter PiecePairMatching
  let weight (pairs : Finset (ℕ × ℕ)) := ∑ e ∈ pairs, (shared.filter fun v => cell v = e).card
  have hasEmpty : ∅ ∈ choices := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _),fun _ _ on _ => (notMem_empty _ on).elim⟩
  obtain ⟨matching,qualifies,best⟩ := exists_max_image choices weight ⟨∅,hasEmpty⟩
  refine ⟨matching,mem_powerset.mp (mem_filter.mp qualifies).1,(mem_filter.mp qualifies).2,?_⟩
  intro surviving sub matchSurviving
  have available : surviving.image cell ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (image_subset_image sub),matchSurviving⟩
  refine le_trans ?_ (best _ available)
  dsimp [weight]
  rw [piecePairWeight_eq_card]
  exact card_le_card fun x hx => mem_filter.mpr ⟨sub hx,mem_image_of_mem _ hx⟩


/-- Reject the earlier incidence of every shared copy outside the
selected piece pairs. Incidences rejected by several pairs count once. -/
def piecePairDeletions {paths : Fin p → List (Fin n)} {D L : ℕ}
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))
    (selected : Fin p → Fin p → Finset (ℕ × ℕ)) :
    Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D) :=
  ((univ : Finset (Fin p × Fin p)).filter fun i => i.1 < i.2).biUnion fun i =>
    support.filter fun c => c.1.fst = i.1 ∧ c.2 ∈ sharedDegreeCopies support i.1 i.2 ∧
      degreeFirstPairCell paths D L i.1 i.2 c.2 ∉ selected i.1 i.2

theorem piecePairDeletions_subset {paths : Fin p → List (Fin n)} {D L : ℕ}
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))
    (selected : Fin p → Fin p → Finset (ℕ × ℕ)) :
    piecePairDeletions support selected ⊆ support := by
  intro c deleted
  obtain ⟨i,_,mark⟩ := mem_biUnion.mp deleted
  exact (mem_filter.mp mark).1

/-- The actual deletion union is bounded by the sum of rejected weights.
A given shared copy in a parent row belongs to at most one path piece. -/
theorem piecePairDeletions_card_le {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (selected : Fin p → Fin p → Finset (ℕ × ℕ)) :
    (piecePairDeletions support selected).card ≤
      ∑ i ∈ (univ : Finset (Fin p × Fin p)).filter (fun i => i.1 < i.2),
        ((sharedDegreeCopies support i.1 i.2).filter
          (fun v => degreeFirstPairCell paths D L i.1 i.2 v ∉ selected i.1 i.2)).card := by
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  apply card_le_card_of_injOn Prod.snd
  · intro c on
    exact mem_filter.mpr (mem_filter.mp on).2.2
  · rintro ⟨j,v⟩ on ⟨q,w⟩ other same
    change v = w at same
    subst w
    have parent : j.fst = q.fst := (mem_filter.mp on).2.1.trans (mem_filter.mp other).2.1.symm
    have jOn := (mem_pieceIncidences.mp (valid (mem_filter.mp on).1)).2
    have qOn := (mem_pieceIncidences.mp (valid (mem_filter.mp other).1)).2
    obtain rfl : j = q := by
      by_contra ne
      exact splitListPaths_disjoint ne parent jOn qOn
    rfl

theorem degreeFirstPairCellMatching_after_piecePairDeletions {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (matching : ∀ a b, a < b → PiecePairMatching (selected a b)) :
    DegreeFirstPairCellMatching paths D L (support \ piecePairDeletions support selected) := by
  apply (degreeFirstPairCellMatching_iff_piece_pair_matching (sdiff_subset.trans valid)).mpr
  intro a b rows
  refine (matching a b rows).mono ?_
  intro pair on
  obtain ⟨v,shared,rfl⟩ := mem_image.mp on
  obtain ⟨⟨j,ja,jOn⟩,⟨k,kb,kOn⟩⟩ := mem_sharedDegreeCopies.mp shared
  by_contra absent
  have both : v ∈ sharedDegreeCopies support a b := mem_sharedDegreeCopies.mpr
    ⟨⟨j,ja,(mem_sdiff.mp jOn).1⟩,⟨k,kb,(mem_sdiff.mp kOn).1⟩⟩
  apply (mem_sdiff.mp jOn).2
  exact mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,rows⟩,
    mem_filter.mpr ⟨(mem_sdiff.mp jOn).1,ja,both,absent⟩⟩

/-- After the degree-threshold deletion, choose a maximum-weight
matching separately for each row pair. The resulting support has no
supported conflicts. The loss in the second deletion is bounded by
the sum of the weight deficits of those matchings. -/
theorem exists_degreeFirstPairMatchingRepair {paths : Fin p → List (Fin n)} {D L : ℕ}
    (threshold : Fin p → Fin p → ℕ)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (kept : ∀ {c}, c ∈ support → (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold) :
    ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
      (∀ a b, selected a b ⊆ (sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b)) ∧
      (∀ a b, PiecePairMatching (selected a b)) ∧
      (∀ a b surviving, surviving ⊆ sharedDegreeCopies support a b →
        PiecePairMatching (surviving.image (degreeFirstPairCell paths D L a b)) →
        surviving.card ≤ ∑ e ∈ selected a b, ((sharedDegreeCopies support a b).filter
          (fun v => degreeFirstPairCell paths D L a b v = e)).card) ∧
      (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L
        (support \ piecePairDeletions support selected) a b) ∧
      (piecePairDeletions support selected).card ≤
        ∑ i ∈ (univ : Finset (Fin p × Fin p)).filter (fun i => i.1 < i.2),
          ((sharedDegreeCopies support i.1 i.2).card -
            ∑ e ∈ selected i.1 i.2, ((sharedDegreeCopies support i.1 i.2).filter
              (fun v => degreeFirstPairCell paths D L i.1 i.2 v = e)).card) := by
  choose selected avail matching best using fun a b =>
    exists_optimal_piece_pair_matching (sharedDegreeCopies support a b) (degreeFirstPairCell paths D L a b)
  refine ⟨selected,avail,matching,best,?_,?_⟩
  · exact no_supportedDegreeFirstConflict_of_threshold_of_pair_matching threshold
      (sdiff_subset.trans valid) (fun on => kept (mem_sdiff.mp on).1)
      (degreeFirstPairCellMatching_after_piecePairDeletions valid selected fun a b _ => matching a b)
  · apply (piecePairDeletions_card_le valid selected).trans
    apply sum_le_sum
    intro i _
    rw [piecePairWeight_eq_card]
    have split := card_filter_add_card_filter_not
      (s := sharedDegreeCopies support i.1 i.2)
      (fun v => degreeFirstPairCell paths D L i.1 i.2 v ∈ selected i.1 i.2)
    omega


/-- At the original degree and row widths, a support inside a fitting
rectangle with no supported conflicts and positive rounded margin gives
an indexed half-five cleaner retaining at least one eighth of the mass. -/
theorem regularization_list_frozen_half_five_of_supported_rounded_rectangle
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (rectangle : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
      ∃ kept ⊆ degreeFirstRectangleIncidences paths D L A B,
        (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L kept a b) ∧
        ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*B.card < kept.card) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let raw := listRegularizedPaths paths D L
  let all := pieceIncidences raw univ
  obtain ⟨A,aFits,B,bFits,kept,inside,clear,margin⟩ := rectangle
  have valid : kept ⊆ all := fun _ on => (mem_filter.mp (inside on)).1
  let removed := all \ kept
  let rows := erasePieceIncidences raw removed
  have rowsSimple (i : ListBlockIndex (splitListVertices paths D) L) : (rows i).Nodup :=
    (erasePieceIncidences_sublist raw removed i).nodup (listRegularizedPaths_simple paths simple D L i)
  have safe : HalfBridgeFree (Before rows) 5 := by
    have law := eraseDegreeFirstSupportedConflicts_halfFree paths simple free D L kept ∅
      (fun {_ _} edge => (clear edge).elim)
    simpa only [sdiff_empty] using law
  obtain ⟨mass,width,depth⟩ := regularization_list_mass_caps paths simple D L
    (four_average_width hn dense).1 (four_average_width hp long).1
  have newWidth (i : ListBlockIndex (splitListVertices paths D) L) : (rows i).length ≤ L :=
    (erasePieceIncidences_sublist raw removed i).length_le.trans (width i)
  have newDepth (v : ListVertexBlockIndex paths D) :
      (occurrences (fun i => (rows i).toFinset) v).card ≤ D := by
    refine (card_le_card ?_).trans (depth v)
    intro i on
    have inRows := List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (rows j).toFinset)).mp on)
    exact mem_occurrences.mpr (List.mem_toFinset.mpr (mem_erasePieceIncidences.mp inRows).1)
  have upper : (∑ i, (rows i).length) ≤ M :=
    (sum_le_sum fun i _ => (erasePieceIncidences_sublist raw removed i).length_le).trans_eq mass
  have memRows {i v} : v ∈ rows i ↔ (i,v) ∈ kept := by
    constructor
    · intro on
      obtain ⟨rawOn, notRemoved⟩ := mem_erasePieceIncidences.mp on
      by_contra absent
      exact notRemoved (mem_sdiff.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,rawOn⟩,absent⟩)
    · intro on
      exact mem_erasePieceIncidences.mpr ⟨(mem_pieceIncidences.mp (valid on)).2,fun gone => (mem_sdiff.mp gone).2 on⟩
  have exactSupport : pieceIncidences rows B = kept := by
    ext c
    rcases c with ⟨i,v⟩
    exact ⟨fun on => memRows.mp (mem_pieceIncidences.mp on).2,
      fun on => mem_pieceIncidences.mpr ⟨(mem_filter.mp (inside on)).2.1,memRows.mpr on⟩⟩
  have allInA (i : ListBlockIndex (splitListVertices paths D) L) : (rows i).toFinset ⊆ A :=
    fun v on => (mem_filter.mp (inside (memRows.mp (List.mem_toFinset.mp on)))).2.2
  have exactMass : (∑ i ∈ B, ((rows i).toFinset ∩ A).card) = kept.card := by
    rw [← exactSupport, pieceIncidences_card rowsSimple]
    apply sum_congr rfl
    intro i _
    rw [inter_eq_left.mpr (allInA i),List.toFinset_card_of_nodup (rowsSimple i)]
  exact regularization_list_frozen_of_positive_rounded_capped_rectangle (half := true)
    rows rowsSimple safe hn hp dense long newWidth newDepth upper A B aFits bFits (exactMass ▸ margin)

/-- A rectangle can be cleaned by the degree-threshold mask followed
by a choice of matched piece pairs. Only the incidences left by both
deletions need to pay the rounded peeling charges. -/
theorem regularization_list_frozen_half_five_of_pair_piece_repair
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (threshold : Fin p → Fin p → ℕ) (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (matching : ∀ a b, a < b → PiecePairMatching (selected a b))
    (rectangle : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
      let first := (degreeFirstRectangleIncidences paths D L A B).filter fun c =>
        (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold
      ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*B.card <
        (first \ piecePairDeletions first selected).card) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_supported_rounded_rectangle simple free hn hp dense long
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  obtain ⟨A,aFits,B,bFits,margin⟩ := rectangle
  let first := (degreeFirstRectangleIncidences paths D L A B).filter fun c =>
    (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold
  let kept := first \ piecePairDeletions first selected
  have validFirst : first ⊆ pieceIncidences (listRegularizedPaths paths D L) univ :=
    fun _ on => (mem_filter.mp (mem_filter.mp on).1).1
  refine ⟨A,aFits,B,bFits,kept, sdiff_subset.trans (filter_subset _ _),?_,margin⟩
  exact no_supportedDegreeFirstConflict_of_threshold_of_pair_matching threshold
    (sdiff_subset.trans validFirst) (fun on => (mem_filter.mp (mem_sdiff.mp on).1).2)
    (degreeFirstPairCellMatching_after_piecePairDeletions validFirst selected matching)


/-- The pair-piece rectangle criterion also yields distinct nonempty
paths for the paper's literal path systems. -/
theorem regularization_literal_frozen_half_five_of_pair_piece_repair
    {paths : Fin p → List (Fin n)} (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (threshold : Fin p → Fin p → ℕ) (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (matching : ∀ a b, a < b → PiecePairMatching (selected a b))
    (rectangle : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
      let first := (degreeFirstRectangleIncidences paths D L A B).filter fun c =>
        (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold
      ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*B.card <
        (first \ piecePairDeletions first selected).card) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,safe,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_pair_piece_repair (fun i => (valid i).2)
        free hn hp dense long threshold selected matching rectangle)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,safe,retained,upper,caps⟩

end OnlineReachabilityPreservers
