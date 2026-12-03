import OnlineReachabilityPreservers.HalfFivePairPieceCover

/-!
# Greedy piece-pair selection for half-five cleaning

The first occupied piece pair in order removes its two coordinates
from further matching choices. Each rejected shared copy has an
earlier selected witness in exactly one of its two pieces. The same
earlier-witness condition characterizes the supported path conflicts
on shared copies. These edges and the supported degree conflicts
share one cover.
-/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

variable {n p : ℕ}

/-- Compare earlier piece indices in ascending order, then later
piece indices in descending order. -/
def pieceCellOrder (c : ℕ × ℕ) : Lex (ℕ × ℕᵒᵈ) :=
  toLex (c.1, OrderDual.toDual c.2)

theorem pieceCellOrder_injective : Function.Injective pieceCellOrder := by
  intro a b equal
  apply Prod.ext
  · exact congrArg (fun k : Lex (ℕ × ℕᵒᵈ) => (ofLex k).1) equal
  · exact congrArg (fun k : Lex (ℕ × ℕᵒᵈ) => OrderDual.ofDual (ofLex k).2) equal

private theorem pieceCellOrder_le {u v : ℕ × ℕ}
    (first : u.1 ≤ v.1) (last : v.2 ≤ u.2) : pieceCellOrder u ≤ pieceCellOrder v :=
  Prod.Lex.toLex_le_toLex.mpr ((lt_or_eq_of_le first).imp_right fun eq => ⟨eq,last⟩)

/-- Greedily keep the first available cell, then discard only its
neighbours that use the same coordinate. Each rejected cell has a
strictly earlier selected neighbour. -/
private theorem exists_greedy_piece_pair_matching (board : Finset (ℕ × ℕ)) :
    ∃ selected ⊆ board, PiecePairMatching selected ∧
      ∀ r ∈ board, r ∉ selected →
        ∃ u ∈ selected, pieceCellOrder u < pieceCellOrder r ∧ (u.1 = r.1 ∨ u.2 = r.2) := by
  classical
  induction board using Finset.strongInduction with
  | H board ih =>
    by_cases active : board.Nonempty
    · obtain ⟨root,onRoot,smallest⟩ := exists_min_image board pieceCellOrder active
      let rest := board.filter fun v => root.1 ≠ v.1 ∧ root.2 ≠ v.2
      have restSub : rest ⊆ board := filter_subset _ _
      have rootNot : root ∉ rest := fun on => (mem_filter.mp on).2.1 rfl
      have restSmaller : rest ⊂ board := Finset.ssubset_iff_subset_ne.mpr
        ⟨restSub,fun eq => rootNot (eq.symm ▸ onRoot)⟩
      obtain ⟨picked,sub,matching,blocked⟩ := ih rest restSmaller
      refine ⟨insert root picked,insert_subset onRoot (sub.trans restSub),?_,?_⟩
      · intro u v hu hv
        rcases mem_insert.mp hu with rfl | uPicked <;> rcases mem_insert.mp hv with rfl | vPicked
        · simp
        · have apart := (mem_filter.mp (sub vPicked)).2
          exact ⟨fun eq => (apart.1 eq).elim,fun eq => (apart.2 eq).elim⟩
        · have apart := (mem_filter.mp (sub uPicked)).2
          exact ⟨fun eq => (apart.1 eq.symm).elim,fun eq => (apart.2 eq.symm).elim⟩
        · exact matching uPicked vPicked
      · intro r hr notPicked
        by_cases restOn : r ∈ rest
        · obtain ⟨e,onE,order,shares⟩ := blocked r restOn (fun on => notPicked (mem_insert_of_mem on))
          exact ⟨e,mem_insert_of_mem onE,order,shares⟩
        · have strict := lt_of_le_of_ne (smallest r hr)
            (fun eq => notPicked (mem_insert.mpr (Or.inl (pieceCellOrder_injective eq).symm)))
          have shares : root.1 = r.1 ∨ root.2 = r.2 := by
            by_contra! incompatible
            exact restOn (mem_filter.mpr ⟨hr,incompatible⟩)
          exact ⟨root,mem_insert_self _ _,strict,shares⟩
    · exact ⟨∅,empty_subset _,fun _ _ on _ => (notMem_empty _ on).elim,
        fun r on _ => (active ⟨r,on⟩).elim⟩

private theorem same_piece_iff_block {I V : Type*} [LinearOrder V]
    {rows : I → List V} {L : ℕ} {a b : ListBlockIndex rows L} {u v : V}
    (same : a.fst = b.fst) (hu : u ∈ splitListPaths rows L a) (hv : v ∈ splitListPaths rows L b) :
    a = b ↔ (rows a.fst).idxOf u/L = (rows b.fst).idxOf v/L := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  change a = b at same
  subst b
  have hi : (rows a).idxOf u/L = i.val := (mem_localPathBlock.mp hu).2
  have hj : (rows a).idxOf v/L = j.val := (mem_localPathBlock.mp hv).2
  exact ⟨fun eq => hi.trans ((congrArg (fun p : ListBlockIndex rows L => p.snd.val) eq).trans hj.symm),
    fun eq => congrArg (Sigma.mk a) (Fin.ext (hi.symm.trans (eq.trans hj)))⟩

/-- A shared degree copy has a supported path-cut conflict precisely
when an earlier occupied cell uses one of its two pieces. -/
theorem supportedDegreeFirstConflict_on_shared_copy_iff
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    {a b : ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D}
    (left : a ∈ support) (right : b ∈ support) (rows : a.1.fst < b.1.fst) (same : a.2 = b.2) :
    let cell := degreeFirstPairCell paths D L a.1.fst b.1.fst
    SupportedDegreeFirstConflict paths D L support a b ↔
      ∃ u ∈ (sharedDegreeCopies support a.1.fst b.1.fst).image cell,
        pieceCellOrder u < pieceCellOrder (cell a.2) ∧
        (u.1 = (cell a.2).1 ∨ u.2 = (cell a.2).2) := by
  classical
  rcases a with ⟨a,v⟩
  rcases b with ⟨b,w⟩
  change v = w at same
  subst w
  let copies := splitListVertices paths D
  let raw := listRegularizedPaths paths D L
  let I := ListBlockIndex copies L
  let V := ListVertexBlockIndex paths D
  let cell := degreeFirstPairCell paths D L a.fst b.fst
  have rawOn {j : I} {x : V} (h : (j,x) ∈ support) : x ∈ raw j :=
    (mem_pieceIncidences.mp (valid h)).2
  have parentOn {j : I} {x : V} (h : (j,x) ∈ support) : x ∈ copies j.fst :=
    (mem_localPathBlock.mp (rawOn h)).1
  have firstEqual {q : I} {x : V} (qa : q.fst = a.fst) (qOn : (q,x) ∈ support) :
      q = a ↔ (cell x).1 = (cell v).1 := by
    have labels := same_piece_iff_block (rows := copies) (L := L) qa (rawOn qOn) (rawOn left)
    rw [qa] at labels
    exact labels
  have lastEqual {r : I} {x : V} (rb : r.fst = b.fst) (rOn : (r,x) ∈ support) :
      r = b ↔ (cell x).2 = (cell v).2 := by
    have labels := same_piece_iff_block (rows := copies) (L := L) rb (rawOn rOn) (rawOn right)
    rw [rb] at labels
    exact labels
  have inside {j : I} {x y : V} (step : Before copies j.fst x y)
      (onX : x ∈ raw j) (onY : y ∈ raw j) : Before raw j x y := by
    let parents (i : I) := copies i.fst
    exact (listBefore_sublist_iff (paths := parents) (cut := raw) (i := j)
      (splitListVertices_simple paths D j.fst (simple _)) List.filter_sublist onX onY).mpr step
  constructor
  · intro edge
    obtain ⟨_,_,_,x,q,r,qa,rb,qOn,rOn,forward,_,kind⟩ := edge
    have atX : x ∈ sharedDegreeCopies support a.fst b.fst :=
      mem_sharedDegreeCopies.mpr ⟨⟨q,qa,qOn⟩,⟨r,rb,rOn⟩⟩
    have coordinates := degreeFirstPairCell_monotone (L := L) simple two rows.ne forward
      (rb ▸ parentOn rOn) (parentOn right)
    have earlier : pieceCellOrder (cell x) ≤ pieceCellOrder (cell v) :=
      pieceCellOrder_le coordinates.1 coordinates.2
    have sameOne : ((cell x).1 = (cell v).1 ∨ (cell x).2 = (cell v).2) ∧ cell x ≠ cell v := by
      rcases kind with ⟨_,different⟩ | ⟨_,⟨qDiff,back⟩ | ⟨rDiff,ahead⟩⟩
      · exact (different rfl).elim
      · have rSame : r = b := by
          by_contra ne
          exact splitListPaths_disjoint ne rb (rawOn rOn) back.2.1
        exact ⟨Or.inr ((lastEqual rb rOn).mp rSame),
          fun eq => qDiff ((firstEqual qa qOn).mpr (congrArg Prod.fst eq))⟩
      · have qSame : q = a := by
          by_contra ne
          exact splitListPaths_disjoint ne qa (rawOn qOn) ahead.1
        exact ⟨Or.inl ((firstEqual qa qOn).mp qSame),
          fun eq => rDiff ((lastEqual rb rOn).mpr (congrArg Prod.snd eq))⟩
    exact ⟨cell x,mem_image_of_mem cell atX,lt_of_le_of_ne earlier
      (fun eq => sameOne.2 (pieceCellOrder_injective eq)),sameOne.1⟩
  · rintro ⟨u,onU,earlier,overlap⟩
    obtain ⟨x,atX,rfl⟩ := mem_image.mp onU
    obtain ⟨⟨q,qa,qOn⟩,⟨r,rb,rOn⟩⟩ := mem_sharedDegreeCopies.mp atX
    have distinct : x ≠ v := fun same => earlier.ne (congrArg (pieceCellOrder ∘ cell) same)
    have xA : x ∈ copies a.fst := qa ▸ parentOn qOn
    have xB : x ∈ copies b.fst := rb ▸ parentOn rOn
    have forward : Before copies a.fst x v := by
      rcases listBefore_total xA (parentOn left) distinct with forward | reverse
      · exact forward
      · have monotone := degreeFirstPairCell_monotone (L := L) simple two rows.ne reverse (parentOn right) xB
        exact (earlier.not_ge (pieceCellOrder_le monotone.1 monotone.2)).elim
    have backward : Before copies b.fst v x := by
      rcases listBefore_total (parentOn right) xB distinct.symm with backward | forbidden
      · exact backward
      · exact (no_parallel_list_steps two le_rfl rows.ne (splitListVertices_step (simple _) forward)
          (splitListVertices_step (simple _) forbidden)).elim
    refine ⟨left,right,rows,x,q,r,qa,rb,qOn,rOn,forward,backward,Or.inr ⟨rfl,?_⟩⟩
    rcases overlap with sameFirst | sameLast
    · have qEq := (firstEqual qa qOn).mpr sameFirst
      have rNe : r ≠ b := fun e => earlier.ne (congrArg pieceCellOrder (Prod.ext sameFirst ((lastEqual rb rOn).mp e)))
      exact Or.inr ⟨rNe,inside forward (qEq ▸ rawOn qOn) (rawOn left)⟩
    · have rEq := (lastEqual rb rOn).mpr sameLast
      have qNe : q ≠ a := fun e => earlier.ne (congrArg pieceCellOrder (Prod.ext ((firstEqual qa qOn).mp e) sameLast))
      exact Or.inl ⟨qNe,inside backward (rawOn right) (rEq ▸ rawOn rOn)⟩

/-- There is a choice of occupied piece pairs whose rejected edges are
already supported path conflicts, with an earlier selected witness. -/
theorem exists_greedy_piece_pair_choices_with_supported_edges
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ) :
    ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
      (∀ a b, selected a b ⊆ (sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b)) ∧
      (∀ a b, PiecePairMatching (selected a b)) ∧
      (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy support selected a b → SupportedDegreeFirstConflict paths D L support a b) := by
  classical
  choose selected subset matching blocked using fun a b =>
    exists_greedy_piece_pair_matching ((sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b))
  refine ⟨selected,subset,matching,?_⟩
  intro a b reject
  obtain ⟨left,right,rows,same,excluded⟩ := reject
  let cell := degreeFirstPairCell paths D L a.1.fst b.1.fst
  have shared : a.2 ∈ sharedDegreeCopies support a.1.fst b.1.fst :=
    mem_sharedDegreeCopies.mpr ⟨⟨a.1,rfl,left⟩,⟨b.1,rfl,same.symm ▸ right⟩⟩
  obtain ⟨u,on,earlier,shares⟩ := blocked _ _ (cell a.2) (mem_image_of_mem cell shared) excluded
  exact (supportedDegreeFirstConflict_on_shared_copy_iff simple two valid left right rows same).mpr
    ⟨u,subset _ _ on,earlier,shares⟩

/-- Degree-split endpoint constraints can share a cover with the
rejected path-piece pairs. Both branches are local to the same support. -/
def SelectedDegreeFirstConflict {paths : Fin p → List (Fin n)} {D L : ℕ}
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))
    (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (a b : ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D) : Prop :=
  (SupportedDegreeFirstConflict paths D L support a b ∧ a.2 ≠ b.2) ∨
    OppositeUnmatchedPieceCopy support selected a b

/-- A cover of the two kinds of constraints removes all supported
degree and path conflicts. The same incidence can cover both kinds. -/
theorem no_supportedDegreeFirstConflict_after_selected_piece_cover
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (matching : ∀ a b, a < b → PiecePairMatching (selected a b))
    {cover : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (hits : ∀ ⦃a b⦄, SelectedDegreeFirstConflict support selected a b → a ∈ cover ∨ b ∈ cover) :
    ∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L (support \ cover) a b := by
  have matched : DegreeFirstPairCellMatching paths D L (support \ cover) :=
    degreeFirstPairCellMatching_after_cover_unmatched_piece_copies valid selected matching (fun {_ _} edge => hits (Or.inr edge))
  intro a b edge
  have ambient := edge.mono sdiff_subset
  obtain ⟨aOn,bOn,rows,x,q,r,qParent,rParent,qOn,rOn,_,_,kind⟩ := edge
  have sameCopy : a.2 = b.2 := by
    by_contra different
    exact (hits (Or.inl ⟨ambient,different⟩)).elim (mem_sdiff.mp aOn).2 (mem_sdiff.mp bOn).2
  have rawOn {j v} (on : (j,v) ∈ support \ cover) : v ∈ listRegularizedPaths paths D L j :=
    (mem_pieceIncidences.mp (valid (mem_sdiff.mp on).1)).2
  rcases kind with ⟨_,different⟩ | ⟨_,⟨qDiff,back⟩ | ⟨rDiff,forward⟩⟩
  · exact different (congrArg (fun v => v.snd.val) sameCopy)
  · have rSame : r = b.1 := by
      by_contra ne
      exact splitListPaths_disjoint ne rParent (rawOn rOn) back.2.1
    exact qDiff ((matched rows aOn (sameCopy.symm ▸ bOn) qOn rOn qParent rParent).mpr rSame.symm).symm
  · have qSame : q = a.1 := by
      by_contra ne
      exact splitListPaths_disjoint ne qParent (rawOn qOn) forward.1
    exact rDiff ((matched rows aOn (sameCopy.symm ▸ bOn) qOn rOn qParent rParent).mp qSame.symm).symm

/-- When all rejected piece pairs are already supported comparisons,
a single cover of the degree and path constraints has the size of a
matching in the supported conflicts. -/
theorem exists_selected_degree_first_cover_and_matching
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (fit : ∀ a b, a < b → PiecePairMatching (selected a b))
    (pathStep : ∀ ⦃a b⦄, OppositeUnmatchedPieceCopy support selected a b →
      SupportedDegreeFirstConflict paths D L support a b) :
    ∃ cover ⊆ support, ∃ matching,
      cover.card = matching.card ∧
      (∀ ⦃a b⦄, SelectedDegreeFirstConflict support selected a b → a ∈ cover ∨ b ∈ cover) ∧
      CutMatching (SelectedDegreeFirstConflict support selected) support matching ∧
      CutMatching (SupportedDegreeFirstConflict paths D L support) support matching ∧
      (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L (support \ cover) a b) := by
  let C := ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D
  let edge := SelectedDegreeFirstConflict support selected
  have toSupported {a b : C} (h : edge a b) : SupportedDegreeFirstConflict paths D L support a b :=
    h.elim And.left (fun on => pathStep on)
  have toCut {a b : C} (h : edge a b) := (toSupported h).toCutConflict simple valid
  have rank {a b : C} (h : edge a b) : a.1.fst.val < b.1.fst.val := ((toCut h).partner simple).1
  have target {a b c : C} (ab : edge a b) (ac : edge a c) : b = c :=
    DegreeFirstCutConflict.out_unique simple free (toCut ab) (toCut ac)
  obtain ⟨cover,sub,matching,count,covers,matched⟩ := exists_cut_cover_and_matching edge
    (fun c : C => c.1.fst.val) rank target support
  have hits {a b : C} (h : edge a b) : a ∈ cover ∨ b ∈ cover :=
    covers _ (toSupported h).1 _ (toSupported h).2.1 h
  refine ⟨cover,sub,matching,count,fun {_ _} => hits,matched,?_,?_⟩
  · refine ⟨?_,matched.2⟩
    intro e on
    obtain ⟨a,b,h⟩ := matched.1 e on
    exact ⟨a,b,toSupported h⟩
  · exact no_supportedDegreeFirstConflict_after_selected_piece_cover valid selected fit (fun {_ _} => hits)

/-- The greedy piece selection satisfies the supported-edge criterion,
so a single cover suffices for both kinds of constraints. -/
theorem exists_greedy_piece_pair_cover_and_matching
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ) :
    ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
      (∀ a b, PiecePairMatching (selected a b)) ∧
      ∃ cover ⊆ support, ∃ matching,
        cover.card = matching.card ∧
        (∀ ⦃a b⦄, SelectedDegreeFirstConflict support selected a b → a ∈ cover ∨ b ∈ cover) ∧
        CutMatching (SelectedDegreeFirstConflict support selected) support matching ∧
        CutMatching (SupportedDegreeFirstConflict paths D L support) support matching ∧
        (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L (support \ cover) a b) := by
  have two : HalfBridgeFree (Before paths) 2 := fun {_} h => free (h.trans (by decide))
  obtain ⟨selected,_,fit,pathStep⟩ := exists_greedy_piece_pair_choices_with_supported_edges simple two valid
  exact ⟨selected,fit,exists_selected_degree_first_cover_and_matching simple free valid selected
    (fun a b _ => fit a b) pathStep⟩

/-- The incidences incident to a degree or selected path constraint. -/
noncomputable def selectedDegreeFirstAffected
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))
    (selected : Fin p → Fin p → Finset (ℕ × ℕ)) :
    Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D) := by
  classical
  exact support.filter fun a => ∃ b ∈ support,
    SelectedDegreeFirstConflict support selected a b ∨ SelectedDegreeFirstConflict support selected b a

/-- A matching of the combined constraints uses twice its size in
affected incidences. -/
theorem SelectedDegreeFirstConflict.two_mul_matching_card_le_affected
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    {selected : Fin p → Fin p → Finset (ℕ × ℕ)}
    {matching : Finset ((ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D) ×
      (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))}
    (matched : CutMatching (SelectedDegreeFirstConflict support selected) support matching) :
    2*matching.card ≤ (selectedDegreeFirstAffected support selected).card := by
  classical
  let used := matching.biUnion cutEdgeEndpoints
  have exactCount : used.card = 2*matching.card := by
    unfold used
    rw [card_biUnion (fun _ inM _ inN ne => matched.2 _ inM _ inN ne)]
    have two (e) (on : e ∈ matching) : (cutEdgeEndpoints e).card = 2 := by
      have edge := (matched.1 e on).2.2
      have step : e.1.1.fst < e.2.1.fst := edge.elim (fun on => on.1.2.2.1) (fun on => on.2.2.1)
      have ne : e.1 ≠ e.2 := fun same => step.ne (congrArg (fun c => c.1.fst) same)
      simp [cutEdgeEndpoints,ne]
    rw [sum_congr rfl two]
    simp [Nat.mul_comm]
  have included : used ⊆ selectedDegreeFirstAffected support selected := by
    intro c hc
    obtain ⟨e,on,endpoint⟩ := mem_biUnion.mp hc
    obtain ⟨ha,hb,step⟩ := matched.1 e on
    have same : c = e.1 ∨ c = e.2 := by simpa [cutEdgeEndpoints] using endpoint
    rcases same with rfl | rfl
    · exact mem_filter.mpr ⟨ha,e.2,hb,Or.inl step⟩
    · exact mem_filter.mpr ⟨hb,e.1,ha,Or.inr step⟩
  rw [← exactCount]
  exact card_le_card included

/-- Charge the combined constraints once on the full degree-first
split. It suffices to bound their matching size by 23M/62. -/
theorem regularization_list_frozen_half_five_of_selected_matching_budget
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (certificate : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      let all := pieceIncidences (listRegularizedPaths paths D L) univ
      ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
        (∀ a b, a < b → PiecePairMatching (selected a b)) ∧
        (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy all selected a b →
          SupportedDegreeFirstConflict paths D L all a b) ∧
        (∀ matching, CutMatching (SelectedDegreeFirstConflict all selected) all matching → 62*matching.card ≤ 23*M)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_sparse_supported_deletions simple free hn hp dense long
  obtain ⟨selected,fit,step,limit⟩ := certificate
  obtain ⟨cover,_,matching,count,_,matched,_,clear⟩ :=
    exists_selected_degree_first_cover_and_matching simple free Subset.rfl selected fit step
  exact ⟨cover,count.symm ▸ limit matching matched,clear⟩

/-- An affected-incidence budget is enough when each matching edge
uses two distinct affected incidences. -/
theorem regularization_list_frozen_half_five_of_selected_affected_budget
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (certificate : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      let all := pieceIncidences (listRegularizedPaths paths D L) univ
      ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
        (∀ a b, a < b → PiecePairMatching (selected a b)) ∧
        (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy all selected a b →
          SupportedDegreeFirstConflict paths D L all a b) ∧
        31*(selectedDegreeFirstAffected all selected).card ≤ 23*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_selected_matching_budget simple free hn hp dense long
  obtain ⟨selected,fit,step,budget⟩ := certificate
  refine ⟨selected,fit,step,?_⟩
  intro matching matched
  have limit := SelectedDegreeFirstConflict.two_mul_matching_card_le_affected matched
  omega

end OnlineReachabilityPreservers
