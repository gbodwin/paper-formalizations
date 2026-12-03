import OnlineReachabilityPreservers.HalfFiveGreedyPieceChoices

/-!
# Forced piece pairs and optimized half-five repairs

A piece pair is forced if no earlier occupied pair uses either
piece. Keeping all forced pairs lets us choose a more valuable
matching while ensuring every rejected copy already gives a
supported path conflict. The joint cover can be minimized over
this class of selections.
-/

namespace OnlineReachabilityPreservers

open Finset

/-- A cell needs to be kept if there is no earlier cell using
either of its two pieces to witness a rejected-copy conflict. -/
noncomputable def forcedPieceCells (board : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := by
  classical
  exact board.filter fun v => ¬ ∃ u ∈ board,
    pieceCellOrder u < pieceCellOrder v ∧ (u.1 = v.1 ∨ u.2 = v.2)

theorem forcedPieceCells_matching (board : Finset (ℕ × ℕ)) : PiecePairMatching (forcedPieceCells board) := by
  intro a b aOn bOn
  rcases mem_filter.mp aOn with ⟨ha,first⟩
  rcases mem_filter.mp bOn with ⟨hb,second⟩
  rcases lt_trichotomy (pieceCellOrder a) (pieceCellOrder b) with earlier | equal | later
  · exact ⟨fun h => (second ⟨a,ha,earlier,Or.inl h⟩).elim,
      fun h => (second ⟨a,ha,earlier,Or.inr h⟩).elim⟩
  · obtain rfl := pieceCellOrder_injective equal
    simp
  · exact ⟨fun h => (first ⟨b,hb,later,Or.inl h.symm⟩).elim,
      fun h => (first ⟨b,hb,later,Or.inr h.symm⟩).elim⟩

/-- Guaranteeing an earlier incompatibility witness for all rejected
cells is exactly the requirement to include every forced cell. -/
theorem forcedPieceCells_subset_iff (board chosen : Finset (ℕ × ℕ)) :
    forcedPieceCells board ⊆ chosen ↔
      ∀ v ∈ board, v ∉ chosen →
        ∃ u ∈ board, pieceCellOrder u < pieceCellOrder v ∧ (u.1 = v.1 ∨ u.2 = v.2) := by
  classical
  constructor
  · intro contains v hv outside
    by_contra none
    exact outside (contains (mem_filter.mpr ⟨hv,none⟩))
  · intro blocked v on
    obtain ⟨hv,noEarlier⟩ := mem_filter.mp on
    by_contra missing
    exact noEarlier (blocked v hv missing)

/-- Among matchings that keep the forced cells, one attains the
largest total weight. The greedy selection is a feasible comparison. -/
theorem exists_maximum_weight_matching_with_forced_cells (board : Finset (ℕ × ℕ))
    (weight : (ℕ × ℕ) → ℕ) :
    ∃ chosen ⊆ board, forcedPieceCells board ⊆ chosen ∧ PiecePairMatching chosen ∧
      ∀ other ⊆ board, forcedPieceCells board ⊆ other → PiecePairMatching other →
        (∑ c ∈ other, weight c) ≤ ∑ c ∈ chosen, weight c := by
  classical
  let choices := board.powerset.filter fun c => forcedPieceCells board ⊆ c ∧ PiecePairMatching c
  have feasible : forcedPieceCells board ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),Subset.rfl,forcedPieceCells_matching board⟩
  obtain ⟨chosen,on,best⟩ := exists_max_image choices (fun s => ∑ c ∈ s, weight c) ⟨_,feasible⟩
  have admitted := mem_filter.mp on
  refine ⟨chosen,mem_powerset.mp admitted.1,admitted.2.1,admitted.2.2,?_⟩
  intro other sub contains matching
  exact best other (mem_filter.mpr ⟨mem_powerset.mpr sub,contains,matching⟩)

open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

variable {n p : ℕ}

/-- Occupied piece pairs without an earlier witness in either piece. -/
noncomputable def forcedDegreeFirstPieceCells
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))
    (a b : Fin p) : Finset (ℕ × ℕ) :=
  forcedPieceCells ((sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b))

/-- Rejecting a shared copy creates an edge already among the supported
path conflicts exactly when the selected pairs include every forced cell. -/
theorem rejected_piece_edges_supported_iff_forced_cells
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (selected : Fin p → Fin p → Finset (ℕ × ℕ)) :
    (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy support selected a b →
      SupportedDegreeFirstConflict paths D L support a b) ↔
    (∀ a b, a < b → forcedDegreeFirstPieceCells support a b ⊆ selected a b) := by
  classical
  constructor
  · intro supported a b rows
    apply (forcedPieceCells_subset_iff _ _).mpr
    intro cell on excluded
    obtain ⟨v,shared,rfl⟩ := mem_image.mp on
    obtain ⟨⟨j,ja,left⟩,⟨k,kb,right⟩⟩ := mem_sharedDegreeCopies.mp shared
    subst a
    subst b
    have edge := supported ⟨left,right,rows,rfl,excluded⟩
    exact (supportedDegreeFirstConflict_on_shared_copy_iff simple two valid left right rows rfl).mp edge
  · intro keeps a b rejected
    obtain ⟨left,right,rows,same,excluded⟩ := rejected
    let cell := degreeFirstPairCell paths D L a.1.fst b.1.fst
    have shared : a.2 ∈ sharedDegreeCopies support a.1.fst b.1.fst :=
      mem_sharedDegreeCopies.mpr ⟨⟨a.1,rfl,left⟩,⟨b.1,rfl,same.symm ▸ right⟩⟩
    exact (supportedDegreeFirstConflict_on_shared_copy_iff simple two valid left right rows same).mpr
      ((forcedPieceCells_subset_iff _ _).mp (keeps _ _ rows) (cell a.2) (mem_image_of_mem cell shared) excluded)

/-- Choose maximum-weight piece matchings subject to keeping the
forced cells. Every rejected edge is still a supported path conflict. -/
theorem exists_maximum_weight_piece_pair_choices_with_supported_edges
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (two : HalfBridgeFree (Before paths) 2)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ) :
    ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
      (∀ a b, selected a b ⊆ (sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b)) ∧
      (∀ a b, PiecePairMatching (selected a b)) ∧
      (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy support selected a b →
        SupportedDegreeFirstConflict paths D L support a b) ∧
      ∀ a b (other : Finset (ℕ × ℕ)),
        other ⊆ (sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b) →
        forcedDegreeFirstPieceCells support a b ⊆ other → PiecePairMatching other →
        ((sharedDegreeCopies support a b).filter (fun v => degreeFirstPairCell paths D L a b v ∈ other)).card ≤
        ((sharedDegreeCopies support a b).filter (fun v => degreeFirstPairCell paths D L a b v ∈ selected a b)).card := by
  classical
  choose selected subset keeps matching best using fun a b =>
    exists_maximum_weight_matching_with_forced_cells
      ((sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b))
      (fun e => ((sharedDegreeCopies support a b).filter (fun v => degreeFirstPairCell paths D L a b v = e)).card)
  refine ⟨selected,subset,matching,(rejected_piece_edges_supported_iff_forced_cells simple two valid selected).mpr
    (fun a b _ => keeps a b),?_⟩
  intro a b other sub required legal
  have optimum := best a b other sub required legal
  rwa [piecePairWeight_eq_card,piecePairWeight_eq_card] at optimum

/-- Jointly choosing supported piece matchings and a cover attains
the smallest cover size in this class. For its chosen piece pairs
the optimum also has a matching of exactly that size. -/
theorem exists_minimum_supported_piece_pair_cover
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (simple : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ) :
    let I := ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D
    ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
      (∀ a b, a < b → forcedDegreeFirstPieceCells support a b ⊆ selected a b ∧ PiecePairMatching (selected a b)) ∧
      ∃ cover ⊆ support, ∃ matching,
        cover.card = matching.card ∧
        (∀ ⦃a b⦄, SelectedDegreeFirstConflict support selected a b → a ∈ cover ∨ b ∈ cover) ∧
        CutMatching (SelectedDegreeFirstConflict support selected) support matching ∧
        (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L (support \ cover) a b) ∧
        ∀ (other : Fin p → Fin p → Finset (ℕ × ℕ)) (mask : Finset I),
          (∀ a b, a < b → forcedDegreeFirstPieceCells support a b ⊆ other a b ∧ PiecePairMatching (other a b)) →
          (∀ ⦃a b⦄, SelectedDegreeFirstConflict support other a b → a ∈ mask ∨ b ∈ mask) →
          cover.card ≤ mask.card := by
  classical
  let I := ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D
  let admissible (selected : Fin p → Fin p → Finset (ℕ × ℕ)) : Prop :=
    ∀ a b, a < b → forcedDegreeFirstPieceCells support a b ⊆ selected a b ∧ PiecePairMatching (selected a b)
  let hits (selected : Fin p → Fin p → Finset (ℕ × ℕ)) (cover : Finset I) : Prop :=
    ∀ ⦃a b⦄, SelectedDegreeFirstConflict support selected a b → a ∈ cover ∨ b ∈ cover
  let available (size : ℕ) : Prop :=
    ∃ selected, admissible selected ∧ ∃ cover, cover.card = size ∧ hits selected cover
  have first : ∃ size, available size := by
    refine ⟨support.card,forcedDegreeFirstPieceCells support,
      fun a b _ => ⟨Subset.rfl,forcedPieceCells_matching _⟩,support,rfl,?_⟩
    intro a b edge
    exact Or.inl (edge.elim (fun h => h.1.1) (fun h => h.1))
  obtain ⟨selected,fit,initial,size,initialHits⟩ := Nat.find_spec first
  have two : HalfBridgeFree (Before paths) 2 := fun {_} h => free (h.trans (by decide))
  have step := (rejected_piece_edges_supported_iff_forced_cells simple two valid selected).mpr
    (fun a b earlier => (fit a b earlier).1)
  obtain ⟨cover,sub,matching,count,coverHits,matched,_,clear⟩ :=
    exists_selected_degree_first_cover_and_matching simple free valid selected
      (fun a b earlier => (fit a b earlier).2) step
  have optimal : cover.card ≤ Nat.find first := by
    rw [count,← size]
    exact matched.card_le_cover initial (fun _ _ _ _ edge => initialHits edge)
  refine ⟨selected,fit,cover,sub,matching,count,coverHits,matched,clear,?_⟩
  intro other mask legal maskHits
  exact optimal.trans (Nat.find_min' first ⟨other,legal,mask,rfl,maskHits⟩)

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

private def witnessBoard : Finset (ℕ × ℕ) := {(0,2),(1,2),(1,1),(2,1)}
private def greedyWitnessCells : Finset (ℕ × ℕ) := {(0,2),(1,1)}
private def improvedWitnessCells : Finset (ℕ × ℕ) := {(0,2),(2,1)}
private def witnessWeight (c : ℕ × ℕ) : ℕ := if c = (2,1) then 2 else 1

/-- On this four-cell board the first two coordinate choices made
by the greedy rule keep weight two. Keeping the first forced cell
and the heavier final cell instead keeps weight three. -/
theorem supported_weighted_piece_pair_choice_improves_greedy :
    greedyWitnessCells ⊆ witnessBoard ∧
    PiecePairMatching greedyWitnessCells ∧
    (∀ v ∈ witnessBoard, v ∉ greedyWitnessCells →
      ∃ u ∈ greedyWitnessCells, pieceCellOrder u < pieceCellOrder v ∧ (u.1 = v.1 ∨ u.2 = v.2)) ∧
    (∑ v ∈ greedyWitnessCells, witnessWeight v) = 2 ∧
    improvedWitnessCells ⊆ witnessBoard ∧
    PiecePairMatching improvedWitnessCells ∧
    forcedPieceCells witnessBoard ⊆ improvedWitnessCells ∧
    (∑ v ∈ improvedWitnessCells, witnessWeight v) = 3 := by
  classical
  have pairMatching {a b : ℕ × ℕ} (first : a.1 ≠ b.1) (second : a.2 ≠ b.2) :
      PiecePairMatching {a,b} := by
    intro x y hx hy
    rcases mem_insert.mp hx with rfl | xOn <;> rcases mem_insert.mp hy with rfl | yOn
    · simp
    · obtain rfl := mem_singleton.mp yOn
      exact ⟨fun eq => (first eq).elim,fun eq => (second eq).elim⟩
    · obtain rfl := mem_singleton.mp xOn
      exact ⟨fun eq => (first eq.symm).elim,fun eq => (second eq.symm).elim⟩
    · obtain rfl := mem_singleton.mp xOn
      obtain rfl := mem_singleton.mp yOn
      simp
  have inBoard {v} (on : v ∈ witnessBoard) :
      v = (0,2) ∨ v = (1,2) ∨ v = (1,1) ∨ v = (2,1) := by
    simpa only [witnessBoard,mem_insert,mem_singleton] using on
  refine ⟨by decide,pairMatching (by decide) (by decide),?_,by decide,
    by decide,pairMatching (by decide) (by decide),?_,by decide⟩
  · intro v on outside
    rcases inBoard on with rfl | rfl | rfl | rfl
    · exact (outside (by decide)).elim
    · exact ⟨(0,2),by decide,by decide,Or.inr rfl⟩
    · exact (outside (by decide)).elim
    · exact ⟨(1,1),by decide,by decide,Or.inr rfl⟩
  · apply (forcedPieceCells_subset_iff _ _).mpr
    intro v on outside
    rcases inBoard on with rfl | rfl | rfl | rfl
    · exact (outside (by decide)).elim
    · exact ⟨(0,2),by decide,by decide,Or.inr rfl⟩
    · exact ⟨(1,2),by decide,by decide,Or.inl rfl⟩
    · exact (outside (by decide)).elim

end OnlineReachabilityPreservers.SourceAudit
