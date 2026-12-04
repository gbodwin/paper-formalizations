import OnlineReachabilityPreservers.FullSevenLongSupportBudget

/-! Pay for the closing contact cover by matching the supporting roles
that can participate at each phase. -/

namespace OnlineReachabilityPreservers

open Finset

variable {A : Type*} [DecidableEq A]

/-- An edge matching and a cover by vertices agree in size whenever
every nonempty edge subset has a leaf edge. -/
theorem exists_equal_cover_and_matching_of_hereditary_leaf
    (edges : Finset (Finset A))
    (leaf : ∀ kept ⊆ edges, kept.Nonempty →
      ∃ x y, x ≠ y ∧ ({x, y} : Finset A) ∈ kept ∧
        ∀ edge ∈ kept, x ∈ edge → edge = {x, y}) :
    ∃ cover ⊆ edges.biUnion id, ∃ matching ⊆ edges,
      (∀ edge ∈ edges, (edge ∩ cover).Nonempty) ∧
      (∀ edge ∈ matching, ∀ next ∈ matching, edge ≠ next → Disjoint edge next) ∧
      cover.card = matching.card := by
  classical
  induction edges using Finset.strongInduction with
  | H edges ih =>
    by_cases active : edges.Nonempty
    · obtain ⟨x, y, distinct, on, single⟩ := leaf edges (subset_refl _) active
      let edge : Finset A := {x, y}
      let rest := edges.filter (fun e => y ∉ e)
      have restSubset : rest ⊆ edges := filter_subset _ _
      have newOff : edge ∉ rest := fun yes => (mem_filter.mp yes).2 (by simp [edge])
      have smaller : rest ⊂ edges := lt_of_le_of_ne restSubset (fun same => newOff (same ▸ on))
      obtain ⟨cover, coverSub, matching, matchSub, covers, disjoint, size⟩ :=
        ih rest smaller (fun kept sub h => leaf kept (sub.trans restSubset) h)
      have freshCover : y ∉ cover := by
        intro inside
        obtain ⟨old, remain, yes⟩ := mem_biUnion.mp (coverSub inside)
        exact (mem_filter.mp remain).2 yes
      have freshMatching : edge ∉ matching := fun inside => newOff (matchSub inside)
      have sep {old : Finset A} (remain : old ∈ rest) : Disjoint edge old := by
        obtain ⟨oldOn, noY⟩ := mem_filter.mp remain
        have noX : x ∉ old := by
          intro yes
          have equal : old = edge := single old oldOn yes
          exact newOff (equal ▸ remain)
        exact disjoint_left.mpr (by
          intro a both shared
          rcases (show a = x ∨ a = y by simpa [edge] using both) with rfl | rfl
          · exact noX shared
          · exact noY shared)
      refine ⟨insert y cover, ?_, insert edge matching, ?_, ?_, ?_, ?_⟩
      · intro a inside
        rcases mem_insert.mp inside with rfl | old
        · exact mem_biUnion.mpr ⟨edge, on, by simp [edge]⟩
        · obtain ⟨e, remains, found⟩ := mem_biUnion.mp (coverSub old)
          exact mem_biUnion.mpr ⟨e, restSubset remains, found⟩
      · intro e inside
        rcases mem_insert.mp inside with rfl | old
        · exact on
        · exact restSubset (matchSub old)
      · intro e eOn
        by_cases yes : y ∈ e
        · exact ⟨y, mem_inter.mpr ⟨yes, mem_insert_self _ _⟩⟩
        · obtain ⟨a,found⟩ := covers e (mem_filter.mpr ⟨eOn, yes⟩)
          obtain ⟨one, two⟩ := mem_inter.mp found
          exact ⟨a, mem_inter.mpr ⟨one, mem_insert_of_mem two⟩⟩
      · intro e one f two different
        rcases mem_insert.mp one with rfl | previous
        · rcases mem_insert.mp two with rfl | previous'
          · exact (different rfl).elim
          · exact sep (matchSub previous')
        · rcases mem_insert.mp two with rfl | previous'
          · exact (sep (matchSub previous)).symm
          · exact disjoint e previous f previous' different
      · rw [card_insert_of_notMem freshCover, card_insert_of_notMem freshMatching, size]
    · rw [not_nonempty_iff_eq_empty.mp active]
      exact ⟨∅, by simp, ∅, by simp, by simp, by simp, rfl⟩

/-- Disjoint matched edges require distinct members of every
cover by vertices. -/
theorem card_matching_le_of_edge_cover {edges matching : Finset (Finset A)} {cover : Finset A}
    (inside : matching ⊆ edges)
    (covers : ∀ edge ∈ edges, ∃ point ∈ edge, point ∈ cover)
    (disjoint : ∀ e ∈ matching, ∀ f ∈ matching, e ≠ f → Disjoint e f) :
    matching.card ≤ cover.card := by
  classical
  have pointOn (e : matching) : ∃ point ∈ e.val, point ∈ cover :=
    covers e.val (inside e.2)
  let assign (e : matching) : cover :=
    ⟨Classical.choose (pointOn e), (Classical.choose_spec (pointOn e)).2⟩
  have injective : Function.Injective assign := by
    intro e f same
    apply Subtype.ext
    by_contra different
    have coincide : Classical.choose (pointOn e) = Classical.choose (pointOn f) := by
      exact congrArg Subtype.val same
    exact (disjoint_left.mp (disjoint e.val e.2 f.val f.2 different))
      (Classical.choose_spec (pointOn e)).1 (coincide.symm ▸ (Classical.choose_spec (pointOn f)).1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective assign injective

section Roles

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq I] [DecidableEq V] {paths : I → List V}

/-- Represent the two ordered supporting roles as distinct vertices. -/
def taggedTriangleSupportEdge (e : I × I) : Finset (I ⊕ I) :=
  {Sum.inl e.1, Sum.inr e.2}

private theorem taggedTriangleSupportEdge_left {a : I} {e : I × I} :
    Sum.inl a ∈ taggedTriangleSupportEdge e ↔ a = e.1 := by
  simp [taggedTriangleSupportEdge]

private theorem taggedTriangleSupportEdge_right {b : I} {e : I × I} :
    Sum.inr b ∈ taggedTriangleSupportEdge e ↔ b = e.2 := by
  simp [taggedTriangleSupportEdge]

theorem TriangleSupport.exists_tagged_vertex_cover_and_matching
    {h : I} {earlier later : I → V} {corner : I → I → V} {edges : Finset (I × I)}
    (s : TriangleSupport paths h earlier later corner edges)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5) :
    let tagged := edges.image taggedTriangleSupportEdge
    ∃ cover ⊆ tagged.biUnion id, ∃ matching ⊆ tagged,
      (∀ e ∈ tagged, (e ∩ cover).Nonempty) ∧
      (∀ e ∈ matching, ∀ f ∈ matching, e ≠ f → Disjoint e f) ∧ cover.card = matching.card := by
  classical
  apply exists_equal_cover_and_matching_of_hereditary_leaf
  intro kept subset active
  let selected := edges.filter (fun e => taggedTriangleSupportEdge e ∈ kept)
  have onSubset : selected ⊆ edges := filter_subset _ _
  have existsSelected : selected.Nonempty := by
    obtain ⟨e, on⟩ := active
    obtain ⟨pair, present, rfl⟩ := mem_image.mp (subset on)
    exact ⟨pair, mem_filter.mpr ⟨present, on⟩⟩
  obtain ⟨a, b, on, leaf⟩ := (s.mono onSubset).exists_leaf (@unique) free existsSelected
  have edgeOn : taggedTriangleSupportEdge (a, b) ∈ kept := (mem_filter.mp on).2
  rcases leaf with first | last
  · refine ⟨Sum.inl a, Sum.inr b, by simp, edgeOn, ?_⟩
    intro e belongs onA
    obtain ⟨⟨u, v⟩, old, rfl⟩ := mem_image.mp (subset belongs)
    have equal := taggedTriangleSupportEdge_left.mp onA
    dsimp only at equal
    subst u
    have ve := first v (mem_filter.mpr ⟨old, belongs⟩)
    subst v
    rfl
  · refine ⟨Sum.inr b, Sum.inl a, by simp, by simpa only [taggedTriangleSupportEdge, pair_comm] using edgeOn, ?_⟩
    intro e belongs onB
    obtain ⟨⟨u, v⟩, old, rfl⟩ := mem_image.mp (subset belongs)
    have equal := taggedTriangleSupportEdge_right.mp onB
    dsimp only at equal
    subst v
    have ue := last u (mem_filter.mpr ⟨old, belongs⟩)
    subst u
    exact pair_comm _ _

end Roles

section PatternCovers

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [DecidableEq V]

/-- Map a tagged role cover back to closing-row labels. The label
cover costs at most the matching size, since several roles may map
to the same label. -/
theorem exists_closing_label_cover_of_role_matching [LinearOrder I] [Fintype I] [Fintype V]
    (paths : I → List V) (h : I) (initial : Finset (I × V))
    (patterns : Finset (TriangleShiftPattern I V)) (nonempty : patterns.Nonempty)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5)
    (kept : patterns ⊆ survivingTriangleShiftPatterns paths initial)
    (closes : ∀ t ∈ patterns, t.closing = h) :
    let tagged := patterns.image (fun t => taggedTriangleSupportEdge (t.first, t.second))
    ∃ cover : Finset V, ∃ matching ⊆ tagged,
      (∀ t ∈ patterns, t.x ∈ cover ∨ t.y ∈ cover) ∧
      (∀ e ∈ matching, ∀ f ∈ matching, e ≠ f → Disjoint e f) ∧ cover.card ≤ matching.card := by
  classical
  obtain ⟨earlier, later, corner, support, labels⟩ :=
    exists_triangleSupport_of_patterns paths h initial patterns nonempty simple (@unique) kept closes
  obtain ⟨cover, _, matching, inside, covering, apart, size⟩ :=
    support.exists_tagged_vertex_cover_and_matching (@unique) free
  let contact : I ⊕ I → V := Sum.elim later earlier
  refine ⟨cover.image contact, matching, ?_, ?_, apart, card_image_le.trans size.le⟩
  · simpa only [image_image, Function.comp_def] using inside
  · intro t on
    have edgeOn : taggedTriangleSupportEdge (t.first, t.second) ∈
        (patterns.image (fun p => (p.first, p.second))).image taggedTriangleSupportEdge :=
      mem_image_of_mem _ (mem_image_of_mem _ on)
    obtain ⟨a, edgeAndCover⟩ := covering _ edgeOn
    obtain ⟨edge, selected⟩ := mem_inter.mp edgeAndCover
    obtain ⟨earlierEq, laterEq, _⟩ := labels t on
    cases a with
    | inl i =>
        have same : i = t.first := taggedTriangleSupportEdge_left.mp edge
        exact Or.inr (mem_image.mpr ⟨Sum.inl i, selected, by rw [same]; exact laterEq⟩)
    | inr i =>
        have same : i = t.second := taggedTriangleSupportEdge_right.mp edge
        exact Or.inl (mem_image.mpr ⟨Sum.inr i, selected, by rw [same]; exact earlierEq⟩)

end PatternCovers

section Budgets

local notation "Before" => SourceAudit.BeforeIn

variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V] [Fintype V]

/-- The matching number of the role-tagged support graph. -/
noncomputable def triangleRoleMatchingNumber (patterns : Finset (TriangleShiftPattern I V)) : ℕ := by
  classical
  let tagged := patterns.image (fun t => taggedTriangleSupportEdge (t.first, t.second))
  exact tagged.powerset.sup (fun matching =>
    if ∀ e ∈ matching, ∀ f ∈ matching, e ≠ f → Disjoint e f then matching.card else 0)

omit [DecidableEq V] [Fintype V] in
theorem card_role_matching_le_number (patterns : Finset (TriangleShiftPattern I V))
    {matching : Finset (Finset (I ⊕ I))}
    (inside : matching ⊆ patterns.image (fun t => taggedTriangleSupportEdge (t.first, t.second)))
    (disjoint : ∀ e ∈ matching, ∀ f ∈ matching, e ≠ f → Disjoint e f) :
    matching.card ≤ triangleRoleMatchingNumber patterns := by
  classical
  unfold triangleRoleMatchingNumber
  have cap := Finset.le_sup
    (f := fun matching : Finset (Finset (I ⊕ I)) =>
      if ∀ e ∈ matching, ∀ f ∈ matching, e ≠ f → Disjoint e f then matching.card else 0)
    (mem_powerset.mpr inside)
  simpa only [ite_eq_left disjoint] using cap

/-- Only patterns whose closing extensions survive at this phase,
with both supporting comparisons capable of fitting, contribute. -/
noncomputable def eligibleRoleTrianglePatterns (paths : I → List V) {L : ℕ}
    (initial : Finset (I × V)) (i : I) (phase : Fin L) : Finset (TriangleShiftPattern I V) := by
  classical
  exact (survivingTriangleShiftPatterns paths initial).filter (fun t =>
    t.closing = i ∧ phase ∈ t.maskedExtendedClosingPhases paths initial L ∧
    (t.firstPhases paths L).Nonempty ∧ (t.secondPhases paths L).Nonempty)

omit [DecidableEq V] [Fintype V] in
/-- A support matching can use no more edges than there are patterns. -/
theorem triangleRoleMatchingNumber_le_pattern_card
    (patterns : Finset (TriangleShiftPattern I V)) :
    triangleRoleMatchingNumber patterns ≤ patterns.card := by
  classical
  unfold triangleRoleMatchingNumber
  apply Finset.sup_le
  intro matching on
  split_ifs
  · exact (card_le_card (mem_powerset.mp on)).trans card_image_le
  · exact Nat.zero_le _

/-- Counting only phase-eligible patterns and taking a matching never
costs more than the original phase-independent role count. -/
theorem eligibleRoleMatchingNumber_le_longRoleCharge
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5) {L : ℕ} (initial : Finset (I × V))
    (i : I) (phase : Fin L) :
    triangleRoleMatchingNumber (eligibleRoleTrianglePatterns paths initial i phase) ≤
      longRowTriangleSupportRoleCharge paths initial L i := by
  classical
  let all := (survivingTriangleShiftPatterns paths initial).filter (fun t => t.closing = i)
  let eligible := eligibleRoleTrianglePatterns paths initial i phase
  refine (triangleRoleMatchingNumber_le_pattern_card eligible).trans ?_
  by_cases active : eligible.Nonempty
  · have contained : eligible ⊆ all := by
      intro t on
      obtain ⟨surviving, row, _, _, _⟩ := mem_filter.mp on
      exact mem_filter.mpr ⟨surviving, row⟩
    obtain ⟨t, on⟩ := active
    obtain ⟨_, row, extended, _, _⟩ := mem_filter.mp on
    have basic : phase ∈ t.closingPhases paths L := by
      have middle : phase ∈ t.extendedClosingPhases paths L := (mem_filter.mp extended).1
      exact (mem_filter.mp middle).1
    have long : L < (paths i).length := by
      unfold TriangleShiftPattern.closingPhases shiftedCrossingPhases at basic
      split_ifs at basic with fits
      · simpa only [row] using fits
      · cases notMem_empty phase basic
    have count := card_triangle_patterns_lt_occupied_support_roles paths i initial all
      ⟨t, contained on⟩ simple (@unique) free (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    unfold longRowTriangleSupportRoleCharge
    rw [ite_eq_left long]
    change eligible.card ≤ (all.image TriangleShiftPattern.first).card + (all.image TriangleShiftPattern.second).card - 1
    have size := card_le_card contained
    omega
  · rw [not_nonempty_iff_eq_empty.mp active, card_empty]
    exact Nat.zero_le _

/-- A matching count at each closing phase bounds the cost of the
required contact cover. -/
theorem exists_masked_phase_cover_of_role_matchings (paths : I → List V)
    (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j u v⦄, i ≠ j → u ∈ paths i → u ∈ paths j →
      v ∈ paths i → v ∈ paths j → u = v)
    (free : BridgeFree (Before paths) 5) {L : ℕ} (initial : Finset (I × V)) :
    ∃ cover : I → Fin L → Finset V, CoversMaskedExtendedClosingPhases paths initial cover ∧
      ∀ i phase, (cover i phase).card ≤ triangleRoleMatchingNumber (eligibleRoleTrianglePatterns paths initial i phase) := by
  classical
  have chooseCover (i : I) (phase : Fin L) :
      ∃ cover : Finset V,
        (∀ t ∈ eligibleRoleTrianglePatterns paths initial i phase, t.x ∈ cover ∨ t.y ∈ cover) ∧
        cover.card ≤ triangleRoleMatchingNumber (eligibleRoleTrianglePatterns paths initial i phase) := by
    let patterns := eligibleRoleTrianglePatterns paths initial i phase
    by_cases active : patterns.Nonempty
    · obtain ⟨cover, matching, inside, hits, disjoint, cost⟩ :=
        exists_closing_label_cover_of_role_matching paths i initial patterns active simple (@unique) free
          (filter_subset _ _) (fun _ on => (mem_filter.mp on).2.1)
      exact ⟨cover, hits, cost.trans (card_role_matching_le_number patterns inside disjoint)⟩
    · exact ⟨∅, (fun t on => (active ⟨t, on⟩).elim), Nat.zero_le _⟩
  choose cover hits weight using chooseCover
  refine ⟨cover, ?_, weight⟩
  intro t on phase closes first second
  exact hits t.closing phase t (mem_filter.mpr ⟨on, rfl, closes, first, second⟩)

/-- At the original width, the sum of phase-specific role matching
numbers is sufficient for frozen cutoff-seven regularization. -/
theorem regularization_list_frozen_full_seven_of_phase_role_matching_budget
    {n p : ℕ} (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M →
        3*(L*initial.card + ∑ i, ∑ phase : Fin L,
          triangleRoleMatchingNumber (eligibleRoleTrianglePatterns paths initial i phase)) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨cover, hits, cap⟩ := exists_masked_phase_cover_of_role_matchings paths simple (@unique)
    (fun _ k => free (by omega)) (L := 4*(∑ i, (paths i).length)/p) initial
  refine regularization_list_frozen_full_seven_of_masked_extended_phase_covers
    paths simple (@unique) free hn hp dense long initial cover hits ?_
  dsimp only
  intro heavy
  apply le_trans _ (budget heavy)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  exact sum_le_sum (fun i _ => sum_le_sum (fun phase _ => cap i phase))

/-- The same budget handles distinct, nonempty literal path families. -/
theorem regularization_literal_frozen_full_seven_of_phase_role_matching_budget
    {n p : ℕ} (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (budget : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M →
        3*(L*initial.card + ∑ i, ∑ phase : Fin L,
          triangleRoleMatchingNumber (eligibleRoleTrianglePatterns paths initial i phase)) ≤ L*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
    regularization_list_frozen_full_seven_of_phase_role_matching_budget paths simple (@unique)
      free hn hp dense long initial budget

end Budgets

end OnlineReachabilityPreservers
