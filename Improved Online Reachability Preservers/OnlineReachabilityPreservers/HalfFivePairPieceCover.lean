import OnlineReachabilityPreservers.HalfFivePairPieceRepair

/-!
# Half-five covers of unmatched path-piece pairs

A rejected shared copy gives a cover condition on its two occurrences.
Matching cells and minimizing each copy's cover realizes a smallest
repair of the supported path comparisons. A dense input has a fitting
rectangle at the original widths carrying at least 27/31 of the mass.
This yields a sufficient budget for clearing the degree and path
conflicts before trimming to the rectangle.
-/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

variable {n p : ℕ}

/-- A rejected piece pair asks for a deletion in at least one of the
two rows containing its shared copy. -/
def OppositeUnmatchedPieceCopy {paths : Fin p → List (Fin n)} {D L : ℕ}
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))
    (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (a b : ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D) : Prop :=
  a ∈ support ∧ b ∈ support ∧ a.1.fst < b.1.fst ∧ a.2 = b.2 ∧
    degreeFirstPairCell paths D L a.1.fst b.1.fst a.2 ∉ selected a.1.fst b.1.fst

/-- A cover can delete the occurrence in either parent row. All live
common copies then belong to the selected piece pairs. -/
theorem degreeFirstPairCellMatching_after_cover_unmatched_piece_copies
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (matching : ∀ a b, a < b → PiecePairMatching (selected a b))
    {cover : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (hits : ∀ ⦃a b⦄, OppositeUnmatchedPieceCopy support selected a b → a ∈ cover ∨ b ∈ cover) :
    DegreeFirstPairCellMatching paths D L (support \ cover) := by
  apply (degreeFirstPairCellMatching_iff_piece_pair_matching (sdiff_subset.trans valid)).mpr
  intro a b order
  apply (matching a b order).mono
  intro cell on
  obtain ⟨v,shared,rfl⟩ := mem_image.mp on
  obtain ⟨⟨j,ja,jOn⟩,⟨k,kb,kOn⟩⟩ := mem_sharedDegreeCopies.mp shared
  obtain ⟨jBefore,jAlive⟩ := mem_sdiff.mp jOn
  obtain ⟨kBefore,kAlive⟩ := mem_sdiff.mp kOn
  subst a
  subst b
  by_contra rejected
  exact (hits ⟨jBefore,kBefore,order,rfl,rejected⟩).elim jAlive kAlive

/-- Once the degree threshold has removed degree returns, any cover of
the rejected path-piece copies clears all supported split conflicts. -/
theorem no_supportedDegreeFirstConflict_after_cover_unmatched_piece_copies
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (threshold : Fin p → Fin p → ℕ)
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (kept : ∀ {c}, c ∈ support → (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold)
    (selected : Fin p → Fin p → Finset (ℕ × ℕ))
    (matching : ∀ a b, a < b → PiecePairMatching (selected a b))
    {cover : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (hits : ∀ ⦃a b⦄, OppositeUnmatchedPieceCopy support selected a b → a ∈ cover ∨ b ∈ cover) :
    ∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L (support \ cover) a b :=
  no_supportedDegreeFirstConflict_of_threshold_of_pair_matching threshold
    (sdiff_subset.trans valid) (fun on => kept (mem_sdiff.mp on).1)
    (degreeFirstPairCellMatching_after_cover_unmatched_piece_copies valid selected matching hits)

private theorem exists_minimum_cover_on {A : Type*} [DecidableEq A]
    (support : Finset A) (edge : A → A → Prop) :
    ∃ cover ⊆ support, (∀ ⦃a b⦄, a ∈ support → b ∈ support → edge a b → a ∈ cover ∨ b ∈ cover) ∧
      ∀ other : Finset A, (∀ ⦃a b⦄, a ∈ support → b ∈ support → edge a b → a ∈ other ∨ b ∈ other) →
        cover.card ≤ other.card := by
  classical
  let choices := support.powerset.filter fun c =>
    ∀ ⦃a b⦄, a ∈ support → b ∈ support → edge a b → a ∈ c ∨ b ∈ c
  have available : support ∈ choices := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl,fun _ _ on _ _ => Or.inl on⟩
  obtain ⟨cover,on,best⟩ := exists_min_image choices Finset.card ⟨support,available⟩
  refine ⟨cover,mem_powerset.mp (mem_filter.mp on).1,(mem_filter.mp on).2,?_⟩
  intro other hit
  have candidate : support ∩ other ∈ choices := mem_filter.mpr
    ⟨mem_powerset.mpr inter_subset_left,fun _ _ ha hb edge => (hit ha hb edge).imp
      (fun h => mem_inter.mpr ⟨ha,h⟩) (fun h => mem_inter.mpr ⟨hb,h⟩)⟩
  exact (best _ candidate).trans (card_le_card inter_subset_right)

/-- For fixed selected cells, minimum valid deletions of unmatched
shared copies decompose exactly by the degree-copy label. The union
of the per-copy minima is a minimum global cover of the rejected pairs. -/
theorem exists_minimum_unmatched_piece_copy_cover
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    (support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D))
    (selected : Fin p → Fin p → Finset (ℕ × ℕ)) :
    let C := ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D
    let V := ListVertexBlockIndex paths D
    let edge := OppositeUnmatchedPieceCopy support selected
    ∃ covers : V → Finset C,
      (∀ v, covers v ⊆ support.filter (fun z => z.2 = v)) ∧
      ((univ.biUnion covers).card = ∑ v, (covers v).card) ∧
      (∀ ⦃a b⦄, edge a b → a ∈ univ.biUnion covers ∨ b ∈ univ.biUnion covers) ∧
      ∀ other : Finset C, (∀ ⦃a b⦄, edge a b → a ∈ other ∨ b ∈ other) →
        (∑ v, (covers v).card) ≤ other.card := by
  classical
  let V := ListVertexBlockIndex paths D
  let C := ListBlockIndex (splitListVertices paths D) L × V
  let edge := OppositeUnmatchedPieceCopy support selected
  let inCopy (v : V) := support.filter fun z => z.2 = v
  choose covers sub hits minimum using fun v => exists_minimum_cover_on (inCopy v) edge
  have label {v : V} {cell : C} (on : cell ∈ covers v) : cell.2 = v := (mem_filter.mp (sub v on)).2
  refine ⟨covers,sub,?_,?_,?_⟩
  · apply card_biUnion
    intro u _ v _ ne
    change Disjoint (covers u) (covers v)
    rw [disjoint_left]
    exact fun _ au av => ne ((label au).symm.trans (label av))
  · intro a b on
    have left : a ∈ inCopy a.2 := mem_filter.mpr ⟨on.1,rfl⟩
    have right : b ∈ inCopy a.2 := mem_filter.mpr ⟨on.2.1,on.2.2.2.1.symm⟩
    exact (hits _ left right on).imp (fun ha => mem_biUnion.mpr ⟨a.2,mem_univ _,ha⟩)
      (fun hb => mem_biUnion.mpr ⟨a.2,mem_univ _,hb⟩)
  · intro other valid
    have restricted (v : V) : (covers v).card ≤ (other.filter fun c => c.2 = v).card := by
      apply minimum
      intro a b ha hb adjacent
      exact (valid adjacent).imp (fun on => mem_filter.mpr ⟨on,(mem_filter.mp ha).2⟩)
        (fun on => mem_filter.mpr ⟨on,(mem_filter.mp hb).2⟩)
    calc
      _ ≤ ∑ v : V, (other.filter fun c => c.2 = v).card := sum_le_sum fun v _ => restricted v
      _ = other.card := (card_eq_sum_card_fiberwise (f := Prod.snd) (s := other) (t := univ)
        fun _ _ => mem_univ _).symm

/-- Every valid repair of the path comparisons induces selected
piece pairs for which its own deleted set covers the rejected copies. -/
theorem exists_piece_pair_choice_of_matching_repair
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support cover : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ)
    (clear : DegreeFirstPairCellMatching paths D L (support \ cover)) :
    ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
      (∀ a b, selected a b ⊆ (sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b)) ∧
      (∀ a b, a < b → PiecePairMatching (selected a b)) ∧
      (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy support selected a b → a ∈ cover ∨ b ∈ cover) := by
  classical
  let selected a b := (sharedDegreeCopies (support \ cover) a b).image (degreeFirstPairCell paths D L a b)
  refine ⟨selected,?_,(degreeFirstPairCellMatching_iff_piece_pair_matching (sdiff_subset.trans valid)).mp clear,?_⟩
  · intro a b
    apply image_subset_image
    intro x on
    obtain ⟨⟨j,ja,jOn⟩,⟨k,kb,kOn⟩⟩ := mem_sharedDegreeCopies.mp on
    exact mem_sharedDegreeCopies.mpr ⟨⟨j,ja,(mem_sdiff.mp jOn).1⟩,⟨k,kb,(mem_sdiff.mp kOn).1⟩⟩
  · rintro ⟨j,x⟩ ⟨k,y⟩ ⟨jOn,kOn,_,same,rejected⟩
    change x = y at same
    subst y
    by_contra! both
    apply rejected
    exact mem_image_of_mem _ (mem_sharedDegreeCopies.mpr
      ⟨⟨j,rfl,mem_sdiff.mpr ⟨jOn,both.1⟩⟩,⟨k,rfl,mem_sdiff.mpr ⟨kOn,both.2⟩⟩⟩)

/-- Among arbitrary incidence deletions for path comparisons, an
optimal repair is attained by a choice of matched piece pairs and a
minimum cover on each copied vertex. -/
theorem exists_optimal_unmatched_piece_copy_cover
    {paths : Fin p → List (Fin n)} {D L : ℕ}
    {support : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)}
    (valid : support ⊆ pieceIncidences (listRegularizedPaths paths D L) univ) :
    let C := ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D
    let V := ListVertexBlockIndex paths D
    ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ), ∃ covers : V → Finset C,
      (∀ a b, selected a b ⊆ (sharedDegreeCopies support a b).image (degreeFirstPairCell paths D L a b)) ∧
      (∀ a b, a < b → PiecePairMatching (selected a b)) ∧
      (∀ v, covers v ⊆ support.filter (fun z => z.2 = v)) ∧
      ((univ.biUnion covers).card = ∑ v, (covers v).card) ∧
      (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy support selected a b → a ∈ univ.biUnion covers ∨ b ∈ univ.biUnion covers) ∧
      (∀ other : Finset C, DegreeFirstPairCellMatching paths D L (support \ other) →
        (∑ v, (covers v).card) ≤ other.card) := by
  classical
  let choices := support.powerset.filter fun mask => DegreeFirstPairCellMatching paths D L (support \ mask)
  have any : support ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr Subset.rfl,?_⟩
    rw [sdiff_self]
    intro _ _ _ _ _ _ _ xOn
    exact (notMem_empty _ xOn).elim
  obtain ⟨least,on,minimal⟩ := exists_min_image choices Finset.card ⟨support,any⟩
  obtain ⟨selected,occupies,matching,hits⟩ :=
    exists_piece_pair_choice_of_matching_repair valid (mem_filter.mp on).2
  obtain ⟨covers,sub,count,hitCopy,minimum⟩ := exists_minimum_unmatched_piece_copy_cover support selected
  refine ⟨selected,covers,occupies,matching,sub,count,hitCopy,?_⟩
  intro other safe
  have clipped : support \ (support ∩ other) = support \ other := by
    ext c
    simp only [mem_sdiff,mem_inter]
    tauto
  have candidate : support ∩ other ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,clipped.symm ▸ safe⟩
  exact (minimum least hits).trans ((minimal _ candidate).trans (card_le_card inter_subset_right))

/-- An incidence cover of the rejected copies within an original-width
rectangle gives the half-five cleaner as soon as the remaining
incidence count pays the rounded charge. -/
theorem regularization_list_frozen_half_five_of_piece_pair_cover
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (threshold : Fin p → Fin p → ℕ)
    (rectangle : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
      ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
      let first := (degreeFirstRectangleIncidences paths D L A B).filter fun c =>
        (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold
      ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
        (∀ a b, a < b → PiecePairMatching (selected a b)) ∧
      ∃ cover,
        (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy first selected a b → a ∈ cover ∨ b ∈ cover) ∧
        ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*B.card < (first \ cover).card) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_supported_rounded_rectangle simple free hn hp dense long
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  obtain ⟨A,va,B,pa,selected,matching,cover,hits,margin⟩ := rectangle
  let first := (degreeFirstRectangleIncidences paths D L A B).filter fun c =>
    (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold
  have valid : first ⊆ pieceIncidences (listRegularizedPaths paths D L) univ :=
    fun _ on => (mem_filter.mp (mem_filter.mp on).1).1
  exact ⟨A,va,B,pa,first \ cover,sdiff_subset.trans (filter_subset _ _),
    no_supportedDegreeFirstConflict_after_cover_unmatched_piece_copies threshold valid
      (fun on => (mem_filter.mp on).2) selected matching hits,margin⟩


/-- For a dense input, an original-width rectangle may lose at most
two thirty-firsts of the total mass on each support. -/
theorem exists_degree_first_rectangle_of_dense_mass
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (hn : 0 < n) (hp : 0 < p)
    (dense : 8*max n p < ∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
    ∃ A : Finset (ListVertexBlockIndex paths D), A.card ≤ n ∧
    ∃ B : Finset (ListBlockIndex (splitListVertices paths D) L), B.card ≤ p ∧
      27*M ≤ 31*(degreeFirstRectangleIncidences paths D L A B).card := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let J := ListBlockIndex (splitListVertices paths D) L
  let V := ListVertexBlockIndex paths D
  let raw := listRegularizedPaths paths D L
  let all := pieceIncidences raw univ
  let sets (j : J) := (raw j).toFinset
  let weight (v : V) := (occurrences sets v).card
  have nDense : 8*n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans dense.le
  have pDense : 8*p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans dense.le
  have nFits : n ≤ M := by omega
  have pFits : p ≤ M := by omega
  have positive : 0 < M := hn.trans_le nFits
  have dPos : 0 < D := (four_average_width hn nFits).1
  have lPos : 0 < L := (four_average_width hp pFits).1
  have mass := (regularization_list_mass_caps paths simple D L dPos lPos).1
  have rawSimple := listRegularizedPaths_simple paths simple D L
  have vertexMass : (∑ v, weight v) = M := calc
    _ = ∑ j, (sets j).card := sum_occurrences sets
    _ = ∑ j, (raw j).length := sum_congr rfl (fun j _ => List.toFinset_card_of_nodup (rawSimple j))
    _ = M := mass
  obtain ⟨fullV,fullJ,filledV,remainderV,filledJ,remainderJ⟩ :=
    listRegularizedPaths_full_block_profiles paths simple dPos lPos
  have leftV : (univ \ fullV).card ≤ n := by simpa only [Fintype.card_fin] using remainderV.le
  have leftJ : (univ \ fullJ).card ≤ p := by simpa only [Fintype.card_fin] using remainderJ.le
  have capacity {q : ℕ} (pos : 0 < q) (many : 8*q ≤ M) :
      31*M ≤ 8*((4*M/q)*q) := by
    have floor := four_average_width_product pos (M := M)
    omega
  have spaceV : M ≤ D*n := by
    have cap : 31*M ≤ 8*(D*n) := capacity hn nDense
    omega
  have spaceJ : M ≤ L*p := by
    have cap : 31*M ≤ 8*(L*p) := capacity hp pDense
    omega
  obtain ⟨A,va,trimV⟩ := trim_full_weight_blocks_quadratic weight fullV dPos filledV leftV
    (by rw [vertexMass]; exact spaceV)
  obtain ⟨B,pa,trimJ⟩ := trim_full_weight_blocks_quadratic (fun j => (raw j).length) fullJ
    lPos filledJ leftJ (by rw [show (∑ j, (raw j).length) = M from mass]; exact spaceJ)
  let X := ∑ v ∈ univ \ A, weight v
  let Y := ∑ j ∈ univ \ B, (raw j).length
  have trim {q T : ℕ} (pos : 0 < q) (many : 8*q ≤ M) (bounded : 4*((4*M/q)*q)*T ≤ M^2) :
      31*T ≤ 2*M := by
    apply (Nat.mul_le_mul_left_iff positive).mp
    calc
      _ = (31*M)*T := by ring
      _ ≤ (8*((4*M/q)*q))*T := Nat.mul_le_mul_right _ (capacity pos many)
      _ = 2*(4*((4*M/q)*q)*T) := by ring
      _ ≤ 2*M^2 := Nat.mul_le_mul_left _ bounded
      _ = _ := by ring
  have boundX : 31*X ≤ 2*M := trim hn nDense (by
    change 4*(D*n)*X ≤ M^2
    simpa only [vertexMass] using trimV)
  have boundY : 31*Y ≤ 2*M := trim hp pDense (by
    change 4*(L*p)*Y ≤ M^2
    simpa only [show (∑ j, (raw j).length) = M from mass] using trimJ)
  let badV := (univ \ A).biUnion fun v => (occurrences sets v).image (fun j => (j,v))
  let badJ := pieceIncidences raw (univ \ B)
  have vLoss : badV.card ≤ X := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have jLoss : badJ.card = Y := pieceIncidences_card rawSimple _
  let support := degreeFirstRectangleIncidences paths D L A B
  have sub : support ⊆ all := filter_subset _ _
  have memRect {a : J × V} : a ∈ support ↔ a ∈ all ∧ a.1 ∈ B ∧ a.2 ∈ A := mem_filter
  have loss : all \ support ⊆ badV ∪ badJ := by
    intro a omitted
    obtain ⟨old,outside⟩ := mem_sdiff.mp omitted
    obtain ⟨_,onRow⟩ := mem_pieceIncidences.mp old
    by_cases notJ : a.1 ∈ B
    · have notV : a.2 ∉ A := fun on => outside (memRect.mpr ⟨old,notJ,on⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨a.2,mem_sdiff.mpr ⟨mem_univ _,notV⟩,
        mem_image.mpr ⟨a.1,mem_occurrences.mpr (List.mem_toFinset.mpr onRow),rfl⟩⟩)
    · exact mem_union_right _ (mem_pieceIncidences.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,notJ⟩,onRow⟩)
  have removed := (card_le_card loss).trans (card_union_le _ _)
  have count := card_sdiff_add_card_eq_card sub
  have massAll : all.card = M := (pieceIncidences_card rawSimple univ).trans mass
  rw [massAll] at count
  refine ⟨A,va,B,pa,?_⟩
  change 27*M ≤ 31*support.card
  omega

/-- When some deletion of at most 23/62 of the original
incidences clears the supported conflicts, the original caps fit and
at least one eighth of the original mass can be retained. -/
theorem regularization_list_frozen_half_five_of_sparse_supported_deletions
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (certificate : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      let all := pieceIncidences (listRegularizedPaths paths D L) univ
      ∃ deleted, 62*deleted.card ≤ 23*M ∧
        (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L (all \ deleted) a b)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,va,q,pa,clean,nd,safe,mass,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free (by decide) hn hp dense long low
    exact ⟨v,va,q,pa,clean,nd,safe.halfFree,mass,upper,caps⟩
  let D := 4*M/n
  let L := 4*M/p
  let all := pieceIncidences (listRegularizedPaths paths D L) univ
  obtain ⟨deleted,limit,clear⟩ := certificate
  obtain ⟨A,va,B,pa,trim⟩ := exists_degree_first_rectangle_of_dense_mass simple hn hp (lt_of_not_ge low)
  let support := degreeFirstRectangleIncidences paths D L A B
  let kept := support \ deleted
  have sub : support ⊆ all := filter_subset _ _
  have safe {a b} (edge : SupportedDegreeFirstConflict paths D L kept a b) : False :=
    clear (edge.mono (sdiff_subset_sdiff sub Subset.rfl))
  have halfMass : M ≤ 2*kept.card := by
    have diff : support.card ≤ kept.card+deleted.card := card_le_card_sdiff_add_card
    change 27*M ≤ 31*support.card at trim
    change 62*deleted.card ≤ 23*M at limit
    omega
  have charge {q r : ℕ} (leQ : r ≤ q) :
      4*(((M-1)/(4*q))*r) ≤ M-1 := calc
    _ ≤ 4*(((M-1)/(4*q))*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ leQ)
    _ = ((M-1)/(4*q))*(4*q) := by ring
    _ ≤ M-1 := Nat.div_mul_le_self _ _
  have margin : ((M-1)/(4*n))*A.card + ((M-1)/(4*p))*B.card < kept.card := by
    have first := charge va
    have second := charge pa
    have positive : 0 < M := hn.trans_le dense
    omega
  exact regularization_list_frozen_half_five_of_supported_rounded_rectangle simple free hn hp dense long
    ⟨A,va,B,pa,kept,sdiff_subset,fun {_ _} => safe,margin⟩


/-- It is enough for the degree-threshold deletion and the subsequent
either-row cover together to remove at most 23/62 of the input mass. -/
theorem regularization_list_frozen_half_five_of_global_piece_pair_cover
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (threshold : Fin p → Fin p → ℕ)
    (certificate : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      let all := pieceIncidences (listRegularizedPaths paths D L) univ
      let first := all.filter fun c => (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold
      ∃ selected : Fin p → Fin p → Finset (ℕ × ℕ),
        (∀ a b, a < b → PiecePairMatching (selected a b)) ∧
      ∃ cover,
        (∀ ⦃a b⦄, OppositeUnmatchedPieceCopy first selected a b → a ∈ cover ∨ b ∈ cover) ∧
        62*(all \ (first \ cover)).card ≤ 23*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_sparse_supported_deletions simple free hn hp dense long
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  let all := pieceIncidences (listRegularizedPaths paths D L) univ
  let first := all.filter fun c => (c.1.fst,c.2) ∉ degreePairThresholdDeletion paths D threshold
  obtain ⟨selected,matching,cover,hits,count⟩ := certificate
  have valid : first ⊆ all := filter_subset _ _
  have clear := no_supportedDegreeFirstConflict_after_cover_unmatched_piece_copies threshold valid
    (fun on => (mem_filter.mp on).2) selected matching hits
  refine ⟨all \ (first \ cover),count,?_⟩
  change ∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L (all \ (all \ (first \ cover))) a b
  rwa [Finset.sdiff_sdiff_eq_self (sdiff_subset.trans valid)]


/-- The sparse supported-deletion bound also gives distinct nonempty
output for the paper's literal input systems. -/
theorem regularization_literal_frozen_half_five_of_sparse_supported_deletions
    {paths : Fin p → List (Fin n)} (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (certificate : let M := ∑ i, (paths i).length; let D := 4*M/n; let L := 4*M/p
      let all := pieceIncidences (listRegularizedPaths paths D L) univ
      ∃ deleted, 62*deleted.card ≤ 23*M ∧
        (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L (all \ deleted) a b)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,safe,retained,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 8) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_sparse_supported_deletions
        (fun i => (valid i).2) free hn hp dense long certificate)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,safe,retained,upper,caps⟩

end OnlineReachabilityPreservers
