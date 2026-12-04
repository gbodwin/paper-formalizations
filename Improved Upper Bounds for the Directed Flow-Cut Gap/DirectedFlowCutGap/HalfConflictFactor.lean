import DirectedFlowCutGap.EdgeRounding

/-! If a half-weight instance is described by pair conflicts, factor one is
exactly feasibility of choosing one side of every pair. Degree prices force
an all-cost rounding oracle to solve these equalities simultaneously. -/
namespace DirectedFlowCutGap.HalfConflictFactor

open scoped BigOperators NNReal ENNReal
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Arc (V : Type*) := V × V
abbrev Conflict (V : Type*) := Arc V × Arc V

private def score (X : Finset (Arc V)) (p : Conflict V) : ℝ≥0 :=
  (if p.1 ∈ X then 1 else 0) + (if p.2 ∈ X then 1 else 0)

private def degreePrice (pairs : Finset (Conflict V)) (e : Arc V) : ℝ≥0 :=
  ∑ p ∈ pairs, ((if e = p.1 then 1 else 0) + (if e = p.2 then 1 else 0))

omit [Fintype V] in
private theorem sum_degreePrice (pairs : Finset (Conflict V)) (X : Finset (Arc V)) :
    (∑ e ∈ X, degreePrice pairs e) = ∑ p ∈ pairs, score X p := by
  unfold degreePrice score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [Finset.sum_add_distrib]

omit [Fintype V] in
private theorem score_one_le_of_hit {X : Finset (Arc V)} {p : Conflict V}
    (hit : p.1 ∈ X ∨ p.2 ∈ X) : 1 ≤ score X p := by
  rcases hit with first | second
  · simp [score, first]
  · simp [score, second]

/-- Pair constraints that hold for every valid cut must be split by some
cut whenever the graph admits an all-cost factor of one. -/
theorem split_of_factor_one (G : Digraph V) (w : Arc V → ℝ≥0) (pairs : Finset (Conflict V))
    (actual : ∀ p ∈ pairs, p.1 ∈ graphEdges G ∧ p.2 ∈ graphEdges G)
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2)
    (valid_hits : ∀ X ⊆ graphEdges G, IsIntegralEdgeCut G X (edgeThresholdDemands G w) →
      ∀ p ∈ pairs, p.1 ∈ X ∨ p.2 ∈ X)
    (factor : HasEdgeRoundingFactor G w 1) :
    ∃ X ⊆ graphEdges G, ∀ p ∈ pairs, p.1 ∈ X ↔ p.2 ∉ X := by
  classical
  let E := graphEdges G
  obtain ⟨X, actualX, valid, bound⟩ := factor.round (degreePrice pairs)
  have hit := valid_hits X actualX valid
  have cap : (weightedEdgeCost G (degreePrice pairs) w : ℝ≥0) = ∑ p ∈ pairs, 1 := by
    unfold weightedEdgeCost
    calc
      _ = ∑ e ∈ E, degreePrice pairs e * (1 / 2) := by
        apply Finset.sum_congr rfl
        intro e member
        rw [half e member]
      _ = (∑ p ∈ pairs, score E p) * (1 / 2) := by
        rw [← Finset.sum_mul, sum_degreePrice]
      _ = (∑ p ∈ pairs, (2 : ℝ≥0)) * (1 / 2) := by
        congr 1
        apply Finset.sum_congr rfl
        intro p member
        have first : p.1 ∈ E := (actual p member).1
        have second : p.2 ∈ E := (actual p member).2
        norm_num [score, first, second]
      _ = _ := by rw [Finset.sum_mul]; norm_num
  rw [one_mul, NNReal.coe_le_coe, edgeCutCost_eq_sum_of_subset _ _ actualX,
    sum_degreePrice, cap] at bound
  have exactScore (p : Conflict V) (member : p ∈ pairs) : score X p = 1 := by
    apply le_antisymm _ (score_one_le_of_hit (hit p member))
    by_contra! tooLarge
    exact (not_lt_of_ge bound) (Finset.sum_lt_sum (fun q present => score_one_le_of_hit (hit q present))
      ⟨p, member, tooLarge⟩)
  refine ⟨X, actualX, fun p member => ?_⟩
  have h := exactScore p member
  by_cases first : p.1 ∈ X
  · by_cases second : p.2 ∈ X
    · norm_num [score, first, second] at h
    · simp [first, second]
  · by_cases second : p.2 ∈ X
    · simp [first, second]
    · norm_num [score, first, second] at h

/-- Two complementary valid cuts imply a factor of one at uniform half
weights by selecting the cheaper cut for the given costs. -/
theorem factor_one_of_complementary (G : Digraph V) (w : Arc V → ℝ≥0)
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2) (X : Finset (Arc V)) (actualX : X ⊆ graphEdges G)
    (validX : IsIntegralEdgeCut G X (edgeThresholdDemands G w))
    (validY : IsIntegralEdgeCut G (graphEdges G \ X) (edgeThresholdDemands G w)) :
    HasEdgeRoundingFactor G w 1 := by
  let E := graphEdges G
  let Y := E \ X
  have actualY : Y ⊆ E := Finset.sdiff_subset
  refine ⟨zero_le_one, fun c => ?_⟩
  have total : (edgeCutCost G c X : ℝ) + (edgeCutCost G c Y : ℝ) =
      2 * (weightedEdgeCost G c w : ℝ) := by
    rw [edgeCutCost_eq_sum_of_subset _ _ actualX, edgeCutCost_eq_sum_of_subset _ _ actualY]
    have split := Finset.sum_sdiff actualX (f := c)
    have cap : weightedEdgeCost G c w = (∑ e ∈ E, c e) * (1 / 2) := by
      unfold weightedEdgeCost
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun e member => by rw [half e member])
    rw [cap, NNReal.coe_mul]
    have summands : (↑(∑ e ∈ X, c e) : ℝ) + ↑(∑ e ∈ Y, c e) = ↑(∑ e ∈ E, c e) := by
      have sumEq : (∑ e ∈ X, c e) + ∑ e ∈ Y, c e = ∑ e ∈ E, c e := by
        rw [add_comm]
        exact split
      exact_mod_cast sumEq
    rw [summands]
    norm_num [NNReal.coe_div]
    ring
  by_cases useX : (edgeCutCost G c X : ℝ) ≤ weightedEdgeCost G c w
  · exact ⟨X, actualX, validX, by simpa using useX⟩
  · have useY : (edgeCutCost G c Y : ℝ) ≤ weightedEdgeCost G c w := by linarith
    exact ⟨Y, actualY, validY, by simpa using useY⟩

/-- On a half-weight graph whose valid cuts are exactly the sets meeting
all listed pairs, an exact factor of one is equivalent to a split that
separates the two arcs of every listed pair. -/
theorem factor_one_iff (G : Digraph V) (w : Arc V → ℝ≥0) (pairs : Finset (Conflict V))
    (actual : ∀ p ∈ pairs, p.1 ∈ graphEdges G ∧ p.2 ∈ graphEdges G)
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2)
    (valid_iff : ∀ X ⊆ graphEdges G,
      IsIntegralEdgeCut G X (edgeThresholdDemands G w) ↔
        ∀ p ∈ pairs, p.1 ∈ X ∨ p.2 ∈ X) :
    HasEdgeRoundingFactor G w 1 ↔
      ∃ X ⊆ graphEdges G, ∀ p ∈ pairs, p.1 ∈ X ↔ p.2 ∉ X := by
  classical
  let E := graphEdges G
  constructor
  · exact split_of_factor_one G w pairs actual half (fun X actualX => (valid_iff X actualX).mp)
  · rintro ⟨X, actualX, sides⟩
    let Y := E \ X
    have actualY : Y ⊆ E := Finset.sdiff_subset
    have hitsX (p : Conflict V) (member : p ∈ pairs) : p.1 ∈ X ∨ p.2 ∈ X := by
      by_cases second : p.2 ∈ X
      · exact Or.inr second
      · exact Or.inl ((sides p member).mpr second)
    have hitsY (p : Conflict V) (member : p ∈ pairs) : p.1 ∈ Y ∨ p.2 ∈ Y := by
      by_cases first : p.1 ∈ X
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨(actual p member).2, (sides p member).mp first⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨(actual p member).1, first⟩)
    exact factor_one_of_complementary G w half X actualX ((valid_iff X actualX).mpr hitsX)
      ((valid_iff Y actualY).mpr hitsY)

/-- Every composable pair of actual arcs with distinct endpoints. -/
noncomputable def twoStepConflicts (G : Digraph V) : Finset (Conflict V) :=
  (graphEdges G ×ˢ graphEdges G).filter (fun p => p.1.2 = p.2.1 ∧ p.1.1 ≠ p.2.2)

private theorem pathWeight_half {G : Digraph V} {w : Arc V → ℝ≥0}
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2) {s t : V} (p : SimplePath G s t) :
    p.edgeWeight w = (p.edgeLength : ℝ≥0) / 2 := by
  unfold SimplePath.edgeWeight
  calc
    _ = ∑ e ∈ p.edges, (1 / 2 : ℝ≥0) := Finset.sum_congr rfl (fun e member => half e (p.edges_subset_graphEdges member))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem demand_of_no_direct {G : Digraph V} {w : Arc V → ℝ≥0}
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2) {s t : V}
    (different : s ≠ t) (noDirect : ¬ G.Adj s t) : (s,t) ∈ edgeThresholdDemands G w := by
  change (1 : ℝ≥0∞) ≤ edgeDistance G w s t
  rw [← ENNReal.coe_one, coe_le_edgeDistance_iff]
  intro path
  have length : 2 ≤ path.edgeLength := by
    by_contra! smaller
    by_cases zero : path.edgeLength = 0
    · apply different
      have same : (0 : Fin (path.edgeLength + 1)) = Fin.last path.edgeLength := Fin.ext (by simpa using zero.symm)
      exact path.source_eq.symm.trans ((congrArg path.vertex same).trans path.target_eq)
    · have one : path.edgeLength = 1 := by omega
      let i : Fin path.edgeLength := ⟨0, by omega⟩
      have source : i.castSucc = 0 := Fin.ext rfl
      have target : i.succ = Fin.last path.edgeLength := Fin.ext (by simpa [i] using one.symm)
      have arc := path.adjacent i
      rw [source, target, path.source_eq, path.target_eq] at arc
      exact noDirect arc
  rw [pathWeight_half half]
  have count : (2 : ℝ≥0) ≤ (path.edgeLength : ℝ≥0) := by exact_mod_cast length
  exact (le_div_iff₀ (by norm_num)).mpr (by simpa using count)

theorem valid_iff_twoStep (G : Digraph V) (w : Arc V → ℝ≥0)
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2)
    (shortcutFree : ∀ s u t, s ≠ t → G.Adj s u → G.Adj u t → ¬ G.Adj s t)
    (X : Finset (Arc V)) : IsIntegralEdgeCut G X (edgeThresholdDemands G w) ↔
      ∀ p ∈ twoStepConflicts G, p.1 ∈ X ∨ p.2 ∈ X := by
  classical
  constructor
  · intro valid p member
    rcases p with ⟨⟨s,u⟩,⟨v,t⟩⟩
    obtain ⟨actual, joins, distinct⟩ := Finset.mem_filter.mp member
    change u = v at joins
    subst v
    have both := Finset.mem_product.mp actual
    have first := (mem_graphEdges G (s,u)).mp both.1
    have second := (mem_graphEdges G (u,t)).mp both.2
    have far := demand_of_no_direct half distinct (shortcutFree s u t distinct first second)
    have cuts := valid s t far
    by_contra! misses
    exact (edgeCutsPair_iff_no_deleted_walk _ _ _ _).mp cuts
      ⟨.cons ⟨first, misses.1⟩ (.cons ⟨second, misses.2⟩ (.refl t))⟩
  · intro hits s t far path
    have large := (coe_le_edgeDistance_iff G w s t 1).mp far path
    rw [pathWeight_half half] at large
    have count : (2 : ℝ≥0) ≤ (path.edgeLength : ℝ≥0) := by
      simpa using (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mp large
    have length : 2 ≤ path.edgeLength := by exact_mod_cast count
    let i : Fin path.edgeLength := ⟨0, by omega⟩
    let j : Fin path.edgeLength := ⟨1, by omega⟩
    have first := path.edgeAt_mem_edges i
    have second := path.edgeAt_mem_edges j
    have joins : i.succ = j.castSucc := Fin.ext rfl
    have different : path.vertex i.castSucc ≠ path.vertex j.succ := by
      intro same
      have indexes := path.injective same
      have values := congrArg Fin.val indexes
      simp [i,j] at values
    have member : (path.edgeAt i,path.edgeAt j) ∈ twoStepConflicts G :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨path.edges_subset_graphEdges first,path.edges_subset_graphEdges second⟩,
        congrArg path.vertex joins,different⟩
    rcases hits _ member with chosen | chosen
    · exact ⟨_,first,chosen⟩
    · exact ⟨_,second,chosen⟩

/-- Demand-realizing two-arc walks, allowing shortcuts elsewhere. -/
noncomputable def demandTwoStepConflicts (G : Digraph V) : Finset (Conflict V) :=
  by classical exact (twoStepConflicts G).filter (fun p => ¬ G.Adj p.1.1 p.2.2)

/-- Every original threshold cut must hit each two-arc walk between
endpoints with distinct labels and no direct arc. -/
theorem hits_demandTwoStep (G : Digraph V) (w : Arc V → ℝ≥0)
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2) (X : Finset (Arc V))
    (valid : IsIntegralEdgeCut G X (edgeThresholdDemands G w)) :
    ∀ p ∈ demandTwoStepConflicts G, p.1 ∈ X ∨ p.2 ∈ X := by
  classical
  rintro ⟨⟨s,u⟩,⟨v,t⟩⟩ member
  obtain ⟨twoStep, noDirect⟩ := Finset.mem_filter.mp member
  obtain ⟨actual, joins, distinct⟩ := Finset.mem_filter.mp twoStep
  change u = v at joins
  subst v
  have both := Finset.mem_product.mp actual
  have first := (mem_graphEdges G (s,u)).mp both.1
  have second := (mem_graphEdges G (u,t)).mp both.2
  have far := demand_of_no_direct half distinct noDirect
  by_contra! misses
  exact (edgeCutsPair_iff_no_deleted_walk _ _ _ _).mp (valid s t far)
    ⟨.cons ⟨first, misses.1⟩ (.cons ⟨second, misses.2⟩ (.refl t))⟩

/-- Even on graphs with shortcuts, a factor-one algorithm must split all
of the demand-realizing two-arc conflicts. -/
theorem split_demandTwoStep_of_factor_one (G : Digraph V) (w : Arc V → ℝ≥0)
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2) (factor : HasEdgeRoundingFactor G w 1) :
    ∃ X ⊆ graphEdges G, ∀ p ∈ demandTwoStepConflicts G, p.1 ∈ X ↔ p.2 ∉ X := by
  classical
  refine split_of_factor_one G w (demandTwoStepConflicts G) (fun _ member => ?_) half
    (fun X _ => hits_demandTwoStep G w half X) factor
  exact Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1

/-- When every genuine two-step walk has no direct shortcut, the associated
pair constraints characterize all threshold cuts at uniform half weights. -/
theorem factor_one_iff_twoStep (G : Digraph V) (w : Arc V → ℝ≥0)
    (half : ∀ e ∈ graphEdges G, w e = 1 / 2)
    (shortcutFree : ∀ s u t, s ≠ t → G.Adj s u → G.Adj u t → ¬ G.Adj s t) :
    HasEdgeRoundingFactor G w 1 ↔
      ∃ X ⊆ graphEdges G, ∀ p ∈ twoStepConflicts G, p.1 ∈ X ↔ p.2 ∉ X := by
  apply factor_one_iff G w (twoStepConflicts G) (fun _ member => Finset.mem_product.mp (Finset.mem_filter.mp member).1) half
  exact fun X _ => valid_iff_twoStep G w half shortcutFree X

end DirectedFlowCutGap.HalfConflictFactor
