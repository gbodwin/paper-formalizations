import OnlineReachabilityPreservers.HalfSixProjection
import OnlineReachabilityPreservers.StartingLowerCaps
import OnlineReachabilityPreservers.OppositeLinkForest

/-! Half-six cleaning when the union of the row comparisons has no directed triangle. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

/-- No three row comparisons form a directed triangle. The rows
supporting the comparisons are allowed to coincide. -/
def NoDirectedComparisonTriangle {I V : Type*} [DecidableEq V] (paths : I → List V) : Prop :=
  ∀ ⦃a b c : I⦄ ⦃x y z : V⦄, Before paths a x y → Before paths b y z → Before paths c z x → False

theorem NoDirectedComparisonTriangle.of_projection {I J V W : Type*} [DecidableEq V] [DecidableEq W]
    {paths : I → List V} {copies : J → List W} (noTriangle : NoDirectedComparisonTriangle paths)
    (parent : J → I) (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths (parent i) (project x) (project y)) :
    NoDirectedComparisonTriangle copies :=
  fun _ _ _ _ _ _ xy yz zx => noTriangle (steps xy) (steps yz) (steps zx)

/-- Two different opposite neighbors of a vertex cannot occur on the same row. -/
theorem NoDirectedComparisonTriangle.opposite_neighbors_eq {I V : Type*} [DecidableEq V]
    {paths : I → List V} (noTriangle : NoDirectedComparisonTriangle paths)
    {r a b c d : I} {x y z : V} (first : OppositeNeighbors paths a b x y)
    (second : OppositeNeighbors paths c d x z) (yIn : y ∈ paths r) (zIn : z ∈ paths r) : y = z := by
  by_contra apart
  rcases listBefore_total yIn zIn apart with yz | zy
  · exact noTriangle yz second.2.2.1 first.2.1
  · exact noTriangle zy first.2.2.1 second.2.1

/-- With no directed comparison triangle, the four row incidences of
each opposite link are disjoint from those of every other link. -/
theorem oppositeLinkGraphOfHalfTwo_four_mul_card_edges_le_of_no_comparison_triangle
    {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ} {paths : Fin p → List V}
    (two : HalfBridgeFree (Before paths) 2) (simple : ∀ i, (paths i).Nodup)
    (noTriangle : NoDirectedComparisonTriangle paths) :
    4*Nat.card (oppositeLinkGraphOfHalfTwo paths two).edgeSet ≤ ∑ i, (paths i).length := by
  classical
  let G := oppositeLinkGraphOfHalfTwo paths two
  have owners (d : G.Dart) : ∃ a b, OppositeNeighbors paths a b d.fst d.snd := d.adj
  choose front back link using owners
  let owner (x : G.Dart × Bool) : Fin p := if x.2 then front x.1 else back x.1
  have both (d : G.Dart) (side : Bool) :
      d.fst ∈ paths (owner (d,side)) ∧ d.snd ∈ paths (owner (d,side)) := by
    cases side
    · exact ⟨(link d).2.2.1.2.1,(link d).2.2.1.1⟩
    · exact ⟨(link d).2.1.1,(link d).2.1.2.1⟩
  let incidence := (univ : Finset (Fin p × V)).filter fun q => q.2 ∈ paths q.1
  let charge (x : G.Dart × Bool) : incidence :=
    ⟨(owner x,x.1.fst),mem_filter.mpr ⟨mem_univ _,(both x.1 x.2).1⟩⟩
  have injective : Function.Injective charge := by
    intro x y same
    have samePair := congrArg Subtype.val same
    have sameRow : owner x = owner y := congrArg Prod.fst samePair
    have sameStart : x.1.fst = y.1.fst := congrArg Prod.snd samePair
    have aligned : OppositeNeighbors paths (front y.1) (back y.1) x.1.fst y.1.snd :=
      sameStart.symm ▸ link y.1
    have sameEnd : x.1.snd = y.1.snd :=
      noTriangle.opposite_neighbors_eq (link x.1) aligned (both x.1 x.2).2 (sameRow.symm ▸ (both y.1 y.2).2)
    have sameDart : x.1 = y.1 := SimpleGraph.Dart.ext _ _ (Prod.ext sameStart sameEnd)
    have sameSide : x.2 = y.2 := by
      rcases x with ⟨d,first⟩
      rcases y with ⟨e,second⟩
      dsimp only at sameDart ⊢
      subst e
      cases first <;> cases second
      · rfl
      · exact ((link d).1 sameRow.symm).elim
      · exact ((link d).1 sameRow).elim
      · rfl
    exact Prod.ext sameDart sameSide
  have size : incidence.card = ∑ i, (paths i).length := by
    unfold incidence
    rw [card_filter,← univ_product_univ,Finset.sum_product]
    apply sum_congr rfl
    intro i _
    rw [← card_filter,← List.toFinset_card_of_nodup (simple i)]
    congr 1
    ext x
    simp
  have count : Fintype.card (G.Dart × Bool) ≤ Fintype.card incidence :=
    Fintype.card_le_of_injective charge injective
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,size,G.dart_card_eq_twice_card_edges] at count
  change 4*Nat.card G.edgeSet ≤ _
  rw [Nat.card_eq_fintype_card,← G.edgeFinset_card]
  calc
    4*G.edgeFinset.card = (2*G.edgeFinset.card)*2 := by ring
    _ ≤ ∑ i, (paths i).length := count

/-- When two-step returns stay in one copy, a new half-six bridge
would project its final three steps to a directed triangle. -/
theorem HalfBridgeFree.split_list_vertices_six_of_no_comparison_triangle {I V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W] {paths : I → List V} {copies : I → List W}
    (free : HalfBridgeFree (Before paths) 6) (noTriangle : NoDirectedComparisonTriangle paths)
    (project : W → V)
    (steps : ∀ {i x y}, Before copies i x y → Before paths i (project x) (project y))
    (noReturn : ∀ {i j x y z}, Before copies i x y → Before copies j y z → project x = project z → x = z) :
    HalfBridgeFree (Before copies) 6 := by
  intro k size b earlier
  by_cases short : k ≤ 3
  · have five : HalfBridgeFree (Before paths) 5 := fun _ h => free (h.trans (by decide))
    exact (five.split_list_vertices_five_of_no_split_return project (fun {_ _ _} => steps)
      (fun {_ _ _ _ _} => noReturn)) (by omega) b earlier
  have exactSize : k=4 := by omega
  subst k
  let v := project ∘ b.vertex
  have first : Before paths (b.arc 0) (v 0) (v 1) := steps (b.arcStep 0)
  have third : Before paths (b.arc 2) (v 2) (v 3) := steps (b.arcStep 2)
  have fourth : Before paths (b.arc 3) (v 3) (v 4) := steps (b.arcStep 3)
  have last : Before paths (b.arc 4) (v 4) (v 5) := steps (b.arcStep 4)
  have river : Before paths b.river (v 0) (v 5) := steps b.riverStep
  have terminal (i : Fin 5) : v i.castSucc ≠ v (Fin.last 5) := by
    fin_cases i
    · exact listBefore_ne river
    · intro same
      exact no_parallel_list_steps free (by decide) (b.river_ne_arc 0) river (same ▸ first)
    · intro same
      exact noTriangle (same ▸ third : Before paths (b.arc 2) (v 5) (v 3)) fourth last
    · intro same
      exact (by decide : (3:Fin 6) ≠ 5) (b.distinctVertices (noReturn (b.arcStep 3) (b.arcStep 4) same))
    · exact listBefore_ne last
  obtain ⟨j,fit,old,sameRiver,sameArc⟩ :=
    b.project_vertices_preserving_last project (fun {_ _ _} => steps) listBefore_ne terminal
  exact free (by omega) old (by rw [sameArc,sameRiver]; exact earlier)

/-- After opposite pruning, a family with no directed comparison triangle
retains half-six exclusion under both consecutive width splits. -/
theorem listRegularizedPaths_halfFree_six_of_no_comparison_triangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (noTriangle : NoDirectedComparisonTriangle paths)
    (D L : ℕ) :
    HalfBridgeFree (Before (listRegularizedPaths (removeOppositeIntersections paths) D L)) 6 := by
  let kept := removeOppositeIntersections paths
  let copies := splitListVertices kept D
  let pieces := splitListPaths copies L
  let parent : ListBlockIndex copies L → Fin p := Sigma.fst
  have keptSimple (i : Fin p) : (kept i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  have keptFree := removeOppositeIntersections_halfFree simple free
  have keptTriangle : NoDirectedComparisonTriangle kept :=
    noTriangle.of_projection id id (fun {_ _ _} => removeOppositeIntersections_before simple)
  have before {i x y} (step : Before copies i x y) : Before kept i x.fst y.fst :=
    splitListVertices_step (keptSimple i) step
  have unique {a b x y} (diff : a ≠ b) (xa : x ∈ kept a) (xb : x ∈ kept b)
      (ya : y ∈ kept a) (yb : y ∈ kept b) : x=y :=
    removeOppositeIntersections_unique simple free (by decide) diff xa xb ya yb
  have noReturn {i j x y z} (first : Before copies i x y) (last : Before copies j y z)
      (returns : x.fst = z.fst) : x = z := by
    have forward := before first
    have backward : Before kept j y.fst x.fst := returns.symm ▸ before last
    by_cases same : i = j
    · subst j
      exact (lt_asymm forward.2.2 backward.2.2).elim
    · exact (listBefore_ne forward (unique same forward.1 backward.2.1 forward.2.1 backward.1)).elim
  have copiedFree : HalfBridgeFree (Before copies) 6 :=
    keptFree.split_list_vertices_six_of_no_comparison_triangle keptTriangle (·.fst)
      (fun {_ _ _} => before) (fun {_ _ _ _ _} => noReturn)
  have copiedTriangle : NoDirectedComparisonTriangle copies :=
    keptTriangle.of_projection id (·.fst) (fun {_ _ _} => before)
  have copiedSimple (i : Fin p) : (copies i).Nodup := splitListVertices_simple kept D i (keptSimple i)
  have copiedUnique {a b x y} (diff : a ≠ b) (xa : x ∈ copies a) (xb : x ∈ copies b)
      (ya : y ∈ copies a) (yb : y ∈ copies b) : x = y :=
    splitListVertices_unique keptSimple (fun {_ _ _ _} => unique) diff xa xb ya yb
  have parentStep {i x y} (step : Before pieces i x y) : Before copies (parent i) x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex copies L => copies j.fst)
      (copiedSimple i.fst) List.filter_sublist step
  have together {i j q x y} (_same : parent i = parent j) (diff : parent i ≠ parent q)
      (forward : Before copies (parent i) x y) (backward : Before pieces q y x)
      (_left : x ∈ pieces i) (_right : y ∈ pieces j) : i = j := by
    have reverse := parentStep backward
    exact (listBefore_ne forward (copiedUnique diff forward.1 reverse.2.1 forward.2.1 reverse.1)).elim
  have noTwo : NoCrossedTwoStepReturn copies pieces parent := by
    intro i j a c x y z _ _ _ _ _ _ _ reverse first last
    exact copiedTriangle (parentStep first) (parentStep last) reverse
  exact copiedFree.split_list_paths_six_of_no_crossed_two_step parent
    (block_parent_mono (fun i => (copies i).toFinset) L) (fun {_ _ _} => parentStep)
    (fun {_ _ _} => splitListPaths_disjoint) (fun {_ _ _ _ _} => together)
    (fun {_ _} => contiguousBlocks_separated) noTwo

/-- Opposite pruning retains three quarters of the mass when the original
row comparisons have no directed triangle. -/
theorem removeOppositeIntersections_three_quarters_of_no_comparison_triangle
    {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ} {paths : Fin p → List V}
    (two : HalfBridgeFree (Before paths) 2) (simple : ∀ i, (paths i).Nodup)
    (noTriangle : NoDirectedComparisonTriangle paths) :
    3*(∑ i, (paths i).length) ≤ 4*(∑ i, (removeOppositeIntersections paths i).length) := by
  have links := oppositeLinkGraphOfHalfTwo_four_mul_card_edges_le_of_no_comparison_triangle two simple noTriangle
  have loss := removeOppositeIntersections_mass_with_half_two_link_count two simple
  omega

private theorem half_pruned_crop_score_of_three_quarters {M K : ℕ} (positive : 0<M)
    (retain : 3*M≤4*K) (upper : K≤M) :
    ((1/4:ℝ)+1/4)*(M:ℝ)+(M:ℝ)/8≤halfPrunedCropScore M K := by
  have mPos : (0:ℝ)<M := by exact_mod_cast positive
  have enough : 3*(M:ℝ)≤4*(K:ℝ) := by exact_mod_cast retain
  have within : (K:ℝ)≤M := by exact_mod_cast upper
  have fee : 4*(K:ℝ)^2/(31*(M:ℝ))≤4*(K:ℝ)/31 := by
    apply (div_le_iff₀ (show 0<31*(M:ℝ) by positivity)).mpr
    calc
      4*(K:ℝ)^2 = (4*(K:ℝ))*K := by ring
      _ ≤ (4*(K:ℝ))*M := mul_le_mul_of_nonneg_left within (by positivity)
      _ = (4*(K:ℝ)/31)*(31*(M:ℝ)) := by ring
  unfold halfPrunedCropScore
  linarith only [enough,fee,mPos]

/-- A simple half-six-free family with no directed comparison triangle
has a cleaned witness retaining at least one eighth of its mass. Both
original budgets and all four starting-average caps hold. -/
theorem regularization_list_frozen_half_six_of_no_comparison_triangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (noTriangle : NoDirectedComparisonTriangle paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤8*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  let M := ∑ i, (paths i).length
  have two : HalfBridgeFree (Before paths) 2 := fun _ h => free (h.trans (by decide))
  have kept := removeOppositeIntersections_three_quarters_of_no_comparison_triangle two simple noTriangle
  have upper : (∑ i, (removeOppositeIntersections paths i).length)≤M :=
    sum_le_sum (fun i _ => (removeOppositeIntersections_sublist paths i).length_le)
  obtain ⟨v,vFit,q,qFit,rows,rowsSimple,rowsFree,retain,within,degree,length⟩ :=
    regularization_list_half_of_starting_lower_caps_and_mass (a := 1/4) (b := 1/4) (target := (M:ℝ)/8)
      paths simple free (by decide)
      (listRegularizedPaths_halfFree_six_of_no_comparison_triangle paths simple free noTriangle (4*M/n) (4*M/p))
      hn hp dense long (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
      (half_pruned_crop_score_of_three_quarters (hn.trans_le dense) kept upper)
  have retention : M≤8*(∑ i, (rows i).length) := by
    have bound := (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mp retain
    rw [mul_comm] at bound
    exact_mod_cast bound
  refine ⟨v,vFit,q,qFit,rows,rowsSimple,rowsFree,retention,within,?_,?_⟩
  · intro x
    exact ⟨by (convert (degree x).1 using 1; ring),(degree x).2⟩
  · intro i
    exact ⟨by (convert (length i).1 using 1; ring),(length i).2⟩

/-- Distinct nonempty input rows also give a distinct nonempty cleaned
witness under the same half-six and directed triangle hypotheses. -/
theorem regularization_literal_frozen_half_six_of_no_comparison_triangle {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (noTriangle : NoDirectedComparisonTriangle paths)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ rows : Fin q → List (Fin v),
      Function.Injective rows ∧ (∀ i, rows i≠[] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      M≤8*(∑ i, (rows i).length) ∧ (∑ i, (rows i).length)≤M ∧ frozenListCaps n p M rows := by
  let M := ∑ i, (paths i).length
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,rows,oneToOne,rowsValid,full,retention,upper,caps⟩ :=
      regularization_literal_half_full_all_of_low_mass paths distinct valid free (by decide) hn hp dense low
    exact ⟨v,vFit,q,qFit,rows,oneToOne,rowsValid,(full 6).halfFree,retention,upper,caps⟩
  have long : p≤M := calc
    _ = ∑ _ : Fin p, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum (fun i _ => List.length_pos_of_ne_nil (valid i).1)
  obtain ⟨v,vFit,q,qFit,rows,rowsSimple,rowsFree,retention,upper,caps⟩ :=
    regularization_list_frozen_half_six_of_no_comparison_triangle paths (fun i => (valid i).2)
      free noTriangle hn hp dense long
  have mean : 4*p<M := by
    have bound := le_max_right n p
    omega
  obtain ⟨oneToOne,nonempty⟩ := frozen_length_distinct_of_large_mean rowsSimple rowsFree (by decide) hp mean caps
  exact ⟨v,vFit,q,qFit,rows,oneToOne,fun i => ⟨nonempty i,rowsSimple i⟩,rowsFree,retention,upper,caps⟩

end OnlineReachabilityPreservers
