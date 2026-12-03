import OnlineReachabilityPreservers.HalfFiveForcedPieceChoices
import OnlineReachabilityPreservers.RegularBridgeFreePaths

/-!
# Dense limits of forced piece choices

A high-girth family separates two ways to clear the degree-first
split. Requiring every forced occupied piece pair on the untrimmed
support can make the endpoint cover too large. Selecting a fitting
set of pieces first avoids that obstruction on the same family.
-/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- The initial label of each vertex in a degree partition. -/
def initialListVertexCopy {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (paths : I → List V) (D : ℕ) (v : V) : ListVertexBlockIndex paths D :=
  ⟨v, ⟨0, Nat.succ_pos _⟩⟩

theorem initialListVertexCopy_injective {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (paths : I → List V) (D : ℕ) : Function.Injective (initialListVertexCopy paths D) :=
  fun _ _ eq => congrArg Sigma.fst eq

/-- If the input already fits the degree width, every incidence
gets its original vertex's initial label. -/
theorem splitListVertices_eq_map_initial_of_degree_le
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] (paths : I → List V) {D : ℕ}
    (fits : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D) (i : I) :
    splitListVertices paths D i = (paths i).map (initialListVertexCopy paths D) := by
  let marks (j : I) := (paths j).toFinset
  have eq (v : {v // v ∈ paths i}) :
      vertexCopy marks D i ⟨v.val, List.mem_toFinset.mpr v.property⟩ = initialListVertexCopy paths D v := by
    let incident := occurrences marks v.val
    have present : i ∈ incident := mem_occurrences.mpr (List.mem_toFinset.mpr v.property)
    have proper : predecessors incident i ⊂ incident := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
      intro eq
      have precedes : i ∈ predecessors incident i := eq.symm ▸ present
      exact (lt_irrefl i) (mem_filter.mp precedes).2
    have small := (card_lt_card proper).trans_le (fits v.val)
    unfold vertexCopy initialListVertexCopy
    exact congrArg (Sigma.mk v.val) (Fin.ext (Nat.div_eq_of_lt small))
  unfold splitListVertices
  calc
    _ = (paths i).attach.map (fun v => initialListVertexCopy paths D v.val) := by
      apply List.map_congr_left
      intro v _
      exact eq v
    _ = (paths i).map (initialListVertexCopy paths D) := by
      have mapped := congrArg (List.map (initialListVertexCopy paths D)) (List.attach_map_subtype_val (paths i))
      rwa [List.map_map] at mapped

private theorem index_after_injective_map {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A → B) (inj : Function.Injective f) {row : List A} (simple : row.Nodup)
    {x : A} (on : x ∈ row) : (row.map f).idxOf (f x) = row.idxOf x := by
  have inside := List.idxOf_lt_length_of_mem on
  have imageInside : row.idxOf x < (row.map f).length := by simpa only [List.length_map] using inside
  have rank := (simple.map inj).idxOf_getElem (i := row.idxOf x) imageInside
  rw [List.getElem_map, List.getElem_idxOf inside] at rank
  exact rank


theorem index_initial_degree_copy_of_degree_le
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] (paths : I → List V) {D : ℕ}
    (fits : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D)
    {i : I} {v : V} (simple : (paths i).Nodup) (on : v ∈ paths i) :
    (splitListVertices paths D i).idxOf (initialListVertexCopy paths D v) = (paths i).idxOf v := by
  rw [splitListVertices_eq_map_initial_of_degree_le paths fits]
  exact index_after_injective_map _ (initialListVertexCopy_injective paths D) simple on

theorem initial_degree_copy_mem_of_degree_le
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] (paths : I → List V) {D : ℕ}
    (fits : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card ≤ D)
    {i : I} {v : V} (on : v ∈ paths i) :
    initialListVertexCopy paths D v ∈ splitListVertices paths D i := by
  rw [splitListVertices_eq_map_initial_of_degree_le paths fits]
  exact List.mem_map.mpr ⟨v, on, rfl⟩

namespace SourceAudit

private def commonLabel (i : Fin 51) : Fin 77 := ⟨i.val, by have h := i.isLt; omega⟩

private def earlyForcedRow : List (Fin 77) := (List.finRange 51).map commonLabel
private def beforeForcedRow : List (Fin 77) :=
  (List.finRange 14).map fun i => ⟨51+i.val, by have h := i.isLt; omega⟩

/-- The first shared label reaches the second piece of the later row.
The other fifty shared labels remain in its first piece. -/
def denseForcedPieceTemplate : Fin 8 → List (Fin 77) :=
  ![earlyForcedRow, beforeForcedRow ++ earlyForcedRow.reverse, [65, 66], [67, 68],
    [69, 70], [71, 72], [73, 74], [75, 76]]

private instance {I V : Type*} [DecidableEq V] (paths : I → List V) (i : I) (u v : V) :
    Decidable (Before paths i u v) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 30000 in
theorem denseForcedPieceTemplate_data :
    (∑ i, (denseForcedPieceTemplate i).length) = 128 ∧
    (∀ i, (denseForcedPieceTemplate i).Nodup ∧ 2 ≤ (denseForcedPieceTemplate i).length) ∧
    Function.Injective denseForcedPieceTemplate ∧
    (∀ v, (occurrences (fun i => (denseForcedPieceTemplate i).toFinset) v).card ≤ 2) := by
  decide +kernel

set_option maxRecDepth 30000 in
theorem denseForcedPieceTemplate_common (i : Fin 51) :
    commonLabel i ∈ denseForcedPieceTemplate 0 ∧ commonLabel i ∈ denseForcedPieceTemplate 1 ∧
    (denseForcedPieceTemplate 0).idxOf (commonLabel i) = i.val ∧
    (denseForcedPieceTemplate 1).idxOf (commonLabel i) = 64-i.val := by
  revert i
  decide +kernel

set_option maxRecDepth 30000 in
theorem denseForcedPieceTemplate_shared_labels (v : Fin 77)
    (first : v ∈ denseForcedPieceTemplate 0) (last : v ∈ denseForcedPieceTemplate 1) :
    v.val < 51 := by
  revert v
  decide +kernel

set_option maxRecDepth 30000 in
private theorem sharedRows (i j : Fin 8) (v : Fin 77) (ne : i ≠ j)
    (first : v ∈ denseForcedPieceTemplate i) (second : v ∈ denseForcedPieceTemplate j) :
    (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) := by
  revert i j v
  decide +kernel

set_option maxRecDepth 30000 in
private theorem no_parallel_dense_forced_rows (x y : Fin 77) :
    ¬(Before denseForcedPieceTemplate 0 x y ∧ Before denseForcedPieceTemplate 1 x y) := by
  revert x y
  decide +kernel

theorem denseForcedPieceTemplate_fullFree (k : ℕ) :
    BridgeFree (Before denseForcedPieceTemplate) k := by
  intro d _
  constructor
  intro b
  have first := b.arcStep 0
  change Before denseForcedPieceTemplate (b.arc 0) (b.vertex 0) (b.vertex 1) at first
  have ⟨river, arc⟩ := sharedRows _ _ _ (b.river_ne_arc 0) b.riverStep.1 first.1
  cases d with
  | zero =>
    rcases river with h | h
    · have hArc := arc.resolve_left (fun eq => b.river_ne_arc 0 (h.trans eq.symm))
      exact no_parallel_dense_forced_rows _ _ ⟨h ▸ b.riverStep, hArc ▸ first⟩
    · have hArc := arc.resolve_right (fun eq => b.river_ne_arc 0 (h.trans eq.symm))
      exact no_parallel_dense_forced_rows _ _ ⟨hArc ▸ first, h ▸ b.riverStep⟩
  | succ d =>
    let last := Fin.last (d+1)
    have lastStep := b.arcStep last
    have atEnd : b.vertex last.succ ∈ denseForcedPieceTemplate b.river := b.riverStep.2.1
    have lastArc := (sharedRows _ _ _ (b.river_ne_arc last) atEnd lastStep.2.1).2
    have same : b.arc 0 = b.arc last := by
      rcases river with h | h
      · exact (arc.resolve_left (fun eq => b.river_ne_arc 0 (h.trans eq.symm))).trans
          (lastArc.resolve_left (fun eq => b.river_ne_arc last (h.trans eq.symm))).symm
      · exact (arc.resolve_right (fun eq => b.river_ne_arc 0 (h.trans eq.symm))).trans
          (lastArc.resolve_right (fun eq => b.river_ne_arc last (h.trans eq.symm))).symm
    have impossible := congrArg Fin.val (b.distinctArcs same)
    change 0 = d+1 at impossible
    omega


private theorem exists_width77_support_embedding (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ supports : Fin n → List (Fin n),
      (∀ v, (occurrences (fun j => (supports j).toFinset) v).card = 77) ∧
      ((2*k+4: ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth ∧
      ∃ embed : Fin n → Fin 77 ↪ Fin n, ∀ g v, embed g v ∈ supports g := by
  obtain ⟨n, positive, _, supports, _, valid, _, length, degree, girth⟩ :=
    exists_regular_fullFree_path_family_with_incidence_girth 77 k (by decide)
  let embed (g : Fin n) : Fin 77 ↪ Fin n :=
    ⟨fun v => (supports g).get (Fin.cast (length g).symm v), fun _ _ equal =>
      (Fin.cast_injective (length g).symm) ((valid g).2.get_inj_iff.mp equal)⟩
  exact ⟨n, positive, supports, degree, girth, embed, fun _ _ => List.get_mem _ _⟩

private theorem denseForcedDegree_bound
    {n : ℕ} (supports : Fin n → List (Fin n)) (embed : Fin n → Fin 77 ↪ Fin n)
    (covered : ∀ g v, embed g v ∈ supports g)
    (degree : ∀ v, (occurrences (fun j => (supports j).toFinset) v).card = 77)
    (v : Fin n) :
    (occurrences (fun i => (supportTemplateRows denseForcedPieceTemplate embed i).toFinset) v).card ≤ 154 := by
  classical
  let paths := supportTemplateRows denseForcedPieceTemplate embed
  let marks (i : Fin (n * 8)) := (paths i).toFinset
  let counts (g : Fin n) := (univ.filter fun j : Fin 8 => v ∈ (denseForcedPieceTemplate j).map (embed g)).card
  have pieces : (occurrences marks v).card = ∑ g, counts g := by
    rw [show occurrences marks v = univ.filter (fun i => v ∈ paths i) by
      ext i; simp [marks, mem_occurrences]]
    simp only [card_filter]
    rw [show (∑ i, if v ∈ paths i then 1 else 0) =
      ∑ x : Fin n × Fin 8, if v ∈ paths (finProdFinEquiv x) then 1 else 0 from
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun i => by rw [Equiv.apply_symm_apply])]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro g _
    simp only [counts, card_filter, paths, supportTemplateRows, Equiv.symm_apply_apply]
  have localBound (g : Fin n) : counts g ≤ if v ∈ supports g then 2 else 0 := by
    by_cases on : v ∈ supports g
    · rw [ite_eq_left on]
      by_cases live : (univ.filter fun j : Fin 8 => v ∈ (denseForcedPieceTemplate j).map (embed g)).Nonempty
      · obtain ⟨j, hj⟩ := live
        obtain ⟨u, _, eq⟩ := List.mem_map.mp (mem_filter.mp hj).2
        have same : (univ.filter fun j : Fin 8 => v ∈ (denseForcedPieceTemplate j).map (embed g)) =
            occurrences (fun i => (denseForcedPieceTemplate i).toFinset) u := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_occurrences, List.mem_toFinset]
          rw [← eq]
          constructor
          · intro atMapped
            obtain ⟨x, hx, eqv⟩ := List.mem_map.mp atMapped
            exact (embed g).injective eqv ▸ hx
          · intro atLocal
            exact List.mem_map.mpr ⟨_, atLocal, rfl⟩
        exact (congrArg Finset.card same).trans_le (denseForcedPieceTemplate_data.2.2.2 u)
      · have empty := not_nonempty_iff_eq_empty.mp live
        simp only [counts, empty, card_empty, zero_le]
    · rw [ite_eq_right on]
      apply Nat.le_of_eq
      apply card_eq_zero.mpr
      ext j
      simp only [mem_filter, mem_univ, notMem_empty, iff_false, true_and]
      intro found
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp found
      exact on (covered g u)
  calc
    _ = ∑ g, counts g := pieces
    _ ≤ ∑ g, if v ∈ supports g then 2 else 0 := sum_le_sum (fun g _ => localBound g)
    _ = 154 := by
      rw [← sum_filter]
      have eq : (univ.filter fun g => v ∈ supports g) =
          occurrences (fun i => (supports i).toFinset) v := by
        ext g
        simp [mem_occurrences]
      rw [eq]
      simp [degree]


end SourceAudit
end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex

private abbrev ownerRow {n : ℕ} (g : Fin n) (j : Fin 8) : Fin (n * 8) := finProdFinEquiv (g, j)

private theorem ownerRow_earlier {n : ℕ} (g : Fin n) : ownerRow g 0 < ownerRow g 1 := by
  change 0+8*g.val < 1+8*g.val
  omega

private theorem denseForcedRows_simple {n : ℕ} (embed : Fin n → Fin 77 ↪ Fin n)
    (i : Fin (n * 8)) : (supportTemplateRows denseForcedPieceTemplate embed i).Nodup :=
  (denseForcedPieceTemplate_data.2.1 (finProdFinEquiv.symm i).2).1.map
    (embed (finProdFinEquiv.symm i).1).injective

theorem denseForcedPiece_cells
    {n : ℕ} (embed : Fin n → Fin 77 ↪ Fin n)
    (fits : ∀ v, (occurrences (fun i => (supportTemplateRows denseForcedPieceTemplate embed i).toFinset) v).card ≤ 512)
    (g : Fin n) (i : Fin 51) :
    let paths := supportTemplateRows denseForcedPieceTemplate embed
    let all := pieceIncidences (listRegularizedPaths paths 512 64) univ
    let v := initialListVertexCopy paths 512 (embed g (commonLabel i))
    v ∈ sharedDegreeCopies all (ownerRow g 0) (ownerRow g 1) ∧
    degreeFirstPairCell paths 512 64 (ownerRow g 0) (ownerRow g 1) v =
      if i = 0 then (0, 1) else (0, 0) := by
  let paths := supportTemplateRows denseForcedPieceTemplate embed
  let copies := splitListVertices paths 512
  let vertex := embed g (commonLabel i)
  let v := initialListVertexCopy paths 512 vertex
  have rowEq (j : Fin 8) : paths (ownerRow g j) = (denseForcedPieceTemplate j).map (embed g) := by
    simp only [paths, supportTemplateRows, ownerRow, Equiv.symm_apply_apply]
  obtain ⟨onEarly, onLate, rankEarly, rankLate⟩ := denseForcedPieceTemplate_common i
  have realMem {j : Fin 8} (on : commonLabel i ∈ denseForcedPieceTemplate j) :
      vertex ∈ paths (ownerRow g j) := by
    rw [rowEq]
    exact List.mem_map.mpr ⟨_, on, rfl⟩
  have inSplit {j : Fin 8} (on : commonLabel i ∈ denseForcedPieceTemplate j) :
      ∃ piece, piece.fst = ownerRow g j ∧ v ∈ listRegularizedPaths paths 512 64 piece := by
    have belongs : v ∈ copies (ownerRow g j) :=
      initial_degree_copy_mem_of_degree_le paths fits (realMem on)
    exact list_mem_has_path_block (splitListVertices_simple paths 512 _ (denseForcedRows_simple embed _)) belongs 64
  have rank {j : Fin 8} (on : commonLabel i ∈ denseForcedPieceTemplate j) :
      (copies (ownerRow g j)).idxOf v = (denseForcedPieceTemplate j).idxOf (commonLabel i) := by
    calc
      _ = (paths (ownerRow g j)).idxOf vertex :=
        index_initial_degree_copy_of_degree_le paths fits (denseForcedRows_simple embed _) (realMem on)
      _ = _ := by
        rw [rowEq]
        exact index_after_injective_map _ (embed g).injective (denseForcedPieceTemplate_data.2.1 j).1 on
  obtain ⟨early, ea, atEarly⟩ := inSplit onEarly
  obtain ⟨late, la, atLate⟩ := inSplit onLate
  refine ⟨mem_sharedDegreeCopies.mpr
    ⟨⟨early, ea, mem_pieceIncidences.mpr ⟨mem_univ _, atEarly⟩⟩,
      ⟨late, la, mem_pieceIncidences.mpr ⟨mem_univ _, atLate⟩⟩⟩, ?_⟩
  change ((copies (ownerRow g 0)).idxOf v/64, (copies (ownerRow g 1)).idxOf v/64) = _
  rw [rank onEarly, rank onLate, rankEarly, rankLate]
  by_cases zero : i = 0
  · subst i
    decide
  · rw [ite_eq_right zero]
    have positive : 0 < i.val :=
      Nat.pos_of_ne_zero (fun eq => zero (Fin.ext eq))
    have small := i.isLt
    have first : i.val/64 = 0 := Nat.div_eq_of_lt (by omega)
    have last : (64-i.val)/64 = 0 := Nat.div_eq_of_lt (by omega)
    rw [first, last]

theorem denseForcedPiece_first_forced
    {n : ℕ} (embed : Fin n → Fin 77 ↪ Fin n)
    (fits : ∀ v, (occurrences (fun i => (supportTemplateRows denseForcedPieceTemplate embed i).toFinset) v).card ≤ 512)
    (g : Fin n) :
    let paths := supportTemplateRows denseForcedPieceTemplate embed
    let all := pieceIncidences (listRegularizedPaths paths 512 64) univ
    (0, 1) ∈ forcedDegreeFirstPieceCells all (ownerRow g 0) (ownerRow g 1) := by
  classical
  let paths := supportTemplateRows denseForcedPieceTemplate embed
  let copies := splitListVertices paths 512
  let all := pieceIncidences (listRegularizedPaths paths 512 64) univ
  let cell := degreeFirstPairCell paths 512 64 (ownerRow g 0) (ownerRow g 1)
  obtain ⟨common, eq⟩ := denseForcedPiece_cells embed fits g 0
  have first : (0, 1) ∈ (sharedDegreeCopies all (ownerRow g 0) (ownerRow g 1)).image cell := by
    have on := mem_image_of_mem cell common
    have value : cell (initialListVertexCopy paths 512 (embed g (commonLabel 0))) = (0, 1) := by
      simpa only [ite_true] using eq
    exact value ▸ on
  apply mem_filter.mpr
  refine ⟨first, ?_⟩
  rintro ⟨u, on, earlier, _⟩
  obtain ⟨x, shared, rfl⟩ := mem_image.mp on
  obtain ⟨_, ⟨j, jb, inSupport⟩⟩ := mem_sharedDegreeCopies.mp shared
  have inLater : x ∈ copies (ownerRow g 1) := jb ▸
    (mem_localPathBlock.mp (mem_pieceIncidences.mp inSupport).2).1
  have bound := List.idxOf_lt_length_of_mem inLater
  have lateLength : (copies (ownerRow g 1)).length = 65 := by
    rw [splitListVertices_length]
    simp only [paths, supportTemplateRows, ownerRow, Equiv.symm_apply_apply, List.length_map]
    decide +kernel
  rw [lateLength] at bound
  have second : (cell x).2 ≤ 1 := by
    change (copies (ownerRow g 1)).idxOf x/64 ≤ 1
    omega
  have compare := Prod.Lex.toLex_lt_toLex.mp earlier
  change (cell x).1 < 0 ∨ (cell x).1 = 0 ∧ 1 < (cell x).2 at compare
  omega

end OnlineReachabilityPreservers.SourceAudit

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex

/-- Every supported selection on this full split support spends fifty
deletions per owner on the heavy cell opposite the forced first cell. -/
theorem denseForcedPiece_cover_lower_bound
    {n : ℕ} (embed : Fin n → Fin 77 ↪ Fin n)
    (fits : ∀ v, (occurrences (fun i => (supportTemplateRows denseForcedPieceTemplate embed i).toFinset) v).card ≤ 512) :
    let paths := supportTemplateRows denseForcedPieceTemplate embed
    let all := pieceIncidences (listRegularizedPaths paths 512 64) univ
    ∀ (selected : Fin (n * 8) → Fin (n * 8) → Finset (ℕ × ℕ))
      (cover : Finset (ListBlockIndex (splitListVertices paths 512) 64 × ListVertexBlockIndex paths 512)),
      (∀ a b, a < b → forcedDegreeFirstPieceCells all a b ⊆ selected a b ∧ PiecePairMatching (selected a b)) →
      (∀ ⦃a b⦄, SelectedDegreeFirstConflict all selected a b → a ∈ cover ∨ b ∈ cover) →
      50 * n ≤ cover.card := by
  classical
  let paths := supportTemplateRows denseForcedPieceTemplate embed
  let copies := splitListVertices paths 512
  let all := pieceIncidences (listRegularizedPaths paths 512 64) univ
  let C := ListBlockIndex copies 64 × ListVertexBlockIndex paths 512
  let quota := Fin n × Fin 50
  let owner (c : C) : Fin n := (finProdFinEquiv.symm c.1.fst).1
  dsimp only
  intro selected cover allowed hits
  have existsEnd (point : quota) :
      ∃ c ∈ cover, owner c = point.1 ∧ c.2.fst = embed point.1 (commonLabel point.2.succ) := by
    let g := point.1
    let v := initialListVertexCopy paths 512 (embed g (commonLabel point.2.succ))
    have earlier := ownerRow_earlier g
    obtain ⟨shared, cell⟩ := denseForcedPiece_cells embed fits g point.2.succ
    have cellEq : degreeFirstPairCell paths 512 64 (ownerRow g 0) (ownerRow g 1) v = (0, 0) := by
      simpa only [ite_eq_right (Fin.succ_ne_zero point.2)] using cell
    have fit := allowed _ _ earlier
    have forced := fit.1 (denseForcedPiece_first_forced embed fits g)
    have rejected : (0, 0) ∉ selected (ownerRow g 0) (ownerRow g 1) :=
      fun retained => (by decide : (1 : ℕ) ≠ 0) ((fit.2 forced retained).mp rfl)
    obtain ⟨⟨a, ha, aOn⟩, ⟨b, hb, bOn⟩⟩ := mem_sharedDegreeCopies.mp shared
    have step : OppositeUnmatchedPieceCopy all selected (a, v) (b, v) := by
      refine ⟨aOn, bOn, ha.symm ▸ hb.symm ▸ earlier, rfl, ?_⟩
      change degreeFirstPairCell paths 512 64 a.fst b.fst v ∉ selected a.fst b.fst
      rw [ha, hb, cellEq]
      exact rejected
    have ownerA : owner (a, v) = g := by simp only [owner, ha, ownerRow, Equiv.symm_apply_apply]
    have ownerB : owner (b, v) = g := by simp only [owner, hb, ownerRow, Equiv.symm_apply_apply]
    rcases hits (Or.inr step) with hit | hit
    · exact ⟨(a, v), hit, ownerA, rfl⟩
    · exact ⟨(b, v), hit, ownerB, rfl⟩
  choose endpoint inside own named using existsEnd
  let charge (point : quota) : cover := ⟨endpoint point, inside point⟩
  have injective : Function.Injective charge := by
    rintro ⟨a, i⟩ ⟨b, j⟩ equal
    have same := congrArg Subtype.val equal
    have eqOwner := congrArg owner same
    change owner (endpoint (a, i)) = owner (endpoint (b, j)) at eqOwner
    rw [own, own] at eqOwner
    change a = b at eqOwner
    subst b
    have sameLabel := congrArg (fun c : C => c.2.fst) same
    rw [named, named] at sameLabel
    change embed a (commonLabel i.succ) = embed a (commonLabel j.succ) at sameLabel
    have eqLabel := congrArg Fin.val ((embed a).injective sameLabel)
    have value : i.val+1 = j.val+1 := eqLabel
    exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel value))
  have count := Fintype.card_le_of_injective charge injective
  simpa only [quota, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.mul_comm] using count

end OnlineReachabilityPreservers.SourceAudit


namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex

private theorem firstLocalPiece_length {V : Type*} [LinearOrder V]
    (row : List V) (simple : row.Nodup) {width : ℕ} (positive : 0 < width) :
    (localPathBlock row width 0).length = min width row.length := by
  have same : (localPathBlock row width 0).toFinset = (row.take width).toFinset := by
    ext v
    simp only [List.mem_toFinset, mem_localPathBlock]
    by_cases belongs : v ∈ row
    · rw [List.mem_take_iff_idxOf_lt belongs]
      simpa only [belongs, true_and] using (Nat.div_eq_zero_iff_lt (x := row.idxOf v) positive)
    · simp only [belongs, false_and, false_iff]
      exact fun on => belongs (List.take_sublist _ _ |>.subset on)
  have pieceSimple : (localPathBlock row width 0).Nodup := List.filter_sublist.nodup simple
  rw [← List.toFinset_card_of_nodup pieceSimple, same,
    List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup simple), List.length_take]

/-- On this family, keeping the initial piece of every row retains all but
one incidence per owner and gives a support with no live conflicts. -/
theorem denseForcedPiece_fitting_support
    {n : ℕ} (embed : Fin n → Fin 77 ↪ Fin n)
    (fits : ∀ v, (occurrences (fun i => (supportTemplateRows denseForcedPieceTemplate embed i).toFinset) v).card ≤ 512) :
    let paths := supportTemplateRows denseForcedPieceTemplate embed
    let raw := listRegularizedPaths paths 512 64
    ∃ rows : Finset (ListBlockIndex (splitListVertices paths 512) 64),
      rows.card = n * 8 ∧ (pieceIncidences raw rows).card = n * 127 ∧
      (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths 512 64 (pieceIncidences raw rows) a b) := by
  classical
  let paths := supportTemplateRows denseForcedPieceTemplate embed
  let copies := splitListVertices paths 512
  let raw := listRegularizedPaths paths 512 64
  let first (i : Fin (n * 8)) : ListBlockIndex copies 64 := ⟨i, ⟨0, Nat.succ_pos _⟩⟩
  have inj : Function.Injective first := fun _ _ eq => congrArg Sigma.fst eq
  let rows := univ.image first
  have card : rows.card = n * 8 := by simp [rows, card_image_of_injective _ inj]
  have length (i : Fin (n * 8)) : (raw (first i)).length = min 64 (paths i).length := by
    change (localPathBlock (copies i) 64 0).length = _
    rw [firstLocalPiece_length _ (splitListVertices_simple paths 512 i (denseForcedRows_simple embed i))
      (by decide), splitListVertices_length]
  have localSum : (∑ i : Fin 8, min 64 (denseForcedPieceTemplate i).length) = 127 := by
    decide +kernel
  have mass : (pieceIncidences raw rows).card = n * 127 := by
    rw [pieceIncidences_card (listRegularizedPaths_simple paths (denseForcedRows_simple embed) 512 64)]
    change (∑ i ∈ univ.image first, (raw i).length) = _
    rw [sum_image (fun _ _ _ _ eq => inj eq)]
    simp only [length]
    rw [show (∑ i : Fin (n * 8), min 64 (paths i).length) =
      ∑ x : Fin n × Fin 8, min 64 (paths (finProdFinEquiv x)).length from
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun i => by rw [Equiv.apply_symm_apply])]
    simp only [Fintype.sum_prod_type, paths, supportTemplateRows, Equiv.symm_apply_apply, List.length_map,
      localSum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  refine ⟨rows, card, mass, ?_⟩
  have uniquePiece {j k : ListBlockIndex copies 64} (hj : j ∈ rows) (hk : k ∈ rows)
      (same : j.fst = k.fst) : j = k := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    obtain ⟨l, _, rfl⟩ := mem_image.mp hk
    exact congrArg first same
  have initial {j : ListBlockIndex copies 64} {v : ListVertexBlockIndex paths 512}
      (on : (j, v) ∈ pieceIncidences raw rows) : v.snd.val = 0 := by
    have parent : v ∈ copies j.fst := (mem_localPathBlock.mp (mem_pieceIncidences.mp on).2).1
    change v ∈ splitListVertices paths 512 j.fst at parent
    rw [splitListVertices_eq_map_initial_of_degree_le paths fits] at parent
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp parent
    rfl
  intro a b edge
  obtain ⟨aOn, bOn, _, x, q, r, qParent, rParent, qOn, rOn, _, _, kind⟩ := edge
  rcases kind with ⟨_, different⟩ | ⟨_, ⟨apart, _⟩ | ⟨apart, _⟩⟩
  · exact different ((initial aOn).trans (initial bOn).symm)
  · exact apart (uniquePiece (mem_pieceIncidences.mp qOn).1 (mem_pieceIncidences.mp aOn).1 qParent)
  · exact apart (uniquePiece (mem_pieceIncidences.mp rOn).1 (mem_pieceIncidences.mp bOn).1 rParent)

end OnlineReachabilityPreservers.SourceAudit

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex

local notation "Before" => BeforeIn

/-- For every prescribed full cutoff (at least five), dense simple
distinct nonempty inputs can exceed the 23/62 budget for the
full-support forced-piece endpoint method. Choosing one piece per
parent first removes the obstruction with only one loss per owner. -/
theorem exists_dense_forced_piece_cover_budget_obstruction (k : ℕ) (large : 5 ≤ k) :
    ∃ n : ℕ, 0 < n ∧ ∃ paths : Fin (n * 8) → List (Fin n),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (Before paths) k ∧
      let M := ∑ i, (paths i).length
      M = n * 128 ∧ 8 * max n (n * 8) < M ∧
      let D := 4*M/n
      let L := 4*M/(n * 8)
      D = 512 ∧ L = 64 ∧
      (∃ rows : Finset (ListBlockIndex (splitListVertices paths D) L),
        rows.card = n * 8 ∧ (pieceIncidences (listRegularizedPaths paths D L) rows).card = n * 127 ∧
        (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L
          (pieceIncidences (listRegularizedPaths paths D L) rows) a b)) ∧
      let all := pieceIncidences (listRegularizedPaths paths D L) univ
      ∀ (selected : Fin (n * 8) → Fin (n * 8) → Finset (ℕ × ℕ))
        (cover : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)),
        (∀ a b, a < b → forcedDegreeFirstPieceCells all a b ⊆ selected a b ∧ PiecePairMatching (selected a b)) →
        (∀ ⦃a b⦄, SelectedDegreeFirstConflict all selected a b → a ∈ cover ∨ b ∈ cover) →
        23 * M < 62 * cover.card := by
  obtain ⟨n, positive, supports, degree, girth, embed, covered⟩ := exists_width77_support_embedding k
  let paths := supportTemplateRows denseForcedPieceTemplate embed
  have mass : (∑ i, (paths i).length) = n * 128 :=
    (supportTemplateRows_total_length denseForcedPieceTemplate embed).trans
      (congrArg (fun k => n*k) denseForcedPieceTemplate_data.1)
  have widthD : 4*(∑ i, (paths i).length)/n = 512 := by
    rw [mass, show 4*(n * 128) = 512*n by ring]
    exact Nat.mul_div_cancel _ positive
  have widthL : 4*(∑ i, (paths i).length)/(n * 8) = 64 := by
    rw [mass, show 4*(n * 128) = 64*(n * 8) by ring]
    exact Nat.mul_div_cancel _ (Nat.mul_pos positive (by decide))
  have dense : 8 * max n (n * 8) < ∑ i, (paths i).length := by rw [mass]; omega
  have degreeFits (v : Fin n) : (occurrences (fun i => (paths i).toFinset) v).card ≤ 512 :=
    (denseForcedDegree_bound supports embed covered degree v).trans (by decide)
  have simple : ∀ i, (denseForcedPieceTemplate i).Nodup := fun i => (denseForcedPieceTemplate_data.2.1 i).1
  have girthEnough : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth :=
    (show ((2*k : ℕ) : ℕ∞) ≤ ((2*k+4: ℕ) : ℕ∞) by exact_mod_cast (by omega : 2*k ≤ 2*k+4)).trans_lt girth
  have free := supportTemplateRows_fullFree denseForcedPieceTemplate embed supports simple
    (denseForcedPieceTemplate_fullFree k) covered girthEnough
  have distinct : Function.Injective paths := by
    intro i j eq
    obtain ⟨⟨g, a⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨h, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [paths, supportTemplateRows, Equiv.symm_apply_apply] at eq
    by_cases same : g = h
    · subst h
      have templateEq := (List.map_injective_iff.mpr (embed g).injective) eq
      have sameRow := denseForcedPieceTemplate_data.2.2.1 templateEq
      subst b
      rfl
    · have length := (denseForcedPieceTemplate_data.2.1 a).2
      let zero : Fin (denseForcedPieceTemplate a).length := ⟨0, by omega⟩
      let one : Fin (denseForcedPieceTemplate a).length := ⟨1, by omega⟩
      let x := (denseForcedPieceTemplate a).get zero
      let y := (denseForcedPieceTemplate a).get one
      have ne : embed g x ≠ embed g y := by
        intro hit
        have index := (simple a).get_inj_iff.mp ((embed g).injective hit)
        have val := congrArg Fin.val index
        change 0 = (1: ℕ) at val
        omega
      have inBoth {z} (on : z ∈ denseForcedPieceTemplate a) :
          embed g z ∈ supports g ∧ embed g z ∈ supports h := by
        have image : embed g z ∈ (denseForcedPieceTemplate a).map (embed g) := List.mem_map.mpr ⟨z, on, rfl⟩
        rw [eq] at image
        obtain ⟨u, _, eqv⟩ := List.mem_map.mp image
        exact ⟨covered g z, eqv ▸ covered h u⟩
      have short : (4: ℕ∞) < (pathIncidenceGraph supports).egirth :=
        (show (4: ℕ∞) ≤ ((2*k+4: ℕ) : ℕ∞) by exact_mod_cast (by omega : 4 ≤ 2*k+4)).trans_lt girth
      have X := inBoth (List.get_mem _ zero)
      have Y := inBoth (List.get_mem _ one)
      exact (ne (pathIncidenceGraph_unique_intersections_of_egirth short same X.1 X.2 Y.1 Y.2)).elim
  have valid (i : Fin (n * 8)) : paths i ≠ [] ∧ (paths i).Nodup := by
    refine ⟨List.length_pos_iff.mp ?_, denseForcedRows_simple embed i⟩
    simpa [paths, supportTemplateRows] using
      (show 0 < (denseForcedPieceTemplate (finProdFinEquiv.symm i).2).length from
        Nat.zero_lt_of_lt (show 1 < _ from (denseForcedPieceTemplate_data.2.1 _).2))
  refine ⟨n, positive, paths, distinct, valid, free, mass, dense, widthD, widthL, ?_, ?_⟩
  · let fitting (D L : ℕ) : Prop :=
      ∃ rows : Finset (ListBlockIndex (splitListVertices paths D) L),
        rows.card = n * 8 ∧ (pieceIncidences (listRegularizedPaths paths D L) rows).card = n * 127 ∧
        (∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict paths D L
          (pieceIncidences (listRegularizedPaths paths D L) rows) a b)
    change fitting _ _
    rw [widthD, widthL]
    exact denseForcedPiece_fitting_support embed degreeFits
  dsimp only
  · let obstruct (D L : ℕ) : Prop :=
      let all := pieceIncidences (listRegularizedPaths paths D L) univ
      ∀ (selected : Fin (n * 8) → Fin (n * 8) → Finset (ℕ × ℕ))
        (cover : Finset (ListBlockIndex (splitListVertices paths D) L × ListVertexBlockIndex paths D)),
        (∀ a b, a < b → forcedDegreeFirstPieceCells all a b ⊆ selected a b ∧ PiecePairMatching (selected a b)) →
        (∀ ⦃a b⦄, SelectedDegreeFirstConflict all selected a b → a ∈ cover ∨ b ∈ cover) →
        23*(∑ i, (paths i).length) < 62 * cover.card
    change obstruct _ _
    rw [widthD, widthL]
    dsimp only [obstruct]
    intro selected cover allowed hits
    have lower := denseForcedPiece_cover_lower_bound embed degreeFits selected cover allowed hits
    omega

end OnlineReachabilityPreservers.SourceAudit
