import OnlineReachabilityPreservers.HalfFiveDegreeCutCleaning
import OnlineReachabilityPreservers.CutConflictMatching
import OnlineReachabilityPreservers.FrozenDistinctCleaning

/-! Freeze both partitions and repair only conflicts inside the retained rectangle. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

theorem fittedBlock_eq {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    {raw : I → List V} {D : ℕ} {v w : ListVertexBlockIndex raw D}
    (labels : v.fst=w.fst) (nums : v.snd.val=w.snd.val) : v=w := by
  rcases v with ⟨a,i⟩
  rcases w with ⟨b,j⟩
  change a=b at labels
  subst b
  obtain rfl := Fin.ext nums
  rfl

/-- The terminal-collision argument works for sublists of consecutive
degree blocks even when those blocks were frozen before choosing the mask. -/
theorem halfFive_of_frozen_degree_blocks {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V]
    (raw : I → List V) (simple : ∀ i, (raw i).Nodup) (D : ℕ)
    (rows : I → List (ListVertexBlockIndex raw D))
    (sub : ∀ i, (rows i).Sublist (splitListVertices raw D i))
    (free : HalfBridgeFree (Before fun i => (rows i).map (·.fst)) 5)
    (safe : ∀ {a b : I} {v w x : ListVertexBlockIndex raw D},
      a < b → v.fst = w.fst → Before rows a x v → Before rows b w x → v = w) :
    HalfBridgeFree (Before rows) 5 := by
  let project (v : ListVertexBlockIndex raw D) := v.fst
  have mappedSimple (i : I) : ((rows i).map project).Nodup := by
    apply List.Sublist.nodup _ (simple i)
    simpa only [project,splitListVertices_project] using (sub i).map project
  have step {i x y} (found : Before rows i x y) :
      Before (fun j => (rows j).map project) i (project x) (project y) :=
    listBefore_map project (mappedSimple i) found
  intro d cutoff bridge earlier
  by_cases short : d ≤ 2
  · have input : HalfBridgeFree (Before fun i => (rows i).map project) 4 :=
      fun _ bound => free (bound.trans (by decide))
    have preserved := input.split_list_vertices_short le_rfl project (fun {_ _ _} => step)
    exact preserved (by omega) bridge earlier
  have size : d = 3 := by omega
  subst d
  obtain ⟨same,riverBefore⟩ :=
    free.project_half_five_terminal_collision project (fun {_ _ _} => step) bridge earlier
  change (bridge.vertex 2).fst = (bridge.vertex 4).fst at same
  have onReturn := (sub _).subset (bridge.arcStep 2).1
  have atRiver := (sub _).subset bridge.riverStep.2.1
  have atSecond := (sub _).subset (bridge.arcStep 1).2.1
  have vNe : bridge.vertex 4 ≠ bridge.vertex 2 := fun eq =>
    (by decide : (4:Fin 5) ≠ 2) (bridge.distinctVertices eq)
  have blocksLE := splitListVertices_block_mono same.symm riverBefore.le atRiver atSecond
  have blocksLT := blocksLE.lt_of_ne (fun eq => vNe (fittedBlock_eq same.symm eq))
  have riverBeforeReturn : bridge.river < bridge.arc 2 := lt_of_not_ge fun closer =>
    blocksLT.not_ge (splitListVertices_block_mono same closer onReturn atRiver)
  exact vNe (safe (earlier.trans riverBeforeReturn) same.symm (bridge.arcStep 3) (bridge.arcStep 2))

/-- Use the already computed vertex block numbers and delete only
the chosen original path-piece incidences. -/
noncomputable def frozenFittedWidthRows {n p : ℕ} (paths : Fin p → List (Fin n)) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (deleted : Finset (ListBlockIndex paths L × Fin n)) (i : B) :
    List (ListVertexBlockIndex (fun j : B => splitListPaths paths L j.val) D) := by
  classical
  exact (splitListVertices (fun j : B => splitListPaths paths L j.val) D i).filter
    (fun v => decide ((i.val,v.fst) ∉ deleted))

theorem frozenFittedWidthRows_project {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {B : Finset (ListBlockIndex paths L)} (deleted : Finset (ListBlockIndex paths L × Fin n)) (i : B) :
    (frozenFittedWidthRows paths D L B deleted i).map (·.fst) =
      erasePieceIncidences (splitListPaths paths L) deleted i.val := by
  classical
  let raw (j : B) := splitListPaths paths L j.val
  let proj (v : ListVertexBlockIndex raw D) := v.fst
  let keep (v : Fin n) := decide ((i.val,v) ∉ deleted)
  unfold frozenFittedWidthRows erasePieceIncidences
  have commute :
      ((splitListVertices raw D i).filter (keep ∘ proj)).map proj =
        ((splitListVertices raw D i).map proj).filter keep := List.filter_map.symm
  calc
    _ = _ := commute
    _ = (raw i).filter keep := congrArg (List.filter keep) (splitListVertices_project raw D i)
    _ = _ := by
      apply List.filter_congr
      intro v _
      by_cases included : (i.val,v) ∈ deleted <;> simp [keep,included]

/-- A joint cover on fixed degree blocks and path pieces suffices,
even when the surviving incidences are reindexed after further erasure. -/
theorem frozenFittedWidthRows_halfFive_of_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (deleted : Finset (ListBlockIndex paths L × Fin n))
    (pathCover : ∀ ⦃a b⦄, OppositeWidthConflict paths (splitListPaths paths L) Sigma.fst a b →
      a∈deleted ∨ b∈deleted)
    (degreeCover : let raw := fun i : B => splitListPaths paths L i.val
      ∀ {i j : B} {v w : ListVertexBlockIndex raw D},
        v ∈ splitListVertices raw D i → w ∈ splitListVertices raw D j →
        v.fst=w.fst → v.snd.val≠w.snd.val →
        LaterReversePartner paths v.fst i.val.fst j.val.fst →
        (i.val,v.fst)∈deleted ∨ (j.val,w.fst)∈deleted) :
    HalfBridgeFree (Before (frozenFittedWidthRows paths D L B deleted)) 5 := by
  let raw := splitListPaths paths L
  let chosen (i : B) := raw i.val
  let rows := frozenFittedWidthRows paths D L B deleted
  have rawSimple (i : ListBlockIndex paths L) : (raw i).Nodup :=
    List.filter_sublist.nodup (simple i.fst)
  have originalStep {i : ListBlockIndex paths L} {x y : Fin n} (step : Before raw i x y) :
      Before paths i.fst x y :=
    listBefore_of_sublist (paths := fun i : ListBlockIndex paths L => paths i.fst)
      (simple i.fst) List.filter_sublist step
  have repaired : HalfBridgeFree (Before (erasePieceIncidences raw deleted)) 5 :=
    eraseOppositeWidthConflicts_halfFree free rawSimple
      (block_parent_mono (fun i => (paths i).toFinset) L)
      (fun {_ _ _} => originalStep) (fun {_ _ _} => splitListPaths_disjoint) deleted
      (fun {_ _} edge => pathCover edge)
  have projectFree : HalfBridgeFree (Before fun i => (rows i).map (·.fst)) 5 := by
    rw [show (fun i => (rows i).map (·.fst)) = fun i : B => erasePieceIncidences raw deleted i.val from
      funext (frozenFittedWidthRows_project deleted)]
    intro d cutoff bridge earlier
    exact repaired cutoff (bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step)) earlier
  have sub (i : B) : (rows i).Sublist (splitListVertices chosen D i) := List.filter_sublist
  have inRaw {i : B} {v : ListVertexBlockIndex chosen D} (on : v ∈ rows i) :
      v ∈ splitListVertices chosen D i ∧ (i.val,v.fst) ∉ deleted := by
    simpa only [rows,frozenFittedWidthRows,List.mem_filter,decide_eq_true_eq] using on
  have projectStep {i : B} {v w : ListVertexBlockIndex chosen D} (step : Before rows i v w) :
      Before paths i.val.fst v.fst w.fst :=
    originalStep (splitListVertices_step (rawSimple i.val)
      (listBefore_of_sublist (splitListVertices_simple chosen D i (rawSimple i.val)) (sub i) step))
  refine halfFive_of_frozen_degree_blocks chosen (fun i => rawSimple i.val) D rows sub projectFree ?_
  intro i j v w x earlier same forward backward
  by_contra different
  have order : i.val.fst ≤ j.val.fst :=
    block_parent_mono (fun i => (paths i).toFinset) L (show i.val≤j.val from earlier.le)
  have bumped : i.val.fst ≠ j.val.fst := fun eq =>
    splitListPaths_disjoint (x := v.fst) (Subtype.val_injective.ne earlier.ne) eq
      (by
        change v.fst ∈ chosen i
        rw [← splitListVertices_project chosen D i]
        exact List.mem_map_of_mem (inRaw forward.2.1).1)
      (by
        change v.fst ∈ chosen j
        rw [same,← splitListVertices_project chosen D j]
        exact List.mem_map_of_mem (inRaw backward.1).1)
  have linked : LaterReversePartner paths v.fst i.val.fst j.val.fst :=
    ⟨order.lt_of_ne bumped,x.fst,projectStep forward,same.symm ▸ projectStep backward⟩
  have differentBlock : v.snd.val≠w.snd.val := fun eq => different (fittedBlock_eq same eq)
  exact (degreeCover (inRaw forward.2.1).1 (inRaw backward.1).1 same differentBlock linked).elim
    (inRaw forward.2.1).2 (inRaw backward.1).2

/-- Two occupied cells of the fitted path pieces conflict when their
original paths are reverse partners at different fixed degree blocks. -/
def FittedDegreeConflict {n p : ℕ} (paths : Fin p → List (Fin n)) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (a b : ListBlockIndex paths L × Fin n) : Prop :=
  let raw (i : B) := splitListPaths paths L i.val
  ∃ (i j : B) (v w : ListVertexBlockIndex raw D),
    a=(i.val,v.fst) ∧ b=(j.val,w.fst) ∧
    v∈splitListVertices raw D i ∧ w∈splitListVertices raw D j ∧
    v.fst=w.fst ∧ v.snd.val≠w.snd.val ∧ LaterReversePartner paths v.fst i.val.fst j.val.fst

/-- The union of the original path-width conflicts and degree conflicts
on the fitted, frozen vertex blocks. -/
def FittedWidthConflict {n p : ℕ} (paths : Fin p → List (Fin n)) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (a b : ListBlockIndex paths L × Fin n) : Prop :=
  OppositeWidthConflict paths (splitListPaths paths L) Sigma.fst a b ∨
    FittedDegreeConflict paths D L B a b

private theorem FittedWidthConflict.endpoints {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {B : Finset (ListBlockIndex paths L)} {a b : ListBlockIndex paths L × Fin n}
    (edge : FittedWidthConflict paths D L B a b) :
    a.2=b.2 ∧ a.2∈splitListPaths paths L a.1 ∧ b.2∈splitListPaths paths L b.1 := by
  rcases edge with cross | ⟨i,j,v,w,rfl,rfl,left,right,same,_,_⟩
  · exact ⟨cross.1,cross.left_mem,cross.right_mem⟩
  · let raw (i : B) := splitListPaths paths L i.val
    refine ⟨same,?_,?_⟩
    · change v.fst ∈ raw i
      rw [← splitListVertices_project raw D i]
      exact List.mem_map_of_mem left
    · change w.fst ∈ raw j
      rw [← splitListVertices_project raw D j]
      exact List.mem_map_of_mem right

private theorem FittedWidthConflict.partner {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {B : Finset (ListBlockIndex paths L)} (simple : ∀ i, (paths i).Nodup)
    {a b : ListBlockIndex paths L × Fin n} (edge : FittedWidthConflict paths D L B a b) :
    LaterReversePartner paths a.2 a.1.fst b.1.fst := by
  rcases edge with cross | ⟨i,j,v,w,rfl,rfl,_,_,_,_,linked⟩
  · exact cross.partner (fun {_ _ _} =>
      listBefore_of_sublist (paths := fun i : ListBlockIndex paths L => paths i.fst) (simple _) List.filter_sublist)
  · exact linked

/-- An arbitrary cropped incidence support can use only the edges with
both ends inside the crop to compute the exact minimum cover cost. -/
theorem fittedWidth_subrelation_cover_and_matching {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (support : Finset (ListBlockIndex paths L × Fin n))
    (edge : (ListBlockIndex paths L × Fin n) → (ListBlockIndex paths L × Fin n) → Prop)
    (subrelation : ∀ ⦃a b⦄, edge a b → FittedWidthConflict paths D L B a b) :
    let raw := splitListPaths paths L
    let outside := pieceIncidences raw univ \ support
    ∃ deleted ⊆ support, ∃ matching,
      deleted.card=matching.card ∧ CutMatching edge support matching ∧
      (∀ ⦃a b⦄, edge a b → a∈deleted ∪ outside ∨ b∈deleted ∪ outside) ∧
      ∀ other, (∀ ⦃a b⦄, edge a b →
        a∈other ∪ outside ∨ b∈other ∪ outside) → deleted.card≤other.card := by
  let raw := splitListPaths paths L
  let outside := pieceIncidences raw univ \ support
  have unique {a b c} (ab : edge a b)
      (ac : edge a c) : b=c := by
    have ab := subrelation ab
    have ac := subrelation ac
    have label := laterReversePartner_unique free (by decide) (ab.partner simple) (ac.partner simple)
    have vertex := ab.endpoints.1.symm.trans ac.endpoints.1
    have piece : b.1=c.1 := by
      by_contra different
      exact splitListPaths_disjoint different label ab.endpoints.2.2 (vertex.symm ▸ ac.endpoints.2.2)
    exact Prod.ext piece vertex
  obtain ⟨deleted,sub,matching,size,hits,matched⟩ := exists_cut_cover_and_matching
    edge (fun a => a.1.fst.val)
    (fun {_ _} e => ((subrelation e).partner simple).1) (fun {_ _ _} => unique) support
  refine ⟨deleted,sub,matching,size,matched,?_,?_⟩
  · intro a b edge
    by_cases left : a∈support
    · by_cases right : b∈support
      · exact (hits a left b right edge).imp (mem_union_left _) (mem_union_left _)
      · exact Or.inr (mem_union_right _ (mem_sdiff.mpr
          ⟨mem_pieceIncidences.mpr ⟨mem_univ _,(subrelation edge).endpoints.2.2⟩,right⟩))
    · exact Or.inl (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_pieceIncidences.mpr ⟨mem_univ _,(subrelation edge).endpoints.2.1⟩,left⟩))
  · intro other covers
    rw [size]
    apply matched.card_le_cover other
    intro a onA b onB edge
    have inside {x} (on : x ∈ support) (hit : x∈other ∪ outside) : x∈other :=
      (mem_union.mp hit).elim id (fun bad => ((mem_sdiff.mp bad).2 on).elim)
    exact (covers edge).imp (inside onA) (inside onB)

/-- An arbitrary cropped incidence support can use only the edges with
both ends inside the crop to compute the exact minimum cover cost. -/
theorem fittedWidth_cover_and_matching {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (support : Finset (ListBlockIndex paths L × Fin n)) :
    let raw := splitListPaths paths L
    let outside := pieceIncidences raw univ \ support
    ∃ deleted ⊆ support, ∃ matching,
      deleted.card=matching.card ∧ CutMatching (FittedWidthConflict paths D L B) support matching ∧
      (∀ ⦃a b⦄, FittedWidthConflict paths D L B a b → a∈deleted ∪ outside ∨ b∈deleted ∪ outside) ∧
      ∀ other, (∀ ⦃a b⦄, FittedWidthConflict paths D L B a b →
        a∈other ∪ outside ∨ b∈other ∪ outside) → deleted.card≤other.card :=
  fittedWidth_subrelation_cover_and_matching paths simple free D L B support _
    (fun {_ _} edge => edge)

/-- Taking a cover on the retained rectangle is sufficient for local
half-five safety on the same fixed copies. -/
theorem frozenFittedWidths_halfFive_of_graph_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (deleted : Finset (ListBlockIndex paths L × Fin n))
    (cover : ∀ ⦃a b⦄, FittedWidthConflict paths D L B a b → a∈deleted ∨ b∈deleted) :
    HalfBridgeFree (Before (frozenFittedWidthRows paths D L B deleted)) 5 := by
  refine frozenFittedWidthRows_halfFive_of_cover paths simple free D L B deleted
    (fun {_ _} edge => cover (Or.inl edge)) ?_
  dsimp only
  intro i j v w left right same different linked
  exact cover (Or.inr ⟨i,j,v,w,rfl,rfl,left,right,same,different,linked⟩)

/-- The occupied original cells naming incidences at the chosen copies. -/
noncomputable def fittedWidthSupport {n p : ℕ} (paths : Fin p → List (Fin n)) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L))
    (A : Finset (ListVertexBlockIndex (fun j : B => splitListPaths paths L j.val) D)) :
    Finset (ListBlockIndex paths L × Fin n) := by
  classical
  let copies := splitListVertices (fun j : B => splitListPaths paths L j.val) D
  exact ((pieceIncidences copies univ).filter fun cell => cell.2∈A).image
    (fun cell => (cell.1.val,cell.2.fst))

/-- A cropped pair of original-width supports whose matching charge
leaves enough mass after peeling. -/
def FittedWidthCleaningCertificateFor {n p : ℕ} (paths : Fin p → List (Fin n))
    (retention : ℕ)
    (edge : ∀ (_D L : ℕ), Finset (ListBlockIndex paths L) → Finset (ListBlockIndex paths L × Fin n) →
      (ListBlockIndex paths L × Fin n) → (ListBlockIndex paths L × Fin n) → Prop) : Prop :=
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  ∃ (B : Finset (ListBlockIndex paths L))
    (A : Finset (ListVertexBlockIndex (fun j : B => splitListPaths paths L j.val) D)),
    let support := fittedWidthSupport paths D L B A
    B.card≤p ∧ A.card≤n ∧
    ∀ matching, CutMatching (edge D L B support) support matching →
      (M:ℝ)/retention ≤ (support.card:ℝ)-matching.card
        -(M:ℝ)/(4*(n:ℝ))*A.card-(M:ℝ)/(4*(p:ℝ))*B.card

/-- The certificate charging every crossed reverse comparison. -/
def FittedWidthCleaningCertificate {n p : ℕ} (paths : Fin p → List (Fin n))
    (retention : ℕ) : Prop :=
  FittedWidthCleaningCertificateFor paths retention (fun D L B _ => FittedWidthConflict paths D L B)

set_option maxHeartbeats 3000000 in
/-- Fit both supports, then use any safe deletion mask on their occupied cells.
Peeling pays only for the actual selected vertex copies and path pieces. -/
theorem regularization_list_frozen_half_five_of_fitted_width_mask {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) (positive : 0<retention)
    (certificate : let M := ∑ i, (paths i).length
      let D := 4*M/n
      let L := 4*M/p
      ∃ (B : Finset (ListBlockIndex paths L))
        (A : Finset (ListVertexBlockIndex (fun j : B => splitListPaths paths L j.val) D))
        (deleted : Finset (ListBlockIndex paths L × Fin n)),
        let support := fittedWidthSupport paths D L B A
        let outside := pieceIncidences (splitListPaths paths L) univ \ support
        B.card≤p ∧ A.card≤n ∧ deleted⊆support ∧
        HalfBridgeFree (Before (frozenFittedWidthRows paths D L B (deleted ∪ outside))) 5 ∧
        (M:ℝ)/retention ≤ (support.card:ℝ)-deleted.card
          -(M:ℝ)/(4*(n:ℝ))*A.card-(M:ℝ)/(4*(p:ℝ))*B.card) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  obtain ⟨B,A,deleted,pathsFit,verticesFit,inside,allowed,enough⟩ := certificate
  let raw := splitListPaths paths L
  let chosen (i : B) := raw i.val
  let V := ListVertexBlockIndex chosen D
  let copies := splitListVertices chosen D
  let support := fittedWidthSupport paths D L B A
  let outside := pieceIncidences raw univ \ support
  let rows := frozenFittedWidthRows paths D L B (deleted ∪ outside)
  let cells := pieceIncidences rows univ
  let project (cell : B × V) : ListBlockIndex paths L × Fin n := (cell.1.val,cell.2.fst)
  have rawSimple (i) : (raw i).Nodup := List.filter_sublist.nodup (simple i.fst)
  have copiesSimple (i : B) : (copies i).Nodup := splitListVertices_simple chosen D i (rawSimple i.val)
  have rowSub (i : B) : (rows i).Sublist (copies i) := List.filter_sublist
  have rowSimple (i : B) : (rows i).Nodup := (rowSub i).nodup (copiesSimple i)
  have cellCopy {i : B} {v : V} (on : v ∈ copies i) : v.fst ∈ raw i.val := by
    change v.fst ∈ chosen i
    rw [← splitListVertices_project chosen D i]
    exact List.mem_map_of_mem on
  have injective : Set.InjOn project (pieceIncidences copies univ) := by
    rintro ⟨i,v⟩ onI ⟨j,w⟩ onJ eq
    have eqI : i=j := Subtype.ext (congrArg Prod.fst eq)
    subst j
    have projectedSimple : ((copies i).map (·.fst)).Nodup := by
      change (((splitListVertices chosen D i)).map (·.fst)).Nodup
      rw [splitListVertices_project]
      exact rawSimple i.val
    exact Prod.ext rfl (List.inj_on_of_nodup_map projectedSimple
      (mem_pieceIncidences.mp onI).2 (mem_pieceIncidences.mp onJ).2 (congrArg Prod.snd eq))
  have supportEq : support=((pieceIncidences copies univ).filter fun cell => cell.2∈A).image project :=
    rfl
  have rowMem {i : B} {v : V} : v∈rows i ↔ v∈copies i ∧ project (i,v)∉deleted ∪ outside := by
    simp only [rows,frozenFittedWidthRows,List.mem_filter,decide_eq_true_eq]
    rfl
  have survivors : cells.image project=support \ deleted := by
    ext x
    constructor
    · intro member
      obtain ⟨⟨i,v⟩,inCells,rfl⟩ := mem_image.mp member
      obtain ⟨inCopy,notDeleted⟩ := rowMem.mp (mem_pieceIncidences.mp inCells).2
      have inAll : (i.val,v.fst)∈pieceIncidences raw univ :=
        mem_pieceIncidences.mpr ⟨mem_univ _,cellCopy inCopy⟩
      refine mem_sdiff.mpr ⟨?_,fun h => notDeleted (mem_union_left _ h)⟩
      by_contra excluded
      exact notDeleted (mem_union_right _ (mem_sdiff.mpr ⟨inAll,excluded⟩))
    · intro member
      obtain ⟨inSupport,notDeleted⟩ := mem_sdiff.mp member
      rw [supportEq] at inSupport
      obtain ⟨⟨i,v⟩,inCrop,rfl⟩ := mem_image.mp inSupport
      have on : v∈copies i := (mem_pieceIncidences.mp (mem_filter.mp inCrop).1).2
      exact mem_image.mpr ⟨(i,v),mem_pieceIncidences.mpr ⟨mem_univ _,rowMem.mpr
        ⟨on,fun h => (mem_union.mp h).elim notDeleted (fun out => (mem_sdiff.mp out).2
          (mem_sdiff.mp member).1)⟩⟩,rfl⟩
  have rowInA {i : B} {v : V} (on : v∈rows i) : v∈A := by
    have cellOn : (i,v)∈cells := mem_pieceIncidences.mpr ⟨mem_univ _,on⟩
    have imageOn : project (i,v)∈support \ deleted := survivors ▸ mem_image_of_mem _ cellOn
    have inSupport := (mem_sdiff.mp imageOn).1
    rw [supportEq] at inSupport
    obtain ⟨cell,inCrop,eq⟩ := mem_image.mp inSupport
    obtain ⟨inRaw,vertex⟩ := mem_filter.mp inCrop
    have original : (i,v)∈pieceIncidences copies univ :=
      mem_pieceIncidences.mpr ⟨mem_univ _,(rowMem.mp on).1⟩
    have same : cell=(i,v) := injective inRaw original eq
    simpa only [same] using vertex
  have massExact : (∑ i, (rows i).length)+deleted.card=support.card := by
    have inj : Set.InjOn project cells := injective.mono
      (fun _ cellOn => mem_pieceIncidences.mpr ⟨mem_univ _,(rowMem.mp (mem_pieceIncidences.mp cellOn).2).1⟩)
    have counted := card_image_of_injOn inj
    rw [survivors] at counted
    rw [← pieceIncidences_card rowSimple univ]
    change cells.card+deleted.card=support.card
    rw [← counted]
    exact card_sdiff_add_card_eq_card inside
  have capsLength (i : B) : (rows i).length≤L :=
    (rowSub i).length_le.trans ((splitListVertices_length chosen D i).le.trans
      (localPathBlock_length _ (simple i.val.fst) (four_average_width hp long).1 _))
  have capsDegree (v : V) : (occurrences (fun i => (rows i).toFinset) v).card≤D := by
    have rawCaps : (occurrences (fun i => (copies i).toFinset) v).card≤D := by
      rw [show (fun i => (copies i).toFinset)=splitVertices (fun i => (chosen i).toFinset) D from
        funext (splitListVertices_toFinset chosen D)]
      exact splitVertices_degree _ (four_average_width hn dense).1 v
    exact (card_le_card (fun i on => mem_occurrences.mpr (List.mem_toFinset.mpr
      ((rowSub i).subset (List.mem_toFinset.mp ((mem_occurrences (marks := fun j : B => (rows j).toFinset)).mp on)))))).trans rawCaps
  have upper : (∑ i, (rows i).length)≤M := by
    calc
      _ ≤ ∑ i : B, (chosen i).length := sum_le_sum (fun i _ => (rowSub i).length_le.trans_eq
        (splitListVertices_length chosen D i))
      _ = ∑ i ∈ B, (raw i).length := sum_attach B (fun i => (raw i).length)
      _ ≤ ∑ i, (raw i).length := sum_le_sum_of_subset (subset_univ B)
      _ = M := splitListPaths_size paths simple L
  have keptMass : (∑ v ∈ A, (occurrences (fun i => (rows i).toFinset) v).card)
      = ∑ i, (rows i).length := by
    rw [← show (∑ v : V, (occurrences (fun i => (rows i).toFinset) v).card) = ∑ i, (rows i).length from
      (sum_occurrences (fun i => (rows i).toFinset)).trans
        (sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (rowSimple i)))]
    rw [← sum_sdiff (subset_univ A)]
    have zero : (∑ v ∈ (univ : Finset V) \ A, (occurrences (fun i => (rows i).toFinset) v).card) = 0 := by
      apply sum_eq_zero
      intro v notKept
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i on =>
        (mem_sdiff.mp notKept).2 (rowInA (List.mem_toFinset.mp ((mem_occurrences (marks := fun j : B => (rows j).toFinset)).mp on))))
    rw [zero,zero_add]
  refine regularization_list_frozen_after_kept_vertices (half := true) (k := 5)
    rows rowSimple allowed hn hp dense long positive A verticesFit
    ((Fintype.card_coe B).le.trans pathsFit) capsLength capsDegree upper ?_
  change (M:ℝ)/retention ≤ ((∑ v ∈ A, (occurrences (fun i : B => (rows i).toFinset) v).card : ℕ):ℝ)
    -(M:ℝ)/(4*(n:ℝ))*A.card-(M:ℝ)/(4*(p:ℝ))*(Fintype.card B:ℝ)
  rw [keptMass,Fintype.card_coe]
  have realMass : ((∑ i, (rows i).length : ℕ):ℝ)+deleted.card=support.card := by exact_mod_cast massExact
  change (M:ℝ)/retention ≤ (support.card:ℝ)-deleted.card
    -(M:ℝ)/(4*(n:ℝ))*A.card-(M:ℝ)/(4*(p:ℝ))*B.card at enough
  linarith only [enough,realMass]

/-- Fit both supports before charging the matching. The subsequent
peeling pays only for the actual selected vertex copies and path pieces. -/
theorem regularization_list_frozen_half_five_of_fitted_width_cuts {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) (positive : 0<retention)
    (certificate : FittedWidthCleaningCertificate paths retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  obtain ⟨B,A,pathsFit,verticesFit,charge⟩ := certificate
  let support := fittedWidthSupport paths D L B A
  obtain ⟨deleted,inside,matching,size,matched,cover,_⟩ :=
    fittedWidth_cover_and_matching paths simple free D L B support
  apply regularization_list_frozen_half_five_of_fitted_width_mask paths simple hn hp dense long positive
  refine ⟨B,A,deleted,pathsFit,verticesFit,inside,?_,?_⟩
  · exact frozenFittedWidths_halfFive_of_graph_cover paths simple free D L B _ (fun {_ _} e => cover e)
  · simpa only [size] using charge matching matched

/-- The fitted-width certificate also yields a distinct nonempty
witness with the same retention for literal simple-path input. -/
theorem regularization_literal_frozen_half_five_of_fitted_width_cuts {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (large : 8≤retention)
    (certificate : FittedWidthCleaningCertificate paths retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense large
      (fun long => regularization_list_frozen_half_five_of_fitted_width_cuts
        paths (fun i => (valid i).2) free hn hp dense long (by omega) certificate)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
