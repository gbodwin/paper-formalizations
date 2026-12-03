import OnlineReachabilityPreservers.HalfFiveFittedWidthCuts

/-! Charge a width conflict only when its return survives the support selection. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- A path cut contributes an edge only if both incidences of the other
vertex of the reversal lie in the selected support. -/
def SupportedWidthPathConflict {n p : ℕ} (paths : Fin p → List (Fin n)) (L : ℕ)
    (support : Finset (ListBlockIndex paths L × Fin n))
    (a b : ListBlockIndex paths L × Fin n) : Prop :=
  let raw := splitListPaths paths L
  a.2=b.2 ∧ a.1.fst<b.1.fst ∧ ∃ x,
    ((∃ i : ListBlockIndex paths L, i≠a.1 ∧ i.fst=a.1.fst ∧
        x∈raw i ∧ a.2∈raw a.1 ∧ Before paths a.1.fst x a.2 ∧ Before raw b.1 b.2 x ∧
        (i,x)∈support ∧ (b.1,x)∈support) ∨
      (∃ j : ListBlockIndex paths L, j≠b.1 ∧ j.fst=b.1.fst ∧
        x∈raw j ∧ b.2∈raw b.1 ∧ Before raw a.1 x a.2 ∧ Before paths b.1.fst b.2 x ∧
        (a.1,x)∈support ∧ (j,x)∈support))

theorem SupportedWidthPathConflict.to_crossing {n p L : ℕ} {paths : Fin p → List (Fin n)}
    {support : Finset (ListBlockIndex paths L × Fin n)} {a b : ListBlockIndex paths L × Fin n}
    (edge : SupportedWidthPathConflict paths L support a b) :
    OppositeWidthConflict paths (splitListPaths paths L) Sigma.fst a b := by
  rcases edge with ⟨same,order,x,⟨i,diff,parent,on,corner,forward,backward,_,_⟩ |
    ⟨j,diff,parent,on,corner,forward,backward,_,_⟩⟩
  · exact ⟨same,order,x,Or.inl ⟨i,diff,parent,on,corner,forward,backward⟩⟩
  · exact ⟨same,order,x,Or.inr ⟨j,diff,parent,on,corner,forward,backward⟩⟩

/-- A degree cut contributes an edge only via a reverse comparison
through one common copied vertex supported on both fitted rows. -/
def SupportedWidthDegreeConflict {n p : ℕ} (paths : Fin p → List (Fin n)) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (support : Finset (ListBlockIndex paths L × Fin n))
    (a b : ListBlockIndex paths L × Fin n) : Prop :=
  let raw (i : B) := splitListPaths paths L i.val
  let copies := splitListVertices raw D
  ∃ (i j : B) (v w x : ListVertexBlockIndex raw D),
    a=(i.val,v.fst) ∧ b=(j.val,w.fst) ∧ i.val.fst<j.val.fst ∧
    v.fst=w.fst ∧ v.snd.val≠w.snd.val ∧ Before copies i x v ∧ Before copies j w x ∧
    (i.val,x.fst)∈support ∧ (j.val,x.fst)∈support

theorem SupportedWidthDegreeConflict.to_crossing {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {B : Finset (ListBlockIndex paths L)} {support : Finset (ListBlockIndex paths L × Fin n)}
    {a b : ListBlockIndex paths L × Fin n} (simple : ∀ i, (paths i).Nodup)
    (edge : SupportedWidthDegreeConflict paths D L B support a b) :
    FittedDegreeConflict paths D L B a b := by
  let raw (i : B) := splitListPaths paths L i.val
  let copies := splitListVertices raw D
  have project {i : B} {x y : ListVertexBlockIndex raw D} (step : Before copies i x y) :
      Before paths i.val.fst x.fst y.fst := by
    have simpleRow : (raw i).Nodup := List.filter_sublist.nodup (simple i.val.fst)
    have within := splitListVertices_step simpleRow step
    exact listBefore_of_sublist (paths := fun i : B => paths i.val.fst)
      (simple i.val.fst) List.filter_sublist within
  obtain ⟨i,j,v,w,x,rfl,rfl,arrival,same,diff,forward,backward,_,_⟩ := edge
  exact ⟨i,j,v,w,rfl,rfl,forward.2.1,backward.1,same,diff,
    arrival,x.fst,project forward,same.symm ▸ project backward⟩

/-- Use the path and degree crossings still supported after fitting both budgets. -/
def SupportedWidthConflict {n p : ℕ} (paths : Fin p → List (Fin n)) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (support : Finset (ListBlockIndex paths L × Fin n))
    (a b : ListBlockIndex paths L × Fin n) : Prop :=
  SupportedWidthPathConflict paths L support a b ∨ SupportedWidthDegreeConflict paths D L B support a b

theorem SupportedWidthConflict.to_crossing {n p D L : ℕ} {paths : Fin p → List (Fin n)}
    {B : Finset (ListBlockIndex paths L)} {support : Finset (ListBlockIndex paths L × Fin n)}
    {a b : ListBlockIndex paths L × Fin n} (simple : ∀ i, (paths i).Nodup)
    (edge : SupportedWidthConflict paths D L B support a b) : FittedWidthConflict paths D L B a b :=
  edge.imp SupportedWidthPathConflict.to_crossing (SupportedWidthDegreeConflict.to_crossing simple)

/-- Covering the two kinds of supported return suffices for half-five
exclusion. Rows and vertex ranks remain fixed while the mask is applied. -/
theorem frozenFittedWidths_halfFive_of_supported_cover {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (D L : ℕ)
    (B : Finset (ListBlockIndex paths L)) (support deleted : Finset (ListBlockIndex paths L × Fin n))
    (cover : let outside := pieceIncidences (splitListPaths paths L) univ \ support
      ∀ ⦃a b⦄, SupportedWidthConflict paths D L B support a b → a∈deleted ∪ outside ∨ b∈deleted ∪ outside) :
    let outside := pieceIncidences (splitListPaths paths L) univ \ support
    HalfBridgeFree (Before (frozenFittedWidthRows paths D L B (deleted ∪ outside))) 5 := by
  let raw := splitListPaths paths L
  let chosen (i : B) := raw i.val
  let copies := splitListVertices chosen D
  let outside := pieceIncidences raw univ \ support
  let mask := deleted ∪ outside
  let cropped (i : B) := erasePieceIncidences raw mask i.val
  let rows := frozenFittedWidthRows paths D L B mask
  let parent (i : B) := i.val.fst
  have rawSimple (i : B) : (chosen i).Nodup := List.filter_sublist.nodup (simple i.val.fst)
  have mono : Monotone parent :=
    (block_parent_mono (fun i => (paths i).toFinset) L).comp (fun _ _ h => h)
  have rawStep {i : B} {x y : Fin n} (step : Before cropped i x y) : Before chosen i x y :=
    listBefore_of_sublist (rawSimple i) (erasePieceIncidences_sublist raw mask i.val) step
  have oldStep {i : B} {x y : Fin n} (step : Before cropped i x y) : Before paths (parent i) x y :=
    listBefore_of_sublist (paths := fun i : B => paths i.val.fst)
      (simple i.val.fst) List.filter_sublist (rawStep step)
  have chosenMember {i : B} {x : Fin n} (on : x∈cropped i) : x∈chosen i :=
    (mem_erasePieceIncidences.mp on).1
  have notDeleted {i : B} {x : Fin n} (on : x∈cropped i) : (i.val,x)∉mask :=
    (mem_erasePieceIncidences.mp on).2
  have memberSupport {i : B} {x : Fin n} (on : x∈cropped i) : (i.val,x)∈support := by
    by_contra missing
    exact notDeleted on (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_pieceIncidences.mpr ⟨mem_univ _,chosenMember on⟩,missing⟩))
  have apart {i j : B} {x : Fin n} (diff : i≠j) (same : parent i=parent j)
      (left : x∈chosen i) (right : x∈chosen j) : False :=
    splitListPaths_disjoint (Subtype.val_injective.ne diff) same left right
  have together {i j q : B} {x y : Fin n} (same : parent i=parent j) (other : parent i≠parent q)
      (xy : Before paths (parent i) x y) (yx : Before cropped q y x)
      (left : x∈cropped i) (right : y∈cropped j) : i=j := by
    by_contra different
    rcases lt_or_gt_of_ne other with earlier | later
    · have arrival : parent j < parent q := same ▸ earlier
      have forward : Before paths (parent j) x y := same ▸ xy
      have conflict : SupportedWidthPathConflict paths L support (j.val,y) (q.val,y) :=
        ⟨rfl,arrival,x,Or.inl ⟨i.val,Subtype.val_injective.ne different,same,
          chosenMember left,chosenMember right,forward,rawStep yx,
          memberSupport left,memberSupport yx.2.1⟩⟩
      exact (cover (Or.inl conflict)).elim (notDeleted right) (notDeleted yx.1)
    · have conflict : SupportedWidthPathConflict paths L support (q.val,x) (i.val,x) :=
        ⟨rfl,later,y,Or.inr ⟨j.val,Subtype.val_injective.ne (Ne.symm different),same.symm,
          chosenMember right,chosenMember left,rawStep yx,xy,
          memberSupport yx.1,memberSupport right⟩⟩
      exact (cover (Or.inl conflict)).elim (notDeleted yx.2.1) (notDeleted left)
  have croppedFree : HalfBridgeFree (Before cropped) 5 := by
    intro d cutoff bridge earlier
    let old := listBridge_after_opposite_safe_split_through_five parent (fun {_ _ _} => oldStep)
      (fun {_ _ _} diff same a b => apart diff same (chosenMember a) (chosenMember b))
      (fun _ {_ _ _ _} diff a b => no_parallel_list_steps free (by decide) diff a b)
      (fun _ {_ _ _ _ _} => together) (by omega) bridge
    exact free cutoff old (lt_of_le_of_ne (mono earlier.le) (old.river_ne_arc _).symm)
  have project (i : B) : (rows i).map (·.fst) = cropped i := frozenFittedWidthRows_project mask i
  have sub (i : B) : (rows i).Sublist (copies i) := List.filter_sublist
  have inProjection {i : B} {v : ListVertexBlockIndex chosen D} (on : v∈rows i) : v.fst∈cropped i := by
    rw [← project i]
    exact List.mem_map_of_mem on
  have projectFree : HalfBridgeFree (Before fun i => (rows i).map (·.fst)) 5 := by
    rw [funext project]
    exact croppedFree
  refine halfFive_of_frozen_degree_blocks chosen rawSimple D rows sub projectFree ?_
  intro i j v w x earlier same forward backward
  by_contra different
  have unequalParents : parent i≠parent j := fun eq =>
    apart earlier.ne eq (chosenMember (inProjection forward.2.1))
      (same.symm ▸ chosenMember (inProjection backward.1))
  have differentBlocks : v.snd.val≠w.snd.val := fun eq => different (fittedBlock_eq same eq)
  have inCopies {i : B} {v w : ListVertexBlockIndex chosen D} (step : Before rows i v w) :
      Before copies i v w :=
    listBefore_of_sublist (splitListVertices_simple chosen D i (rawSimple i)) (sub i) step
  have conflict : SupportedWidthDegreeConflict paths D L B support (i.val,v.fst) (j.val,w.fst) :=
    ⟨i,j,v,w,x,rfl,rfl,(mono earlier.le).lt_of_ne unequalParents,same,differentBlocks,
      inCopies forward,inCopies backward,memberSupport (inProjection forward.1),
      memberSupport (inProjection backward.2.1)⟩
  exact (cover (Or.inr conflict)).elim (notDeleted (inProjection forward.2.1))
    (notDeleted (inProjection backward.1))

/-- Use the same support charge with the sparser supported conflict graph. -/
def SupportedWidthCleaningCertificate {n p : ℕ}
    (paths : Fin p → List (Fin n)) (retention : ℕ) : Prop :=
  FittedWidthCleaningCertificateFor paths retention (SupportedWidthConflict paths)

/-- Every fitted-width certificate stays valid after restricting to
crossings with both incidences of the return vertex in the crop. -/
theorem FittedWidthCleaningCertificate.to_supported {n p retention : ℕ}
    {paths : Fin p → List (Fin n)} (simple : ∀ i, (paths i).Nodup)
    (certificate : FittedWidthCleaningCertificate paths retention) :
    SupportedWidthCleaningCertificate paths retention := by
  obtain ⟨B,A,pathsFit,verticesFit,charge⟩ := certificate
  refine ⟨B,A,pathsFit,verticesFit,?_⟩
  intro matching matched
  refine charge matching ⟨?_,matched.2⟩
  intro e on
  obtain ⟨left,right,edge⟩ := matched.1 e on
  exact ⟨left,right,edge.to_crossing simple⟩

/-- An exact matching of supported crossings suffices for half-five
cleaning with both original widths and the selected-support peeling costs. -/
theorem regularization_list_frozen_half_five_of_supported_width_cuts {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 5) (hn : 0<n) (hp : 0<p)
    (dense : n≤∑ i, (paths i).length) (long : p≤∑ i, (paths i).length) (positive : 0<retention)
    (certificate : SupportedWidthCleaningCertificate paths retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let L := 4*M/p
  obtain ⟨B,A,pathsFit,verticesFit,charge⟩ := certificate
  let support := fittedWidthSupport paths D L B A
  obtain ⟨deleted,inside,matching,size,matched,cover,_⟩ :=
    fittedWidth_subrelation_cover_and_matching paths simple free D L B support
      (SupportedWidthConflict paths D L B support) (fun {_ _} e => e.to_crossing simple)
  apply regularization_list_frozen_half_five_of_fitted_width_mask paths simple hn hp dense long positive
  refine ⟨B,A,deleted,pathsFit,verticesFit,inside,?_,?_⟩
  · exact frozenFittedWidths_halfFive_of_supported_cover paths simple free D L B support deleted
      (fun {_ _} e => cover e)
  · simpa only [size] using charge matching matched

/-- The supported certificate gives distinct nonempty output with the
same retention when the input consists of distinct nonempty simple rows. -/
theorem regularization_literal_frozen_half_five_of_supported_width_cuts {n p retention : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup) (free : HalfBridgeFree (Before paths) 5)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (paths i).length) (large : 8≤retention)
    (certificate : SupportedWidthCleaningCertificate paths retention) :
    let M := ∑ i, (paths i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M≤retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) paths distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense large
      (fun long => regularization_list_frozen_half_five_of_supported_width_cuts
        paths (fun i => (valid i).2) free hn hp dense long (by omega) certificate)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
