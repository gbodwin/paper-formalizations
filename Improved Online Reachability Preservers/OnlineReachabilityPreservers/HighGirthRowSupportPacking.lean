import OnlineReachabilityPreservers.HalfFiveBoundedLocalPartners
import OnlineReachabilityPreservers.IncidenceCycleStableReorder

/-! Localize short bridges in vertex groups and pack rows using a high-girth support on the row side. -/

namespace OnlineReachabilityPreservers

open SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

private theorem listBefore_pair {I : Type*} [DecidableEq I] {a b : I} (apart : a ≠ b) :
    Before (fun _ : Unit => [a, b]) () a b := by
  unfold SourceAudit.BeforeIn
  simp [apart, apart.symm]

/-- With a high-girth support on the row side, a short bridge lies
within one vertex-label group, even if comparisons interleave groups. -/
theorem Bridge.same_groups_of_high_girth_row_support
    {I V C : Type*} [DecidableEq I] [DecidableEq V] {paths : I → List V} {d k : ℕ}
    (b : Bridge (Before paths) d) (group : V → C) (supports : C → List I)
    (member : ∀ ⦃i v⦄, v ∈ paths i → i ∈ supports (group v))
    (fit : d+2 ≤ k) (girth : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth) :
    ∀ i, group (b.vertex i) = group (b.vertex 0) := by
  let slots : Fin (d+2) → I := Fin.snoc b.arc b.river
  have injective : Function.Injective slots :=
    Fin.snoc_injective_of_injective b.distinctArcs (fun ⟨i, h⟩ => b.river_ne_arc i h.symm)
  let artificial : Fin (d+2) → List I := Fin.cases
    [slots 0, slots (Fin.last (d+1))]
    (fun j => [slots j.castSucc, slots j.succ])
  have zeroLast : (0 : Fin (d+2)) ≠ Fin.last (d+1) := by
    intro equal
    have same := congrArg Fin.val equal
    simp at same
  have adjacent (j : Fin (d+1)) : j.castSucc ≠ j.succ := by
    intro equal
    have same := congrArg Fin.val equal
    simp at same
  let dual : Bridge (Before artificial) d := {
    vertex := slots
    arc := Fin.succ
    river := 0
    distinctVertices := injective
    distinctArcs := Fin.succ_injective _
    river_ne_arc := fun i => (Fin.succ_ne_zero i).symm
    riverStep := by
      change Before (fun _ : Unit => [slots 0, slots (Fin.last (d+1))]) ()
        (slots 0) (slots (Fin.last (d+1)))
      exact listBefore_pair (fun eq => zeroLast (injective eq))
    arcStep := fun i => by
      change Before (fun _ : Unit => [slots i.castSucc, slots i.succ]) () (slots i.castSucc) (slots i.succ)
      exact listBefore_pair (fun eq => adjacent i (injective eq))
  }
  have ownStart (i : Fin (d+2)) : b.vertex i ∈ paths (slots i) := by
    refine Fin.lastCases (motive := fun i => b.vertex i ∈ paths (slots i)) ?_ ?_ i
    · simpa only [slots,Fin.snoc_last] using b.riverStep.2.1
    · intro j
      simpa only [slots,Fin.snoc_castSucc] using (b.arcStep j).1
  have ownEnd (j : Fin (d+1)) : b.vertex j.succ ∈ paths (slots j.castSucc) := by
    simpa only [slots,Fin.snoc_castSucc] using (b.arcStep j).2.1
  have support {i : Fin (d+2)} {j : I} (on : j ∈ artificial i) :
      j ∈ supports (group (b.vertex i)) := by
    refine Fin.cases ?_ (fun t on => ?_) i on
    · intro on
      change j ∈ [slots 0, slots (Fin.last (d+1))] at on
      rcases List.mem_cons.mp on with rfl | last
      · exact member (ownStart 0)
      · have equal := List.mem_singleton.mp last
        subst j
        simpa only [slots,Fin.snoc_last] using member b.riverStep.1
    · change j ∈ [slots t.castSucc,slots t.succ] at on
      rcases List.mem_cons.mp on with rfl | last
      · exact member (ownEnd t)
      · have equal := List.mem_singleton.mp last
        subst j
        exact member (ownStart t.succ)
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  exact dual.owners_eq_river_of_egirth (fun i => group (b.vertex i)) support fit girth j

/-- Regroup by the high-girth row-side supports without changing
which bridge exclusions hold. -/
theorem localOrderAdmissible_regroup_high_girth_row_support {I V : Type*}
    [LinearOrder I] [LinearOrder V] {c : ℕ} (group : V → Fin c)
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (supports : Fin c → List I)
    (member : ∀ ⦃i v⦄, v ∈ paths i → i ∈ supports (group v))
    {k : ℕ} {half : Bool} (girth : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (free : localOrderAdmissible half k paths) :
    localOrderAdmissible half k (regroupIncidenceRows group paths) := by
  let lift {d : ℕ} (fit : d+2 ≤ k) (b : Bridge (Before (regroupIncidenceRows group paths)) d) :
      Bridge (Before paths) d := by
    have same := b.same_groups_of_high_girth_row_support group supports
      (fun {i v} present => member ((mem_regroupIncidenceRows group paths i v).mp present)) fit girth
    exact ⟨b.vertex, b.arc, b.river, b.distinctVertices, b.distinctArcs, b.river_ne_arc,
      listBefore_of_regroupIncidenceRows_same_group group paths simple
        ((same _).trans (same _).symm) b.riverStep,
      fun j => listBefore_of_regroupIncidenceRows_same_group group paths simple
        ((same _).trans (same _).symm) (b.arcStep j)⟩
  cases half
  · intro d fit
    exact ⟨fun b => (free fit).false (lift fit b)⟩
  · intro d fit b earlier
    exact free fit (lift fit b) earlier

open Finset

private noncomputable def occupiedCohortPieces {J V C : Type*} [Fintype J] [DecidableEq J]
    (pieces : J → List V) (group : V → C) (owner : C) : List J := by
  classical
  exact (univ.filter (fun j => ∃ v ∈ pieces j, group v = owner)).toList

private theorem occupiedCohortPieces_mem {J V C : Type*} [Fintype J] [DecidableEq J]
    (pieces : J → List V) (group : V → C) (owner : C) (j : J) :
    j ∈ occupiedCohortPieces pieces group owner ↔ ∃ v ∈ pieces j, group v = owner := by
  classical
  simp [occupiedCohortPieces]
/-- An incidence map that is injective on edges preserves a lower bound on girth. -/
theorem high_girth_of_edge_injective_support_map {A B : Type*} {G : SimpleGraph A}
    {H : SimpleGraph B} (f : G →g H) (injective : Set.InjOn (Sym2.map f) G.edgeSet)
    {T : ℕ} (girth : (T : ℕ∞) < H.egirth) : (T : ℕ∞) < G.egirth := by
  apply ENat.natCast_add_one_le_iff.mp
  rw [← Nat.cast_one, ← Nat.cast_add, SimpleGraph.le_egirth]
  intro a w cyc
  have trail : (w.map f).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_map]
    apply List.Nodup.map_on _ cyc.isTrail.edges_nodup
    intro e he g hg equal
    exact injective (w.edges_subset_edgeSet he) (w.edges_subset_edgeSet hg) equal
  have nontrivial : w.map f ≠ .nil := by
    intro equal
    have len := congrArg Walk.length equal
    simp only [Walk.length_map, Walk.length_nil] at len
    exact (show 0 < w.length from lt_of_lt_of_le (by decide) cyc.three_le_length).ne' len
  have mapped : (w.map f).IsCircuit := ⟨trail, nontrivial⟩
  have bound := girth.trans_le mapped.egirth_le_length
  rw [Walk.length_map] at bound
  exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp bound))

/-- In a high-girth row-side support, a regrouping or splitting may keep
each parent/group incidence in at most one piece. Only comparisons
within one vertex group need to preserve the original order. -/
theorem localOrderAdmissible_of_high_girth_row_support_packing
    {I J V C : Type*} [LinearOrder I] [LinearOrder J] [Fintype J] [DecidableEq V]
    {paths : I → List V} {pieces : J → List V} {half : Bool} {k : ℕ}
    (parent : J → I) (ordered : Monotone parent) (group : V → C) (supports : C → List I)
    (occupied : ∀ ⦃i v⦄, v ∈ paths i → i ∈ supports (group v))
    (members : ∀ ⦃j v⦄, v ∈ pieces j → v ∈ paths (parent j))
    (within : ∀ ⦃j u v⦄, group u = group v → Before pieces j u v → Before paths (parent j) u v)
    (together : ∀ ⦃i j u v⦄, u ∈ pieces i → v ∈ pieces j →
      parent i = parent j → group u = group v → i = j)
    (girth : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (free : localOrderAdmissible half k paths) :
    localOrderAdmissible half k pieces := by
  let small := occupiedCohortPieces pieces group
  have projects {c j} (on : j ∈ small c) : parent j ∈ supports c := by
    obtain ⟨v, present, atC⟩ := (occupiedCohortPieces_mem pieces group c j).mp on
    exact atC ▸ occupied (members present)
  let liftSupport := pathIncidenceGraph_hom id parent (fun {_ _} => projects)
  have injective : Set.InjOn (Sym2.map liftSupport) (pathIncidenceGraph small).edgeSet := by
    apply pathIncidenceGraph_hom_edge_injective id parent
    intro c c' i j atC atC' same coincides
    change c = c' at same
    subst c'
    obtain ⟨u, first, groupU⟩ := (occupiedCohortPieces_mem pieces group c i).mp atC
    obtain ⟨v, second, groupV⟩ := (occupiedCohortPieces_mem pieces group c j).mp atC'
    exact ⟨rfl, together first second coincides (groupU.trans groupV.symm)⟩
  have smallGirth := high_girth_of_edge_injective_support_map liftSupport injective girth
  have supported {j v} (on : v ∈ pieces j) : j ∈ small (group v) :=
    (occupiedCohortPieces_mem pieces group (group v) j).mpr ⟨v, on, rfl⟩
  let lift {d : ℕ} (fit : d+2 ≤ k) (b : Bridge (Before pieces) d) : Bridge (Before paths) d := by
    have same := b.same_groups_of_high_girth_row_support group small (@supported) fit smallGirth
    have groups (u v : Fin (d+2)) : group (b.vertex u) = group (b.vertex v) :=
      (same u).trans (same v).symm
    refine ⟨b.vertex, parent ∘ b.arc, parent b.river, b.distinctVertices, ?_, ?_,
      within (groups _ _) b.riverStep,fun i => within (groups _ _) (b.arcStep i)⟩
    · intro i j equal
      exact b.distinctArcs (together (b.arcStep i).1 (b.arcStep j).1 equal (groups _ _))
    · intro i equal
      exact b.river_ne_arc i (together b.riverStep.1 (b.arcStep i).1 equal (groups _ _))
  cases half
  · intro d fit
    exact ⟨fun b => (free fit).false (lift fit b)⟩
  · intro d fit b earlier
    exact free fit (lift fit b)
      (lt_of_le_of_ne (ordered earlier.le) ((lift fit b).river_ne_arc _).symm)

section WidthPacking

open scoped Sigma.Lex

/-- Keep every owner group together on each row and pack the groups to
width. High girth on the row-side supports preserves the selected
full or half exclusion. -/
theorem split_of_high_girth_row_support_width {V C : Type*}
    [LinearOrder V] [Fintype V] [DecidableEq C] {p L k : ℕ}
    {half : Bool} (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup)
    (group : V → C) (supports : C → List (Fin p))
    (occupied : ∀ ⦃i v⦄, v ∈ paths i → i ∈ supports (group v))
    (girth : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (free : localOrderAdmissible half k paths)
    (fits : ∀ i owner, ((paths i).toFinset.filter (fun v => group v = owner)).card ≤ L) :
    ∃ (sizes : Fin p → ℕ) (pieces : (Σₗ i : Fin p, Fin (sizes i)) → List V),
      (∀ i, (pieces i).Nodup) ∧ localOrderAdmissible half k pieces ∧
      (∀ i, (pieces i).length ≤ L) ∧
      (∑ i, (pieces i).length) = ∑ i, (paths i).length ∧
      (∀ x, (occurrences (fun i => (pieces i).toFinset) x).card =
        (occurrences (fun i => (paths i).toFinset) x).card) ∧
      ({i ∈ univ | (pieces i).length ≤ L/2} : Finset (Σₗ i : Fin p, Fin (sizes i))).card ≤ p := by
  let linked (i : Fin p) (u v : V) := u ∈ (paths i).toFinset ∧ v ∈ (paths i).toFinset ∧ group u = group v
  have canGroup (i : Fin p) :
      ∃ parts, CappedPathPartition (paths i).toFinset (linked i) L parts :=
    CappedPathPartition.of_labels _ _ group L (fits i) (fun {_ _} h => h)
  refine split_of_capped_path_partitions_with_membership simple linked canGroup ?_
  intro sizes pieces members steps _ together
  let J := Σₗ i : Fin p, Fin (sizes i)
  have monotone : Monotone (fun j : J => j.fst) := by
    intro a b order
    rcases Sigma.Lex.le_def.mp order with lt | ⟨eq, _⟩
    · exact lt.le
    · exact eq.le
  refine localOrderAdmissible_of_high_girth_row_support_packing (fun j : J => j.fst) monotone group supports
    (@occupied) (@members) (fun {_ _ _} _ step => steps step) ?_ girth free
  intro i j u v first second parent same
  exact together parent first second
    ⟨List.mem_toFinset.mpr (members first), List.mem_toFinset.mpr (parent.symm ▸ members second), same⟩

/-- A high-girth row-side support and width-fitting owner groups yield
a frozen quarter-mass witness at any full cutoff. The same owner label
is used on every standard degree copy of a vertex. -/
theorem regularization_list_frozen_full_of_high_girth_row_support {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) k)
    {C : Type*} [DecidableEq C] (group : Fin n → C) (supports : C → List (Fin p))
    (occupied : ∀ ⦃i v⦄, v ∈ paths i → i ∈ supports (group v))
    (girth : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (fits : ∀ i owner, ((paths i).toFinset.filter (fun v => group v = owner)).card ≤ 4*(∑ j, (paths j).length)/p) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ 4*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  let copied := splitListVertices paths D
  let V := ListVertexBlockIndex paths D
  let onCopy (v : V) := group v.fst
  have copiedSimple (i : Fin p) := splitListVertices_simple paths D i (simple i)
  have projected {i v : _} (on : v ∈ copied i) : v.fst ∈ paths i := by
    rw [← splitListVertices_project paths D i]
    exact List.mem_map_of_mem on
  have copyFits (i : Fin p) (owner : C) :
      ((copied i).toFinset.filter (fun v => onCopy v = owner)).card ≤ 4*M/p := by
    let subset := (copied i).toFinset.filter (fun v => onCopy v = owner)
    have imageIn : subset.image (fun v : V => v.fst) ⊆ (paths i).toFinset.filter (fun v => group v = owner) := by
      intro x inside
      obtain ⟨v, on, rfl⟩ := mem_image.mp inside
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (projected (List.mem_toFinset.mp (mem_filter.mp on).1)),
        (mem_filter.mp on).2⟩
    have injective : Set.InjOn (fun v : V => v.fst) ↑subset := by
      intro a first b second equal
      have mapSimple : ((copied i).map (fun v => v.fst)).Nodup :=
        (splitListVertices_project paths D i).symm ▸ simple i
      exact List.inj_on_of_nodup_map mapSimple
        (List.mem_toFinset.mp (mem_filter.mp first).1) (List.mem_toFinset.mp (mem_filter.mp second).1) equal
    calc
      subset.card = (subset.image fun v : V => v.fst).card := (card_image_of_injOn injective).symm
      _ ≤ ((paths i).toFinset.filter (fun v => group v = owner)).card := card_le_card imageIn
      _ ≤ _ := fits i owner
  have copiedFree : BridgeFree (Before copied) k := free.split_list_vertices_any (·.fst)
    (fun {i _ _} step => splitListVertices_step (simple i) step)
  have packed := split_of_high_girth_row_support_width (half := false) copied copiedSimple onCopy supports
    (fun {_ _} on => occupied (projected on)) girth copiedFree copyFits
  exact regularization_list_frozen_after_packing_standard_degree_copies (half := false) (k := k)
    paths hn hp dense long packed

/-- The same test gives a frozen eighth-mass witness with distinct,
nonempty rows. -/
theorem regularization_literal_frozen_full_of_high_girth_row_support {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) k) (two : 2 ≤ k)
    {C : Type*} [DecidableEq C] (group : Fin n → C) (supports : C → List (Fin p))
    (occupied : ∀ ⦃i v⦄, v ∈ paths i → i ∈ supports (group v))
    (girth : ((2*k : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (fits : ∀ i owner, ((paths i).toFinset.filter (fun v => group v = owner)).card ≤ 4*(∑ j, (paths j).length)/p) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) k ∧ M ≤ 8*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  refine regularization_list_frozen_distinct_of_indexed (half := false) (retention := 8)
    paths distinct nonempty simple free two hn hp dense (by decide) ?_
  dsimp only
  intro long
  obtain ⟨n', nFit, p', pFit, clean, cleanSimple, allowed, lower, upper, caps⟩ :=
    regularization_list_frozen_full_of_high_girth_row_support paths simple free group supports
      (@occupied) girth hn hp dense long fits
  exact ⟨n', nFit, p', pFit, clean, cleanSimple, allowed, by omega, upper, caps⟩

end WidthPacking

end OnlineReachabilityPreservers
