import OnlineReachabilityPreservers.HighGirthRankedCoverOptimization

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private def supportLayerMask {J : Type*} {n p l : ℕ}
    (owner : Fin p → J) (layer : J → Fin n → Fin l)
    (mask : Finset (Fin p × Fin n)) (c : Fin l) : Finset (Fin p × Fin n) :=
  mask ∪ univ.filter (fun a => layer (owner a.1) a.2 ≠ c)

private theorem supportLayerMask_mem_erased {J : Type*} {n p l : ℕ}
    {paths : Fin p → List (Fin n)} {owner : Fin p → J} {layer : J → Fin n → Fin l}
    {mask : Finset (Fin p × Fin n)} {c : Fin l} {i : Fin p} {v : Fin n} :
    v ∈ erasePieceIncidences paths (supportLayerMask owner layer mask c) i ↔
    v ∈ erasePieceIncidences paths mask i ∧ layer (owner i) v = c := by
  simp [mem_erasePieceIncidences, supportLayerMask, and_assoc]

private theorem supportLayerMask_sublist {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (layer : J → Fin n → Fin l)
    (mask : Finset (Fin p × Fin n)) (c : Fin l) (i : Fin p) :
    (erasePieceIncidences paths (supportLayerMask owner layer mask c) i).Sublist
      (erasePieceIncidences paths mask i) := by
  classical
  have filtered : erasePieceIncidences paths (supportLayerMask owner layer mask c) i =
      (erasePieceIncidences paths mask i).filter (fun v => decide (layer (owner i) v = c)) := by
    unfold erasePieceIncidences
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    simp [supportLayerMask, and_comm]
  rw [filtered]
  exact List.filter_sublist

/-- Only owner pairs with a surviving local terminal conflict require
isolation at a shared vertex. The heaviest layer retains its share of the local mass. -/
theorem exists_joint_cover_of_isolating_conflicts {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (layer : J → Fin n → Fin l) (layers : 0 < l) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (isolate : ∀ ⦃g h v⦄, OwnerTerminalConflictAt (erasePieceIncidences paths mask) owner v g h →
      (∀ x ∈ supports g, layer g x = layer g v → x = v) ∨
      (∀ x ∈ supports h, layer h x = layer h v → x = v)) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths mask i).length) ≤
        l * (∑ i, (erasePieceIncidences paths repair i).length) := by
  classical
  let kept := erasePieceIncidences paths mask
  let rows (c : Fin l) := erasePieceIncidences paths (supportLayerMask owner layer mask c)
  have sub (c : Fin l) (i : Fin p) : (rows c i).Sublist (kept i) :=
    supportLayerMask_sublist paths owner layer mask c i
  have present (c : Fin l) {i v} (mem : v ∈ rows c i) :
      v ∈ supports (owner i) ∧ layer (owner i) v = c := by
    obtain ⟨before, color⟩ := supportLayerMask_mem_erased.mp mem
    exact ⟨on ((erasePieceIncidences_sublist paths mask i).subset before), color⟩
  have simplified (i : Fin p) : (kept i).Nodup :=
    (erasePieceIncidences_sublist paths mask i).nodup (simple i)
  have covers (c : Fin l) : HalfSixJointIncidenceCover paths
      (supportLayerMask owner layer mask c) := by
    apply (halfSixJointIncidenceCover_iff_erased_properties paths simple _).mpr
    constructor
    · apply (rows_unique_intersections_iff_on_owners_of_egirth (rows c) owner supports
        (fun {_ _} h => (present c h).1) ((show (4 : ℕ∞) < 6 by norm_num).trans girth)).mpr
      intro g i j x y ne xi xj yi yj
      exact localCover.1 (i.property.trans j.property.symm) (fun h => ne (Subtype.ext h))
        ((sub c i.val).subset xi) ((sub c j.val).subset xj)
        ((sub c i.val).subset yi) ((sub c j.val).subset yj)
    · have onSupport {i v} (mem : v ∈ rows c i) : v ∈ supports (owner i) := (present c mem).1
      have individual (g : J) :
          HalfSixIntervalTrianglesSafe (fun i : {i : Fin p // owner i = g} => rows c i.val) := by
        apply (localCover.2 g).of_projection (OrderIso.refl _).toOrderEmbedding id
        intro i x y step
        exact listBefore_of_sublist (simplified i.val) (sub c i.val) step
      have safe := (ownerRelabeling_interval_safe_iff_terminalConflictsSeparated (rows c) owner
        supports (fun i => (sub c i).nodup (simplified i)) (fun {_ _} h => onSupport h)
        girth (fun _ v => v) id (fun _ _ => rfl) individual).mpr ?_
      · simpa using safe
      · intro v g h conflict
        have before := OwnerTerminalConflictAt.of_sublist conflict simplified (sub c)
        obtain ⟨_, cycle, bridge, _, _, start, terminal⟩ := conflict
        have outStep := cycle.step 0
        rw [start] at outStep
        have riverStep := bridge.riverStep
        change Before (fun i : {i : Fin p // owner i = h} => rows c i.val) bridge.river
          (bridge.vertex 0) (bridge.vertex 2) at riverStep
        rw [terminal] at riverStep
        have root := present c outStep.1
        have next := present c outStep.2.1
        have first := present c riverStep.1
        have last := present c riverStep.2.1
        rw [(cycle.row 0).property] at root next
        rw [bridge.river.property] at first last
        rcases isolate before with atRoot | atRiver
        · exact (listBefore_ne outStep (atRoot _ next.1 (next.2.trans root.2.symm)).symm).elim
        · exact (listBefore_ne riverStep (atRiver _ first.1 (first.2.trans last.2.symm))).elim
  let mass (c : Fin l) := ∑ i, (rows c i).length
  have perRow (i : Fin p) : (∑ c, (rows c i).length) = (kept i).length := by
    let points := (kept i).toFinset
    have rowSimple (c : Fin l) : (rows c i).Nodup :=
      ((sub c i).nodup ((erasePieceIncidences_sublist paths mask i).nodup (simple i)))
    have rowPoints (c : Fin l) : (rows c i).toFinset =
        points.filter (fun v => layer (owner i) v = c) := by
      ext v
      simp only [List.mem_toFinset, mem_filter, points]
      exact supportLayerMask_mem_erased
    simp_rw [← List.toFinset_card_of_nodup (rowSimple _), rowPoints]
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [mem_univ, filter_true]
    exact List.toFinset_card_of_nodup ((erasePieceIncidences_sublist paths mask i).nodup (simple i))
  have sumMass : (∑ c, mass c) = ∑ i, (kept i).length := by
    change (∑ c, ∑ i, (rows c i).length) = _
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => perRow i)
  have nonempty : (univ : Finset (Fin l)).Nonempty := ⟨⟨0, layers⟩, mem_univ _⟩
  obtain ⟨c, _, maxMass⟩ := exists_max_image univ mass nonempty
  refine ⟨supportLayerMask owner layer mask c, covers c, ?_⟩
  change (∑ i, (kept i).length) ≤ l * mass c
  rw [← sumMass]
  calc
    (∑ d, mass d) ≤ ∑ _d : Fin l, mass c := sum_le_sum maxMass
    _ = l * mass c := by simp

/-- Layers which isolate each common vertex on at least one of its two supports
suffice to glue local covers, with an averaging guarantee independent of arrival order. -/
theorem exists_joint_cover_of_isolating_support_layers {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (layer : J → Fin n → Fin l) (layers : 0 < l) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (isolate : ∀ ⦃g h v⦄, g ≠ h → v ∈ supports g → v ∈ supports h →
      (∀ x ∈ supports g, layer g x = layer g v → x = v) ∨
      (∀ x ∈ supports h, layer h x = layer h v → x = v)) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths mask i).length) ≤
        l * (∑ i, (erasePieceIncidences paths repair i).length) := by
  apply exists_joint_cover_of_isolating_conflicts paths owner supports layer layers mask simple
    (fun {_ _} present => on present) girth localCover
  rintro g h v ⟨different, cycle, bridge, _, _, root, terminal⟩
  have rootMem : v ∈ supports g := by
    have present := (cycle.step 0).1
    rw [root] at present
    simpa only [(cycle.row 0).property] using
      on ((erasePieceIncidences_sublist paths mask _).subset present)
  have terminalMem : v ∈ supports h := by
    have present := bridge.riverStep.2.1
    change bridge.vertex 2 ∈ erasePieceIncidences paths mask bridge.river.val at present
    rw [terminal] at present
    simpa only [bridge.river.property] using
      on ((erasePieceIncidences_sublist paths mask _).subset present)
  exact isolate different rootMem terminalMem

private theorem exists_parent_of_acyclic_graph {A : Type*} (G : SimpleGraph A)
    (forest : G.IsAcyclic) :
    ∃ parent : A → A, ∀ ⦃a b⦄, G.Adj a b → parent a = b ∨ parent b = a := by
  classical
  let root (c : G.ConnectedComponent) : A := c.nonempty_supp.some
  have rootReachable (a : A) : G.Reachable (root (G.connectedComponentMk a)) a :=
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk a).nonempty_supp.some_mem
  let pathTo (a : A) : G.Path (root (G.connectedComponentMk a)) a :=
    ⟨(rootReachable a).exists_isPath.choose, (rootReachable a).exists_isPath.choose_spec⟩
  refine ⟨fun a => (pathTo a).val.penultimate, ?_⟩
  intro a b edge
  have same := congrArg root (SimpleGraph.ConnectedComponent.sound edge.reachable)
  let p := (pathTo a).val
  let q := (pathTo b).val.copy same.symm rfl
  have pp : p.IsPath := (pathTo a).property
  have qp : q.IsPath := by simp [q]
  have qLast : q.penultimate = (pathTo b).val.penultimate := by simp [q]
  by_cases occurs : b ∈ p.support
  · exact Or.inl (forest.eq_penultimate_of_adj_end pp edge occurs).symm
  · have prior := forest.mem_support_of_ne_mem_support_of_adj_of_isPath qp pp edge.symm occurs
    exact Or.inr (qLast.symm.trans (forest.eq_penultimate_of_adj_end qp edge.symm prior).symm)

/-- Two layers suffice whenever the supports form a forest. At a shared vertex,
all supports except possibly its own parent isolate that vertex in a singleton layer. -/
theorem exists_joint_cover_of_support_forest {J : Type*} {n p : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (forest : (pathIncidenceGraph supports).IsAcyclic)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths mask i).length) ≤
        2 * (∑ i, (erasePieceIncidences paths repair i).length) := by
  classical
  obtain ⟨parent, direction⟩ := exists_parent_of_acyclic_graph (pathIncidenceGraph supports) forest
  let layer (g : J) (v : Fin n) : Fin 2 := if parent (.inl g) = .inr v then 1 else 0
  have girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth := by
    rw [forest.egirth_eq_top]
    exact ENat.natCast_lt_top _
  have isolated (g : J) (v : Fin n) (isParent : parent (.inl g) = .inr v) :
      ∀ x ∈ supports g, layer g x = layer g v → x = v := by
    intro x _ color
    have xParent : parent (.inl g) = .inr x := by
      by_contra contrary
      simp [layer, isParent] at color
      exact contrary (isParent.trans (congrArg Sum.inr color))
    exact Sum.inr.inj (xParent.symm.trans isParent)
  apply exists_joint_cover_of_isolating_support_layers paths owner supports layer (by decide) mask simple
    (fun {_ _} h => on h) girth localCover
  intro g h v different inG inH
  rcases direction (show (pathIncidenceGraph supports).Adj (.inl g) (.inr v) from inG) with
    gParent | vParent
  · exact Or.inl (isolated g v gParent)
  · rcases direction (show (pathIncidenceGraph supports).Adj (.inl h) (.inr v) from inH) with
      hParent | otherParent
    · exact Or.inr (isolated h v hParent)
    · exact (different (Sum.inl.inj (vParent.symm.trans otherParent))).elim

/-- A local retention factor of `r` on forest supports gives an
output-average half-six witness losing at most an additional factor of two
in the joint-cover step. -/
theorem regularization_list_output_average_half_six_of_support_forest
    {J : Type*} {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (forest : (pathIncidenceGraph supports).IsAcyclic)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (localMass : (∑ i, (paths i).length) ≤ r * (∑ i, (erasePieceIncidences paths mask i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (784 * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨repair, cover, keep⟩ := exists_joint_cover_of_support_forest paths owner supports mask simple
    (fun {_ _} h => on h) forest localCover
  have split := erasePieceIncidences_mass_add_loss simple univ repair
  have remaining : (∑ i, (paths i).length) - (pieceIncidences paths univ ∩ repair).card =
      ∑ i, (erasePieceIncidences paths repair i).length := by omega
  have mass : (∑ i, (paths i).length) ≤ (2 * r) *
      ((∑ i, (paths i).length) - (pieceIncidences paths univ ∩ repair).card) := by
    rw [remaining, Nat.mul_comm 2 r, Nat.mul_assoc]
    exact localMass.trans (Nat.mul_le_mul_left r keep)
  simpa only [← Nat.mul_assoc] using
    regularization_list_output_average_half_six_of_joint_incidence_cover
      (r := 2 * r) paths simple free hn hp dense long repair cover mass

end OnlineReachabilityPreservers
