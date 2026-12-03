import OnlineReachabilityPreservers.HighGirthRankedCoverOptimization

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Add every off-layer incidence to a local mask, selecting one layer
independently for each owner. -/
def ownerSupportLayerMask {J : Type*} {n p l : ℕ}
    (owner : Fin p → J) (layer : J → Fin n → Fin l)
    (mask : Finset (Fin p × Fin n)) (select : J → Fin l) : Finset (Fin p × Fin n) :=
  mask ∪ univ.filter (fun a => layer (owner a.1) a.2 ≠ select (owner a.1))

private theorem ownerSupportLayerMask_mem_erased {J : Type*} {n p l : ℕ}
    {paths : Fin p → List (Fin n)} {owner : Fin p → J} {layer : J → Fin n → Fin l}
    {mask : Finset (Fin p × Fin n)} {select : J → Fin l} {i : Fin p} {v : Fin n} :
    v ∈ erasePieceIncidences paths (ownerSupportLayerMask owner layer mask select) i ↔
    v ∈ erasePieceIncidences paths mask i ∧ layer (owner i) v = select (owner i) := by
  simp [mem_erasePieceIncidences, ownerSupportLayerMask, and_assoc]

/-- Applying the layer mask filters the locally retained list in its
original order. -/
theorem ownerSupportLayerMask_filter {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (layer : J → Fin n → Fin l)
    (mask : Finset (Fin p × Fin n)) (select : J → Fin l) (i : Fin p) :
    erasePieceIncidences paths (ownerSupportLayerMask owner layer mask select) i =
      (erasePieceIncidences paths mask i).filter (fun v => decide (layer (owner i) v = select (owner i))) := by
  classical
  unfold erasePieceIncidences
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  simp [ownerSupportLayerMask, and_comm]

private theorem ownerSupportLayerMask_sublist {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (layer : J → Fin n → Fin l)
    (mask : Finset (Fin p × Fin n)) (select : J → Fin l) (i : Fin p) :
    (erasePieceIncidences paths (ownerSupportLayerMask owner layer mask select) i).Sublist
      (erasePieceIncidences paths mask i) := by
  rw [ownerSupportLayerMask_filter]
  exact List.filter_sublist

/-- Local confinement of the surviving motifs suffices for independent
owner layer choices without a girth assumption on the supports. -/
theorem joint_cover_of_selected_layers_of_owned_motifs {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (layer : J → Fin n → Fin l) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (confined : HalfSixMotifsStayWithinOwners (erasePieceIncidences paths mask) owner)
    (isolate : ∀ ⦃g h v⦄, OwnerTerminalConflictAt (erasePieceIncidences paths mask) owner v g h →
      (∀ x ∈ supports g, layer g x = layer g v → x = v) ∨
      (∀ x ∈ supports h, layer h x = layer h v → x = v))
    (select : J → Fin l) :
    HalfSixJointIncidenceCover paths (ownerSupportLayerMask owner layer mask select) := by
  classical
  let kept := erasePieceIncidences paths mask
  let rows := erasePieceIncidences paths (ownerSupportLayerMask owner layer mask select)
  have sub (i : Fin p) : (rows i).Sublist (kept i) :=
    ownerSupportLayerMask_sublist paths owner layer mask select i
  have present {i v} (mem : v ∈ rows i) :
      v ∈ supports (owner i) ∧ layer (owner i) v = select (owner i) := by
    obtain ⟨before, color⟩ := ownerSupportLayerMask_mem_erased.mp mem
    exact ⟨on ((erasePieceIncidences_sublist paths mask i).subset before), color⟩
  have simplified (i : Fin p) : (kept i).Nodup :=
    (erasePieceIncidences_sublist paths mask i).nodup (simple i)
  apply (halfSixJointIncidenceCover_iff_erased_properties paths simple _).mpr
  have stays := confined.of_sublist simplified sub
  constructor
  · intro i j x y ne xi xj yi yj
    by_contra distinct
    have same := stays.intersections distinct xi xj yi yj
    exact distinct (localCover.1 same ne ((sub i).subset xi) ((sub j).subset xj)
      ((sub i).subset yi) ((sub j).subset yj))
  · apply (halfSixIntervalTrianglesSafe_iff_of_owned_motifs rows owner
      (fun i => (sub i).nodup (simplified i)) stays).mpr
    constructor
    · intro g
      apply (localCover.2 g).of_projection (OrderIso.refl _).toOrderEmbedding id
      intro i x y step
      exact listBefore_of_sublist (simplified i.val) (sub i.val) step
    · intro v g h conflict
      have before := OwnerTerminalConflictAt.of_sublist conflict simplified sub
      obtain ⟨_, cycle, bridge, _, _, start, terminal⟩ := conflict
      have outStep := cycle.step 0
      rw [start] at outStep
      have riverStep := bridge.riverStep
      change Before (fun i : {i : Fin p // owner i = h} => rows i.val) bridge.river
        (bridge.vertex 0) (bridge.vertex 2) at riverStep
      rw [terminal] at riverStep
      have root := present outStep.1
      have next := present outStep.2.1
      have first := present riverStep.1
      have last := present riverStep.2.1
      rw [(cycle.row 0).property] at root next
      rw [bridge.river.property] at first last
      rcases isolate before with atRoot | atRiver
      · exact (listBefore_ne outStep (atRoot _ next.1 (next.2.trans root.2.symm)).symm).elim
      · exact (listBefore_ne riverStep (atRiver _ first.1 (first.2.trans last.2.symm))).elim

/-- Each owner may independently select a layer. All steps of a local
terminal motif still compare vertices within a single layer of that owner. -/
theorem joint_cover_of_selected_conflict_layers {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (layer : J → Fin n → Fin l) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (isolate : ∀ ⦃g h v⦄, OwnerTerminalConflictAt (erasePieceIncidences paths mask) owner v g h →
      (∀ x ∈ supports g, layer g x = layer g v → x = v) ∨
      (∀ x ∈ supports h, layer h x = layer h v → x = v))
    (select : J → Fin l) :
    HalfSixJointIncidenceCover paths (ownerSupportLayerMask owner layer mask select) := by
  have confined := HalfSixMotifsStayWithinOwners.of_egirth (paths := paths) owner supports
    (fun {_ _} h => on h) girth
  exact joint_cover_of_selected_layers_of_owned_motifs paths owner supports layer mask simple
    (fun {_ _} h => on h) localCover
    (confined.of_sublist simple (erasePieceIncidences_sublist paths mask)) (fun {_ _ _} h => isolate h) select

/-- Only owner pairs with a surviving local terminal conflict require
isolation at a shared vertex. The heaviest layer retains its share of the local mass. -/
theorem exists_joint_cover_of_isolating_conflicts_of_owned_motifs {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (layer : J → Fin n → Fin l) (layers : 0 < l) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (confined : HalfSixMotifsStayWithinOwners (erasePieceIncidences paths mask) owner)
    (isolate : ∀ ⦃g h v⦄, OwnerTerminalConflictAt (erasePieceIncidences paths mask) owner v g h →
      (∀ x ∈ supports g, layer g x = layer g v → x = v) ∨
      (∀ x ∈ supports h, layer h x = layer h v → x = v)) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths mask i).length) ≤
        l * (∑ i, (erasePieceIncidences paths repair i).length) := by
  classical
  let kept := erasePieceIncidences paths mask
  let rows (c : Fin l) := erasePieceIncidences paths (ownerSupportLayerMask owner layer mask (fun _ => c))
  have sub (c : Fin l) (i : Fin p) : (rows c i).Sublist (kept i) :=
    ownerSupportLayerMask_sublist paths owner layer mask (fun _ => c) i
  let mass (c : Fin l) := ∑ i, (rows c i).length
  have perRow (i : Fin p) : (∑ c, (rows c i).length) = (kept i).length := by
    let points := (kept i).toFinset
    have rowSimple (c : Fin l) : (rows c i).Nodup :=
      ((sub c i).nodup ((erasePieceIncidences_sublist paths mask i).nodup (simple i)))
    have rowPoints (c : Fin l) : (rows c i).toFinset =
        points.filter (fun v => layer (owner i) v = c) := by
      ext v
      simp only [List.mem_toFinset, mem_filter, points]
      exact ownerSupportLayerMask_mem_erased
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
  refine ⟨ownerSupportLayerMask owner layer mask (fun _ => c),
    joint_cover_of_selected_layers_of_owned_motifs paths owner supports layer mask simple
      (fun {_ _} h => on h) localCover confined (fun {_ _ _} h => isolate h) (fun _ => c), ?_⟩
  change (∑ i, (kept i).length) ≤ l * mass c
  rw [← sumMass]
  calc
    (∑ d, mass d) ≤ ∑ _d : Fin l, mass c := sum_le_sum maxMass
    _ = l * mass c := by simp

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
  have confined := HalfSixMotifsStayWithinOwners.of_egirth (paths := paths) owner supports
    (fun {_ _} h => on h) girth
  exact exists_joint_cover_of_isolating_conflicts_of_owned_motifs paths owner supports layer layers mask simple
    (fun {_ _} h => on h) localCover
    (confined.of_sublist simple (erasePieceIncidences_sublist paths mask)) (fun {_ _ _} h => isolate h)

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

/-- Removing the chosen endpoints of all actual conflicts charges exactly
their incidences in the locally repaired rows. -/
theorem exists_joint_cover_with_exact_conflict_endpoint_loss {J : Type*} {n p : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (chosen : J → Finset (Fin n))
    (hits : ∀ ⦃v g h⦄, OwnerTerminalConflictAt (erasePieceIncidences paths mask) owner v g h →
      v ∈ chosen g ∨ v ∈ chosen h) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths repair i).length) +
        (∑ i, ((erasePieceIncidences paths mask i).toFinset ∩ chosen (owner i)).card) =
        ∑ i, (erasePieceIncidences paths mask i).length := by
  classical
  let layer (g : J) (v : Fin n) : Fin (n + 1) := if v ∈ chosen g then v.succ else 0
  let repair := ownerSupportLayerMask owner layer mask (fun _ => 0)
  have isolated (g : J) (v : Fin n) (member : v ∈ chosen g) (w : Fin n)
      (equal : layer g w = layer g v) : w = v := by
    by_cases other : w ∈ chosen g
    · exact Fin.succ_injective _ (by simpa [layer, other, member] using equal)
    · simp [layer, other, member] at equal
      exact (Fin.succ_ne_zero v equal.symm).elim
  have cover : HalfSixJointIncidenceCover paths repair := by
    apply joint_cover_of_selected_conflict_layers paths owner supports layer mask simple
      (fun {_ _} h => on h) girth localCover
    intro g h v conflict
    rcases hits conflict with first | second
    · exact Or.inl (fun w _ => isolated g v first w)
    · exact Or.inr (fun w _ => isolated h v second w)
  refine ⟨repair, cover, ?_⟩
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let kept := erasePieceIncidences paths mask i
  have keptSimple := (erasePieceIncidences_sublist paths mask i).nodup (simple i)
  have repairedSimple := (ownerSupportLayerMask_sublist paths owner layer mask (fun _ => 0) i).nodup
    keptSimple
  have retained : (erasePieceIncidences paths repair i).toFinset = kept.toFinset \ chosen (owner i) := by
    ext v
    rw [List.mem_toFinset, mem_sdiff, List.mem_toFinset]
    simp [repair, ownerSupportLayerMask_mem_erased, kept, layer]
  rw [← List.toFinset_card_of_nodup repairedSimple, ← List.toFinset_card_of_nodup keptSimple]
  change (erasePieceIncidences paths repair i).toFinset.card +
    (kept.toFinset ∩ chosen (owner i)).card = kept.toFinset.card
  rw [retained]
  exact card_sdiff_add_card_inter _ _

/-- Independent choices of heaviest owner layers attain the best total mass
over all layer choices for the same supplied isolation. -/
theorem exists_optimal_owner_conflict_layer_selection {J : Type*} {n p l : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (layer : J → Fin n → Fin l) (layers : 0 < l) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (isolate : ∀ ⦃g h v⦄, OwnerTerminalConflictAt (erasePieceIncidences paths mask) owner v g h →
      (∀ x ∈ supports g, layer g x = layer g v → x = v) ∨
      (∀ x ∈ supports h, layer h x = layer h v → x = v)) :
    ∃ select,
      HalfSixJointIncidenceCover paths (ownerSupportLayerMask owner layer mask select) ∧
      ∀ other : J → Fin l,
        (∑ i, (erasePieceIncidences paths (ownerSupportLayerMask owner layer mask other) i).length) ≤
          ∑ i, (erasePieceIncidences paths (ownerSupportLayerMask owner layer mask select) i).length := by
  classical
  let retained (select : J → Fin l) (i : Fin p) :=
    (erasePieceIncidences paths (ownerSupportLayerMask owner layer mask select) i).length
  let score (g : J) (c : Fin l) := ∑ i with owner i = g, retained (fun _ => c) i
  have same (select : J → Fin l) (i : Fin p) :
      retained select i = retained (fun _ => select (owner i)) i := by
    simp only [retained, ownerSupportLayerMask_filter]
  have total (select : J → Fin l) :
      (∑ i, retained select i) = ∑ g ∈ univ.image owner, score g (select g) := by
    calc
      _ = ∑ g ∈ univ.image owner, ∑ i with owner i = g, retained select i :=
        (sum_fiberwise_of_maps_to (s := (univ : Finset (Fin p)))
          (fun i h => mem_image_of_mem owner h) (retained select)).symm
      _ = _ := by
        apply sum_congr rfl
        intro g _
        apply sum_congr rfl
        intro i iOwner
        have atOwner := (mem_filter.mp iOwner).2
        rw [same select i, atOwner]
  have nonempty : (univ : Finset (Fin l)).Nonempty := ⟨⟨0, layers⟩, mem_univ _⟩
  have existsBest (g : J) : ∃ c, ∀ other, score g other ≤ score g c := by
    obtain ⟨c, _, maximum⟩ := exists_max_image univ (score g) nonempty
    exact ⟨c, fun _ => maximum _ (mem_univ _)⟩
  choose select maximum using existsBest
  refine ⟨select, joint_cover_of_selected_conflict_layers paths owner supports layer mask simple
    (fun {_ _} present => on present) girth localCover (fun {_ _ _} conflict => isolate conflict)
    select, ?_⟩
  intro other
  change (∑ i, retained other i) ≤ ∑ i, retained select i
  rw [total other, total select]
  exact sum_le_sum (fun g _ => maximum g (other g))

/-- A chosen endpoint set for each vertex's actual conflict graph suffices.
With at most `d` chosen vertices per owner, use one singleton layer for each
chosen vertex and a common layer for the other vertices. -/
theorem exists_joint_cover_of_bounded_terminal_conflict_cover {J : Type*} {n p : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (chosen : J → Finset (Fin n)) (d : ℕ) (bounded : ∀ g, (chosen g).card ≤ d)
    (hits : ∀ ⦃v g h⦄, OwnerTerminalConflictAt (erasePieceIncidences paths mask) owner v g h →
      v ∈ chosen g ∨ v ∈ chosen h) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths mask i).length) ≤
        (d + 1) * (∑ i, (erasePieceIncidences paths repair i).length) := by
  classical
  let number (g : J) := (chosen g).equivFin
  let layer (g : J) (v : Fin n) : Fin (d + 1) := if member : v ∈ chosen g then
    (Fin.castLE (bounded g) (number g ⟨v, member⟩)).succ else 0
  have isolated (g : J) (v : Fin n) (member : v ∈ chosen g) (w : Fin n)
      (equal : layer g w = layer g v) : w = v := by
    by_cases other : w ∈ chosen g
    · have same := Fin.succ_injective _ (show
          (Fin.castLE (bounded g) (number g ⟨w, other⟩)).succ =
            (Fin.castLE (bounded g) (number g ⟨v, member⟩)).succ by
          simpa only [layer, dite_eq_left other, dite_eq_left member] using equal)
      exact congrArg Subtype.val ((number g).injective (Fin.castLE_injective _ same))
    · exact (Fin.succ_ne_zero _
        (by simpa only [layer, dite_eq_right other, dite_eq_left member] using equal.symm)).elim
  apply exists_joint_cover_of_isolating_conflicts paths owner supports layer (Nat.succ_pos d) mask simple
    (fun {_ _} h => on h) girth localCover
  intro g h v conflict
  rcases hits conflict with first | second
  · exact Or.inl (fun x _ => isolated g v first x)
  · exact Or.inr (fun x _ => isolated h v second x)

end OnlineReachabilityPreservers
