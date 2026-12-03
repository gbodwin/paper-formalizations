import OnlineReachabilityPreservers.HighGirthLayeredRepair
import Mathlib.Combinatorics.Hall.Finite

namespace OnlineReachabilityPreservers

open Finset

private abbrev SupportCell {J V : Type*} (supports : J → List V) :=
  {a : J × V // a.2 ∈ supports a.1}

private noncomputable def supportCellSlots {J V : Type*} [DecidableEq J] [DecidableEq V]
    {supports : J → List V} (d : ℕ) (a : SupportCell supports) :
    Finset ((J × Fin d) ⊕ V) :=
  (({a.val.1} : Finset J) ×ˢ univ).disjSum {a.val.2}

private theorem supportCellSlots_union {J V : Type*} [DecidableEq J] [DecidableEq V]
    {supports : J → List V} (d : ℕ) (chosen : Finset (SupportCell supports)) :
    chosen.biUnion (supportCellSlots d) =
      ((chosen.image (fun a => a.val.1)) ×ˢ (univ : Finset (Fin d))).disjSum
        (chosen.image (fun a => a.val.2)) := by
  ext a
  cases a with
  | inl slot =>
    simp only [mem_biUnion, supportCellSlots, inl_mem_disjSum, mem_product, mem_singleton,
      mem_univ, and_true, mem_image]
    constructor
    · rintro ⟨cell, member, same⟩
      exact ⟨cell, member, same.symm⟩
    · rintro ⟨cell, member, same⟩
      exact ⟨cell, member, same.symm⟩
  | inr x =>
    simp only [mem_biUnion, supportCellSlots, inr_mem_disjSum, mem_singleton, mem_image]
    constructor
    · rintro ⟨cell, member, same⟩
      exact ⟨cell, member, same.symm⟩
    · rintro ⟨cell, member, same⟩
      exact ⟨cell, member, same.symm⟩

/-- A subset of support incidences has enough owner slots and distinct vertices
when every subset of owners satisfies the same count for all its incidences. -/
private theorem supportCells_hall_of_owner_density {J V : Type*} [Fintype J] [Fintype V]
    [DecidableEq J] [DecidableEq V] (supports : J → List V) (d : ℕ)
    (density : ∀ owners : Finset J,
      (pieceIncidences supports owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (supports g).toFinset)).card)
    (chosen : Finset (SupportCell supports)) :
    chosen.card ≤ (chosen.biUnion (supportCellSlots d)).card := by
  classical
  let owners := chosen.image (fun a => a.val.1)
  let vertices := chosen.image (fun a => a.val.2)
  let neighbors := owners.biUnion (fun g => (supports g).toFinset)
  let available := pieceIncidences supports owners
  let cells := chosen.image Subtype.val
  have fits : cells ⊆ available := by
    intro a member
    obtain ⟨c, on, rfl⟩ := mem_image.mp member
    exact mem_pieceIncidences.mpr ⟨mem_image_of_mem _ on, c.property⟩
  have vertexFits : vertices ⊆ neighbors := by
    intro v member
    obtain ⟨c, on, rfl⟩ := mem_image.mp member
    exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ on, List.mem_toFinset.mpr c.property⟩
  have missing : (neighbors \ vertices).card ≤ (available \ cells).card := by
    apply card_le_card_of_surjOn Prod.snd
    intro v member
    obtain ⟨inNeighbors, absent⟩ := mem_sdiff.mp member
    obtain ⟨g, own, present⟩ := mem_biUnion.mp inNeighbors
    refine ⟨(g, v), mem_sdiff.mpr ⟨mem_pieceIncidences.mpr ⟨own, List.mem_toFinset.mp present⟩, ?_⟩, rfl⟩
    intro occurred
    obtain ⟨c, on, equal⟩ := mem_image.mp occurred
    exact absent (mem_image.mpr ⟨c, on, congrArg Prod.snd equal⟩)
  have countCells : cells.card = chosen.card := card_image_of_injective _ Subtype.val_injective
  have remainingCells := card_sdiff_add_card_eq_card fits
  have remainingVertices := card_sdiff_add_card_eq_card vertexFits
  have budget : available.card ≤ owners.card * d + neighbors.card := density owners
  rw [supportCellSlots_union, card_disjSum, card_product, card_univ, Fintype.card_fin]
  change chosen.card ≤ owners.card * d + vertices.card
  omega

/-- If every subset of owners has at most `d` times its size plus its
number of neighboring vertices in incidences, then `d+1` isolating layers
suffice. Each incidence uses either an owner slot or the sole vertex slot.
An owner slot isolates its vertex even from labels outside the counted support. -/
theorem exists_isolating_layers_on_all_labels_of_support_density {J V : Type*} [Fintype J] [Fintype V]
    [DecidableEq V]
    (supports : J → List V) (d : ℕ)
    (density : ∀ owners : Finset J,
      (pieceIncidences supports owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (supports g).toFinset)).card) :
    ∃ layer : J → V → Fin (d + 1),
      ∀ ⦃g h v⦄, g ≠ h → v ∈ supports g → v ∈ supports h →
        (∀ x, layer g x = layer g v → x = v) ∨
        (∀ x, layer h x = layer h v → x = v) := by
  classical
  obtain ⟨claim, injective, valid⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (supportCellSlots (supports := supports) d)).mp
      (supportCells_hall_of_owner_density supports d density)
  let layer (g : J) (v : V) : Fin (d + 1) :=
    if membership : v ∈ supports g then
      (claim ⟨(g, v), membership⟩).elim (fun slot => slot.2.succ) (fun _ => 0)
    else 0
  have validOwner {g v slot} {on : v ∈ supports g}
      (chosen : claim ⟨(g, v), on⟩ = .inl slot) : slot.1 = g := by
    have membership := valid ⟨(g, v), on⟩
    rw [chosen, supportCellSlots, inl_mem_disjSum] at membership
    exact mem_singleton.mp (mem_product.mp membership).1
  have validVertex {g v w} {on : v ∈ supports g}
      (chosen : claim ⟨(g, v), on⟩ = .inr w) : w = v := by
    simpa [chosen, supportCellSlots] using valid ⟨(g, v), on⟩
  have isolated {g v slot} {on : v ∈ supports g}
      (chosen : claim ⟨(g, v), on⟩ = .inl slot) :
      ∀ x, layer g x = layer g v → x = v := by
    intro x color
    have present : x ∈ supports g := by
      by_contra absent
      have impossible : (0 : Fin (d + 1)) = slot.2.succ := by
        simpa only [layer, dite_eq_right absent, dite_eq_left on, chosen, Sum.elim_inl] using color
      exact Fin.succ_ne_zero _ impossible.symm
    cases equal : claim ⟨(g, x), present⟩ with
    | inl other =>
      have sameColor : other.2.succ = slot.2.succ := by
        simpa only [layer, dite_eq_left present, dite_eq_left on, equal, chosen, Sum.elim_inl] using color
      have sameSlot := Prod.ext ((validOwner equal).trans (validOwner chosen).symm)
        (Fin.succ_injective _ sameColor)
      exact congrArg (fun a : SupportCell supports => a.val.2)
        (injective (equal.trans ((congrArg Sum.inl sameSlot).trans chosen.symm)))
    | inr other =>
      have impossible : (0 : Fin (d + 1)) = slot.2.succ := by
        simpa only [layer, dite_eq_left present, dite_eq_left on, equal, chosen, Sum.elim_inr, Sum.elim_inl]
          using color
      exact (Fin.succ_ne_zero _ impossible.symm).elim
  refine ⟨layer, ?_⟩
  intro g h v different onG onH
  cases gClaim : claim ⟨(g, v), onG⟩ with
  | inl slot => exact Or.inl (isolated gClaim)
  | inr x =>
    cases hClaim : claim ⟨(h, v), onH⟩ with
    | inl slot => exact Or.inr (isolated hClaim)
    | inr y =>
      have same := (validVertex gClaim).trans (validVertex hClaim).symm
      have cellsEqual := injective (gClaim.trans ((congrArg Sum.inr same).trans hClaim.symm))
      exact (different (congrArg (fun a : SupportCell supports => a.val.1) cellsEqual)).elim

/-- If every subset of owners has at most `d` times its size plus its
number of neighboring vertices in incidences, then `d+1` isolating layers
suffice. Each incidence uses either an owner slot or the sole vertex slot. -/
theorem exists_isolating_layers_of_support_density {J V : Type*} [Fintype J] [Fintype V]
    [DecidableEq V]
    (supports : J → List V) (d : ℕ)
    (density : ∀ owners : Finset J,
      (pieceIncidences supports owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (supports g).toFinset)).card) :
    ∃ layer : J → V → Fin (d + 1),
      ∀ ⦃g h v⦄, g ≠ h → v ∈ supports g → v ∈ supports h →
        (∀ x ∈ supports g, layer g x = layer g v → x = v) ∨
        (∀ x ∈ supports h, layer h x = layer h v → x = v) := by
  obtain ⟨layer, isolated⟩ := exists_isolating_layers_on_all_labels_of_support_density supports d density
  refine ⟨layer, ?_⟩
  intro g h v different onG onH
  rcases isolated different onG onH with first | second
  · exact Or.inl (fun x _ => first x)
  · exact Or.inr (fun x _ => second x)

/-- Bounded support widths and bounded numbers of owners at each vertex
give the owner-subset density bound by counting the two incidence fibers. -/
theorem support_density_of_bounded_degrees {J V : Type*} [Fintype J] [Fintype V]
    [DecidableEq V] (supports : J → List V) (width load d : ℕ) (positive : 0 < load)
    (ownerBound : ∀ g, (supports g).toFinset.card ≤ width)
    (vertexBound : ∀ v, (univ.filter (fun g => v ∈ supports g)).card ≤ load)
    (balance : (load - 1) * width ≤ load * d) (owners : Finset J) :
    (pieceIncidences supports owners).card ≤
      owners.card * d + (owners.biUnion (fun g => (supports g).toFinset)).card := by
  classical
  let cells := pieceIncidences supports owners
  let vertices := owners.biUnion (fun g => (supports g).toFinset)
  have rowMap : ∀ a ∈ cells, a.1 ∈ owners := fun _ h => (mem_pieceIncidences.mp h).1
  have columnMap : ∀ a ∈ cells, a.2 ∈ vertices := fun a h =>
    mem_biUnion.mpr ⟨a.1, rowMap a h, List.mem_toFinset.mpr (mem_pieceIncidences.mp h).2⟩
  have rowLimit (g : J) : (cells.filter (fun a => a.1 = g)).card ≤ width := by
    apply le_trans _ (ownerBound g)
    apply card_le_card_of_injOn Prod.snd
    · intro a h
      obtain ⟨cell, atOwner⟩ := mem_filter.mp h
      rw [← atOwner]
      exact List.mem_toFinset.mpr (mem_pieceIncidences.mp cell).2
    · intro a ha b hb same
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) same
  have columnLimit (v : V) : (cells.filter (fun a => a.2 = v)).card ≤ load := by
    apply le_trans _ (vertexBound v)
    apply card_le_card_of_injOn Prod.fst
    · intro a h
      obtain ⟨cell, atVertex⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, atVertex ▸ (mem_pieceIncidences.mp cell).2⟩
    · intro a ha b hb same
      exact Prod.ext same ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have countRows : cells.card ≤ owners.card * width := by
    rw [card_eq_sum_card_fiberwise rowMap]
    calc
      _ ≤ ∑ _g ∈ owners, width := sum_le_sum fun g _ => rowLimit g
      _ = _ := by simp
  have countVertices : cells.card ≤ vertices.card * load := by
    rw [card_eq_sum_card_fiberwise columnMap]
    calc
      _ ≤ ∑ _v ∈ vertices, load := sum_le_sum fun v _ => columnLimit v
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    load * cells.card = (load - 1) * cells.card + cells.card := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel positive]
    _ ≤ (load - 1) * (owners.card * width) + vertices.card * load :=
      Nat.add_le_add (Nat.mul_le_mul_left _ countRows) countVertices
    _ = owners.card * ((load - 1) * width) + vertices.card * load := by ring
    _ ≤ owners.card * (load * d) + vertices.card * load :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ balance) _
    _ = load * (owners.card * d + vertices.card) := by ring

/-- Repairing supports of incidence girth greater than six costs at most a
factor of `d+1` beyond the local repairs under the owner-subset density bound. -/
theorem exists_joint_cover_of_sparse_supports {J : Type*} [Fintype J] {n p : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (d : ℕ) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (density : ∀ owners : Finset J,
      (pieceIncidences supports owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (supports g).toFinset)).card)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths mask i).length) ≤
        (d + 1) * (∑ i, (erasePieceIncidences paths repair i).length) := by
  obtain ⟨layer, isolated⟩ := exists_isolating_layers_of_support_density supports d density
  exact exists_joint_cover_of_isolating_support_layers paths owner supports layer (Nat.succ_pos d)
    mask simple (fun {_ _} h => on h) girth localCover (fun {_ _ _} h => isolated h)

private theorem regularization_list_output_average_half_six_of_layer_retention
    {n p r l : ℕ} (paths : Fin p → List (Fin n))
    (mask repair : Finset (Fin p × Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (SourceAudit.BeforeIn paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (localMass : (∑ i, (paths i).length) ≤ r * (∑ i, (erasePieceIncidences paths mask i).length))
    (cover : HalfSixJointIncidenceCover paths repair)
    (keep : (∑ i, (erasePieceIncidences paths mask i).length) ≤
      l * (∑ i, (erasePieceIncidences paths repair i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (SourceAudit.BeforeIn clean) 6 ∧
      M ≤ (392 * l * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have split := erasePieceIncidences_mass_add_loss simple univ repair
  have remaining : (∑ i, (paths i).length) - (pieceIncidences paths univ ∩ repair).card =
      ∑ i, (erasePieceIncidences paths repair i).length := by omega
  have mass : (∑ i, (paths i).length) ≤ (l * r) *
      ((∑ i, (paths i).length) - (pieceIncidences paths univ ∩ repair).card) := by
    rw [remaining, Nat.mul_comm l r, Nat.mul_assoc]
    exact localMass.trans (Nat.mul_le_mul_left r keep)
  simpa only [← Nat.mul_assoc] using
    regularization_list_output_average_half_six_of_joint_incidence_cover
      (r := l * r) paths simple free hn hp dense long repair cover mass

/-- The owner-subset density bound turns a local retention factor of `r`
into an output-average half-six witness with loss factor `392 * (d + 1) * r`. -/
theorem regularization_list_output_average_half_six_of_sparse_supports
    {J : Type*} [Fintype J] {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (d : ℕ) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (density : ∀ owners : Finset J,
      (pieceIncidences supports owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (supports g).toFinset)).card)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (free : HalfBridgeFree (SourceAudit.BeforeIn paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (localMass : (∑ i, (paths i).length) ≤ r * (∑ i, (erasePieceIncidences paths mask i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (SourceAudit.BeforeIn clean) 6 ∧
      M ≤ (392 * (d + 1) * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨repair, cover, keep⟩ := exists_joint_cover_of_sparse_supports paths owner supports d mask
    simple (fun {_ _} h => on h) girth density localCover
  exact regularization_list_output_average_half_six_of_layer_retention paths mask repair simple
    free hn hp dense long localMass cover keep

/-- Those vertices on which an owner has an actual cross-owner terminal
conflict, as either the triangle or bridge owner, after local erasure. -/
noncomputable def ownerTerminalConflictSupports {I J V : Type*}
    [LinearOrder I] [DecidableEq V] [Fintype V] (paths : I → List V) (owner : I → J) (g : J) :
    List V := by
  classical
  exact (univ.filter fun v =>
    ∃ h, OwnerTerminalConflictAt paths owner v g h ∨ OwnerTerminalConflictAt paths owner v h g).toList

theorem mem_ownerTerminalConflictSupports {I J V : Type*}
    [LinearOrder I] [DecidableEq V] [Fintype V]
    {paths : I → List V} {owner : I → J} {g : J} {v : V} :
    v ∈ ownerTerminalConflictSupports paths owner g ↔
      ∃ h, OwnerTerminalConflictAt paths owner v g h ∨ OwnerTerminalConflictAt paths owner v h g := by
  simp [ownerTerminalConflictSupports]

/-- The incidence bound need only count vertices supporting actual conflicts
after the local repairs. Vertices shared without a conflict cost no slots. -/
theorem exists_joint_cover_of_sparse_conflicts_of_owned_motifs {J : Type*} [Fintype J] {n p : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (d : ℕ) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (confined : HalfSixMotifsStayWithinOwners (erasePieceIncidences paths mask) owner)
    (density : let conflicts := ownerTerminalConflictSupports (erasePieceIncidences paths mask) owner
      ∀ owners : Finset J, (pieceIncidences conflicts owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (conflicts g).toFinset)).card) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths mask i).length) ≤
        (d + 1) * (∑ i, (erasePieceIncidences paths repair i).length) := by
  let conflicts := ownerTerminalConflictSupports (erasePieceIncidences paths mask) owner
  obtain ⟨layer, isolated⟩ := exists_isolating_layers_on_all_labels_of_support_density conflicts d density
  apply exists_joint_cover_of_isolating_conflicts_of_owned_motifs paths owner supports layer (Nat.succ_pos d) mask simple
    (fun {_ _} h => on h) localCover confined
  intro g h v conflict
  have onG : v ∈ conflicts g := mem_ownerTerminalConflictSupports.mpr ⟨h, Or.inl conflict⟩
  have onH : v ∈ conflicts h := mem_ownerTerminalConflictSupports.mpr ⟨g, Or.inr conflict⟩
  rcases isolated conflict.1 onG onH with first | second
  · exact Or.inl (fun x _ => first x)
  · exact Or.inr (fun x _ => second x)

/-- The incidence bound need only count vertices supporting actual conflicts
after the local repairs. Vertices shared without a conflict cost no slots. -/
theorem exists_joint_cover_of_sparse_terminal_conflicts {J : Type*} [Fintype J] {n p : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (d : ℕ) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (density : let conflicts := ownerTerminalConflictSupports (erasePieceIncidences paths mask) owner
      ∀ owners : Finset J, (pieceIncidences conflicts owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (conflicts g).toFinset)).card) :
    ∃ repair, HalfSixJointIncidenceCover paths repair ∧
      (∑ i, (erasePieceIncidences paths mask i).length) ≤
        (d + 1) * (∑ i, (erasePieceIncidences paths repair i).length) := by
  have confined := HalfSixMotifsStayWithinOwners.of_egirth (paths := paths) owner supports
    (fun {_ _} h => on h) girth
  exact exists_joint_cover_of_sparse_conflicts_of_owned_motifs paths owner supports d mask simple
    (fun {_ _} h => on h) localCover
    (confined.of_sublist simple (erasePieceIncidences_sublist paths mask)) density

/-- Counting only actual conflicts yields an output-average half-six
witness with loss factor `392 * (d + 1) * r`. -/
theorem regularization_list_output_average_half_six_of_sparse_terminal_conflicts
    {J : Type*} [Fintype J] {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (d : ℕ) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth)
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (density : let conflicts := ownerTerminalConflictSupports (erasePieceIncidences paths mask) owner
      ∀ owners : Finset J, (pieceIncidences conflicts owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (conflicts g).toFinset)).card)
    (free : HalfBridgeFree (SourceAudit.BeforeIn paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (localMass : (∑ i, (paths i).length) ≤ r * (∑ i, (erasePieceIncidences paths mask i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (SourceAudit.BeforeIn clean) 6 ∧
      M ≤ (392 * (d + 1) * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨repair, cover, keep⟩ := exists_joint_cover_of_sparse_terminal_conflicts paths owner supports d mask
    simple (fun {_ _} h => on h) girth localCover density
  exact regularization_list_output_average_half_six_of_layer_retention paths mask repair simple
    free hn hp dense long localMass cover keep

/-- Direct confinement of the locally retained motifs and their conflict
density give an indexed output-average cleaner without support girth. -/
theorem regularization_list_output_average_half_six_of_sparse_conflicts_of_owned_motifs
    {J : Type*} [Fintype J] {n p r : ℕ}
    (paths : Fin p → List (Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (d : ℕ) (mask : Finset (Fin p × Fin n))
    (simple : ∀ i, (paths i).Nodup) (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (localCover : OwnerLocalIntervalRepair (erasePieceIncidences paths mask) owner)
    (confined : HalfSixMotifsStayWithinOwners (erasePieceIncidences paths mask) owner)
    (density : let conflicts := ownerTerminalConflictSupports (erasePieceIncidences paths mask) owner
      ∀ owners : Finset J, (pieceIncidences conflicts owners).card ≤
        owners.card * d + (owners.biUnion (fun g => (conflicts g).toFinset)).card)
    (free : HalfBridgeFree (SourceAudit.BeforeIn paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (localMass : (∑ i, (paths i).length) ≤ r * (∑ i, (erasePieceIncidences paths mask i).length)) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (SourceAudit.BeforeIn clean) 6 ∧
      M ≤ (392 * (d + 1) * r) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨repair, cover, keep⟩ := exists_joint_cover_of_sparse_conflicts_of_owned_motifs paths owner supports d mask
    simple (fun {_ _} h => on h) localCover confined density
  exact regularization_list_output_average_half_six_of_layer_retention paths mask repair simple
    free hn hp dense long localMass cover keep

end OnlineReachabilityPreservers
