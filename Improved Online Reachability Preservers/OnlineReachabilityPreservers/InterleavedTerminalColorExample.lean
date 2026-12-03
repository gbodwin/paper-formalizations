import OnlineReachabilityPreservers.HighGirthLayeredRepair

namespace OnlineReachabilityPreservers.SourceAudit

local notation "Before" => BeforeIn

private def badInterleavedOwner : Fin 7 → Fin 2 := ![0, 1, 0, 1, 0, 1, 1]
private def goodInterleavedOwner : Fin 7 → Fin 2 := ![1, 1, 0, 0, 1, 0, 1]
private def badInterleavedRows : Fin 7 → List (Fin 9) :=
  ![[2, 3], [7], [3, 4], [5, 3], [4, 2], [5, 6], [6, 3]]
private def goodInterleavedRows : Fin 7 → List (Fin 9) :=
  ![[7], [5, 3], [2, 3], [3, 4], [5, 6], [4, 2], [6, 3]]

private def badCycle :
    DirectedRowTriangle (fun i : {i : Fin 7 // badInterleavedOwner i = 0} => badInterleavedRows i.val) :=
  DirectedRowTriangle.ofSteps
    (a := ⟨2, by decide⟩) (b := ⟨4, by decide⟩) (c := ⟨0, by decide⟩)
    (x := 3) (y := 4) (z := 2)
    (by decide) (by decide) (by decide)
    (by unfold BeforeIn; decide) (by unfold BeforeIn; decide) (by unfold BeforeIn; decide)

private def badBridge :
    Bridge (Before (fun i : {i : Fin 7 // badInterleavedOwner i = 1} => badInterleavedRows i.val)) 1 :=
  threeListBridge
    (a := ⟨5, by decide⟩) (b := ⟨6, by decide⟩) (r := ⟨3, by decide⟩)
    (x := 5) (y := 6) (z := 3)
    (by decide) (by decide) (by decide)
    (by unfold BeforeIn; decide) (by unfold BeforeIn; decide) (by unfold BeforeIn; decide)

private theorem badInterleaved_conflict : OwnerTerminalConflictAt badInterleavedRows badInterleavedOwner 3 0 1 :=
  ⟨by decide, badCycle, badBridge, by decide, by decide, rfl, rfl⟩

private theorem goodTerminalStep : ∀ i x y, goodInterleavedOwner i = 1 →
    Before goodInterleavedRows i x y →
    (i = 1 ∧ x = 5 ∧ y = 3) ∨ (i = 4 ∧ x = 5 ∧ y = 6) ∨ (i = 6 ∧ x = 6 ∧ y = 3) := by
  unfold BeforeIn
  decide +kernel

private def terminalRank (v : Fin 9) : ℕ := if v = 5 then 0 else if v = 6 then 1 else 2

private theorem goodTerminal_no_cycle :
    IsEmpty (DirectedRowTriangle (fun i : {i : Fin 7 // goodInterleavedOwner i = 1} => goodInterleavedRows i.val)) := by
  refine ⟨fun cycle => ?_⟩
  have grows (i : Fin 3) : terminalRank (cycle.vertex i) < terminalRank (cycle.vertex (i+1)) := by
    rcases goodTerminalStep _ _ _ (cycle.row i).property (cycle.step i) with
      ⟨_, left, right⟩ | ⟨_, left, right⟩ | ⟨_, left, right⟩ <;> rw [left, right] <;> decide
  have a : terminalRank (cycle.vertex 0) < terminalRank (cycle.vertex 1) := grows 0
  have b : terminalRank (cycle.vertex 1) < terminalRank (cycle.vertex 2) := grows 1
  have c : terminalRank (cycle.vertex 2) < terminalRank (cycle.vertex 0) := grows 2
  omega

private theorem goodTerminal_river
    (b : Bridge (Before (fun i : {i : Fin 7 // goodInterleavedOwner i = 1} => goodInterleavedRows i.val)) 1) :
    b.river.val = 1 := by
  have s₀ := goodTerminalStep _ _ _ (b.arc 0).property (b.arcStep 0)
  have s₁ := goodTerminalStep _ _ _ (b.arc 1).property (b.arcStep 1)
  have sᵣ := goodTerminalStep _ _ _ b.river.property b.riverStep
  change ((_ = 1 ∧ b.vertex 0 = 5 ∧ b.vertex 1 = 3) ∨
    (_ = 4 ∧ b.vertex 0 = 5 ∧ b.vertex 1 = 6) ∨ (_ = 6 ∧ b.vertex 0 = 6 ∧ b.vertex 1 = 3)) at s₀
  change ((_ = 1 ∧ b.vertex 1 = 5 ∧ b.vertex 2 = 3) ∨
    (_ = 4 ∧ b.vertex 1 = 5 ∧ b.vertex 2 = 6) ∨ (_ = 6 ∧ b.vertex 1 = 6 ∧ b.vertex 2 = 3)) at s₁
  change ((b.river.val = 1 ∧ b.vertex 0 = 5 ∧ b.vertex 2 = 3) ∨
    (b.river.val = 4 ∧ b.vertex 0 = 5 ∧ b.vertex 2 = 6) ∨ (b.river.val = 6 ∧ b.vertex 0 = 6 ∧ b.vertex 2 = 3)) at sᵣ
  rcases s₀ with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    rcases s₁ with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;>
    rcases sᵣ with ⟨hr, _, _⟩ | ⟨hr, _, _⟩ | ⟨hr, _, _⟩ <;>
    simp_all

private theorem goodInterleaved_no_conflict (v : Fin 9) (g h : Fin 2) :
    ¬ OwnerTerminalConflictAt goodInterleavedRows goodInterleavedOwner v g h := by
  rintro ⟨different, cycle, bridge, _, earlier, _, _⟩
  fin_cases g <;> fin_cases h
  · exact different rfl
  · have onOwner := (cycle.row 2).property
    rw [goodTerminal_river bridge] at earlier
    have impossible : ∀ i : Fin 7, goodInterleavedOwner i = 0 → ¬ i < 1 := by decide +kernel
    exact impossible _ onOwner earlier
  · exact goodTerminal_no_cycle.false cycle
  · exact different rfl

/-- Two genuinely interleaved arrival orders with the same local lists
can require different numbers of labels over the shared vertex. -/
theorem interleaved_terminal_palette_depends_on_order :
    ownerTerminalChromaticCopies badInterleavedRows badInterleavedOwner 3 = 2 ∧
      ownerTerminalChromaticCopies goodInterleavedRows goodInterleavedOwner 3 = 1 := by
  constructor
  · apply le_antisymm
    · exact ownerTerminalChromaticCopies_le ⟨by decide, id, fun {_ _} hit => hit.1⟩
    · by_contra! small
      obtain ⟨positive, color, separates⟩ :=
        ownerTerminalChromaticCopies_spec badInterleavedRows badInterleavedOwner 3
      have colors : Subsingleton (Fin (ownerTerminalChromaticCopies badInterleavedRows badInterleavedOwner 3)) := by
        have one : ownerTerminalChromaticCopies badInterleavedRows badInterleavedOwner 3 = 1 := by omega
        rw [one]
        infer_instance
      exact separates badInterleaved_conflict (colors.allEq _ _)
  · apply le_antisymm
    · exact ownerTerminalChromaticCopies_le ⟨by decide, fun _ => 0,
        fun {g h} hit => (goodInterleaved_no_conflict 3 g h hit).elim⟩
    · exact (ownerTerminalChromaticCopies_spec goodInterleavedRows goodInterleavedOwner 3).1


private def badCoreRow : Fin 7 → Fin 6 := ![0, 0, 1, 3, 2, 4, 5]
private def goodCoreRow : Fin 7 → Fin 6 := ![0, 3, 0, 1, 4, 2, 5]

private def projectToCore (g : Fin 2) (v : Fin 9) : Fin 5 :=
  if g = 0 then Fin.ofNat 5 v.val else ![0, 0, 0, 2, 0, 0, 1, 3, 4] v

private theorem local_interval_of_core {p : ℕ} {paths : Fin p → List (Fin 9)} {owner : Fin p → Fin 2}
    (encode : Fin p → Fin 6)
    (increasing : ∀ i j, owner i = owner j → i < j → encode i < encode j)
    (steps : ∀ i x y, Before paths i x y →
      Before benignHalfSixTriangleRows (encode i) (projectToCore (owner i) x) (projectToCore (owner i) y)) :
    ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : Fin p // owner i = g} => paths i.val) := by
  intro g
  have strict : StrictMono (fun i : {i : Fin p // owner i = g} => encode i.val) :=
    fun i j earlier => increasing i.val j.val (i.property.trans j.property.symm) earlier
  have coreSafe := (halfSixJointIncidenceCover_erased_properties benignHalfSixTriangleRows (by decide) ∅
    benignHalfSixTriangleRows_cross_support_empty_cover_fails.2.1).2
  have eraseNone : erasePieceIncidences benignHalfSixTriangleRows ∅ = benignHalfSixTriangleRows := by
    funext i
    simp [erasePieceIncidences]
  rw [eraseNone] at coreSafe
  apply coreSafe.of_projection (OrderEmbedding.ofStrictMono _ strict) (projectToCore g)
  intro i x y edge
  change Before benignHalfSixTriangleRows (encode i.val) (projectToCore g x) (projectToCore g y)
  simpa only [i.property] using steps i.val x y edge

private theorem badInterleaved_local : ∀ g,
    HalfSixIntervalTrianglesSafe (fun i : {i : Fin 7 // badInterleavedOwner i = g} => badInterleavedRows i.val) :=
  local_interval_of_core badCoreRow (by decide +kernel) (by unfold BeforeIn; decide +kernel)

private theorem goodInterleaved_local : ∀ g,
    HalfSixIntervalTrianglesSafe (fun i : {i : Fin 7 // goodInterleavedOwner i = g} => goodInterleavedRows i.val) :=
  local_interval_of_core goodCoreRow (by decide +kernel) (by unfold BeforeIn; decide +kernel)

private theorem interleaved_girth : (6:ℕ∞) < (pathIncidenceGraph crossTerminalSupports).egirth := by
  rw [benignHalfSixTriangleRows_cross_support_empty_cover_fails.1]
  exact ENat.natCast_lt_top _

private theorem halfFree_of_core {paths : Fin 7 → List (Fin 9)} {owner : Fin 7 → Fin 2}
    (encode : Fin 7 → Fin 6)
    (increasing : ∀ i j, owner i = owner j → i < j → encode i < encode j)
    (on : ∀ i v, v ∈ paths i → v ∈ crossTerminalSupports (owner i))
    (recover : ∀ i x y, Before paths i x y →
      crossTerminalEmbed (owner i) (projectToCore (owner i) x) = x ∧
      crossTerminalEmbed (owner i) (projectToCore (owner i) y) = y)
    (steps : ∀ i x y, Before paths i x y →
      Before benignHalfSixTriangleRows (encode i) (projectToCore (owner i) x) (projectToCore (owner i) y))
    (cutoff : ℕ) : HalfBridgeFree (Before paths) cutoff := by
  apply (halfBridgeFree_iff_on_owners_of_egirth paths owner crossTerminalSupports cutoff
    (fun {i v} => on i v) ?_).mpr
  · intro g k size bridge earlier
    have strict : StrictMono (fun i : {i : Fin 7 // owner i = g} => encode i.val) :=
      fun i j edge => increasing i.val j.val (i.property.trans j.property.symm) edge
    have projectStep (i : {i : Fin 7 // owner i = g}) (x y : Fin 9) (edge : Before paths i.val x y) :
        Before benignHalfSixTriangleRows (encode i.val) (projectToCore g x) (projectToCore g y) := by
      simpa only [i.property] using steps i.val x y edge
    have reflectStep (i : {i : Fin 7 // owner i = g}) (x y : Fin 9) (edge : Before paths i.val x y) :
        crossTerminalEmbed g (projectToCore g x) = x ∧ crossTerminalEmbed g (projectToCore g y) = y := by
      simpa only [i.property] using recover i.val x y edge
    have reflectVertex (j : Fin (k + 2)) :
        crossTerminalEmbed g (projectToCore g (bridge.vertex j)) = bridge.vertex j :=
      Fin.lastCases (reflectStep _ _ _ bridge.riverStep).2
        (fun i => (reflectStep _ _ _ (bridge.arcStep i)).1) j
    let base : Bridge (Before benignHalfSixTriangleRows) k :=
      { vertex := projectToCore g ∘ bridge.vertex
        arc := fun j => encode (bridge.arc j).val
        river := encode bridge.river.val
        distinctVertices := fun i j eq => bridge.distinctVertices
          ((reflectVertex i).symm.trans ((congrArg (crossTerminalEmbed g) eq).trans (reflectVertex j)))
        distinctArcs := strict.injective.comp bridge.distinctArcs
        river_ne_arc := fun i eq => bridge.river_ne_arc i (strict.injective eq)
        riverStep := projectStep _ _ _ bridge.riverStep
        arcStep := fun j => projectStep _ _ _ (bridge.arcStep j) }
    exact benignHalfSixTriangleRows_halfFree cutoff size base (strict earlier)
  · rw [benignHalfSixTriangleRows_cross_support_empty_cover_fails.1]
    exact ENat.natCast_lt_top _

/-- Both interleavings exclude half bridges at every cutoff. -/
theorem interleaved_terminal_rows_halfFree (cutoff : ℕ) :
    HalfBridgeFree (Before badInterleavedRows) cutoff ∧
      HalfBridgeFree (Before goodInterleavedRows) cutoff := by
  constructor
  · exact halfFree_of_core (owner := badInterleavedOwner) badCoreRow (by decide +kernel) (by decide +kernel)
      (by unfold BeforeIn; decide +kernel) (by unfold BeforeIn; decide +kernel) cutoff
  · exact halfFree_of_core (owner := goodInterleavedOwner) goodCoreRow (by decide +kernel) (by decide +kernel)
      (by unfold BeforeIn; decide +kernel) (by unfold BeforeIn; decide +kernel) cutoff

private theorem cover_of_no_terminal_conflicts
    (paths : Fin 7 → List (Fin 9)) (owner : Fin 7 → Fin 2)
    (simple : ∀ i, (paths i).Nodup)
    (on : ∀ i v, v ∈ paths i → v ∈ crossTerminalSupports (owner i))
    (localSafe : ∀ g,
      HalfSixIntervalTrianglesSafe (fun i : {i : Fin 7 // owner i = g} => paths i.val))
    (few : ∀ i j : Fin 7, i ≠ j → ((paths i).toFinset ∩ (paths j).toFinset).card ≤ 1)
    (noConflict : ∀ v g h, ¬ OwnerTerminalConflictAt paths owner v g h) :
    HalfSixIntervalTrianglesSafe paths ∧
      ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → x = y := by
  have safe := (ownerRelabeling_interval_safe_iff_terminalConflictsSeparated
    paths owner crossTerminalSupports simple (fun {i v} => on i v)
    interleaved_girth (fun _ v => v) id (fun _ _ => rfl) localSafe).mpr
    (fun {v g h} hit => (noConflict v g h hit).elim)
  change HalfSixIntervalTrianglesSafe (fun i => (paths i).map id) at safe
  refine ⟨by simpa using safe, ?_⟩
  intro i j x y ne xi xj yi yj
  exact Finset.card_le_one_iff.mp (few i j ne)
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr xi, List.mem_toFinset.mpr xj⟩)
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr yi, List.mem_toFinset.mpr yj⟩)

private theorem goodInterleaved_empty_valid : HalfSixJointIncidenceCover goodInterleavedRows ∅ := by
  have simple : ∀ i, (goodInterleavedRows i).Nodup := by decide
  obtain ⟨safe, unique⟩ := cover_of_no_terminal_conflicts goodInterleavedRows
    goodInterleavedOwner simple (by decide +kernel) goodInterleaved_local
    (by decide +kernel) goodInterleaved_no_conflict
  apply (halfSixJointIncidenceCover_iff_erased_properties goodInterleavedRows simple ∅).mpr
  have erased : erasePieceIncidences goodInterleavedRows ∅ = goodInterleavedRows := by
    funext i
    simp [erasePieceIncidences]
  rw [erased]
  exact ⟨fun {i j x y} => @unique i j x y, safe⟩

private theorem badInterleaved_empty_invalid : ¬ HalfSixJointIncidenceCover badInterleavedRows ∅ := by
  intro cover
  have simple : ∀ i, (badInterleavedRows i).Nodup := by decide
  have safe := (halfSixJointIncidenceCover_erased_properties badInterleavedRows simple ∅ cover).2
  have eq : erasePieceIncidences badInterleavedRows ∅ = badInterleavedRows := by
    funext i
    simp [erasePieceIncidences]
  have equal : (fun i => (badInterleavedRows i).map id) = badInterleavedRows := by simp
  rw [eq,← equal] at safe
  exact ownerTerminalConflictsSeparated_of_interval_safe badInterleavedRows badInterleavedOwner
    (fun _ v => v) simple (fun _ => Function.injective_id) safe badInterleaved_conflict rfl

private def ownerRowsInOrder (paths : Fin 7 → List (Fin 9)) (owner : Fin 7 → Fin 2) (g : Fin 2) :
    List (List (Fin 9)) :=
  (List.finRange 7).filterMap fun i => if owner i = g then some (paths i) else none

/-- The local rows are identical in the two interleavings. The empty
mask is globally valid in exactly one of the two arrival orders. -/
theorem interleaved_terminal_empty_cover_depends_on_order :
    (∀ g, ownerRowsInOrder badInterleavedRows badInterleavedOwner g=
      ownerRowsInOrder goodInterleavedRows goodInterleavedOwner g) ∧
    ¬ Monotone badInterleavedOwner ∧ ¬ Monotone goodInterleavedOwner ∧
    HalfSixJointIncidenceCover goodInterleavedRows ∅ ∧
    ¬ HalfSixJointIncidenceCover badInterleavedRows ∅ := by
  refine ⟨by decide +kernel,?_,?_, goodInterleaved_empty_valid, badInterleaved_empty_invalid⟩
  · intro mono
    exact (by decide : ¬ badInterleavedOwner 1 ≤ badInterleavedOwner 2) (mono (by decide : (1:Fin 7) ≤ 2))
  · intro mono
    exact (by decide : ¬ goodInterleavedOwner 1 ≤ goodInterleavedOwner 2) (mono (by decide : (1:Fin 7) ≤ 2))

private def repairedInterleavedRows : Fin 7 → List (Fin 9) :=
  ![[2, 3], [7], [3, 4], [5], [4, 2], [5, 6], [6, 3]]

private def interleavedTerminalMask : Finset (Fin 7 × Fin 9) := {(3, 3)}

private theorem eraseInterleavedTerminal :
    erasePieceIncidences badInterleavedRows interleavedTerminalMask = repairedInterleavedRows := by
  funext i
  fin_cases i <;> simp [erasePieceIncidences, interleavedTerminalMask, badInterleavedRows,
    repairedInterleavedRows]

private theorem repairedTerminalRows : ∀ i x y, badInterleavedOwner i = 1 →
    Before repairedInterleavedRows i x y → i = 5 ∨ i = 6 := by
  unfold BeforeIn
  decide +kernel

private theorem not_three_terminal_rows (i j k : Fin 7)
    (hi : i = 5 ∨ i = 6) (hj : j = 5 ∨ j = 6) (hk : k = 5 ∨ k = 6)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp_all

private theorem repairedInterleaved_no_conflict (v : Fin 9) (g h : Fin 2) :
    ¬ OwnerTerminalConflictAt repairedInterleavedRows badInterleavedOwner v g h := by
  rintro ⟨different, cycle, bridge, _, _, _, _⟩
  fin_cases g <;> fin_cases h
  · exact different rfl
  · exact not_three_terminal_rows _ _ _
      (repairedTerminalRows _ _ _ bridge.river.property bridge.riverStep)
      (repairedTerminalRows _ _ _ (bridge.arc 0).property (bridge.arcStep 0))
      (repairedTerminalRows _ _ _ (bridge.arc 1).property (bridge.arcStep 1))
      (fun eq => bridge.river_ne_arc 0 (Subtype.ext eq))
      (fun eq => bridge.river_ne_arc 1 (Subtype.ext eq))
      (fun eq => bridge.distinctArcs.ne (by decide : (0 : Fin 2) ≠ 1) (Subtype.ext eq))
  · exact not_three_terminal_rows _ _ _
      (repairedTerminalRows _ _ _ (cycle.row 0).property (cycle.step 0))
      (repairedTerminalRows _ _ _ (cycle.row 1).property (cycle.step 1))
      (repairedTerminalRows _ _ _ (cycle.row 2).property (cycle.step 2))
      (fun eq => cycle.distinctRows.ne (by decide : (0 : Fin 3) ≠ 1) (Subtype.ext eq))
      (fun eq => cycle.distinctRows.ne (by decide : (0 : Fin 3) ≠ 2) (Subtype.ext eq))
      (fun eq => cycle.distinctRows.ne (by decide : (1 : Fin 3) ≠ 2) (Subtype.ext eq))
  · exact different rfl

private theorem interleavedTerminalMask_valid : HalfSixJointIncidenceCover badInterleavedRows
    interleavedTerminalMask := by
  have localSafe := local_interval_of_core (paths := repairedInterleavedRows)
    (owner := badInterleavedOwner) badCoreRow (by decide +kernel) (by unfold BeforeIn; decide +kernel)
  obtain ⟨safe, unique⟩ := cover_of_no_terminal_conflicts repairedInterleavedRows
    badInterleavedOwner (by decide) (by decide +kernel) localSafe (by decide +kernel)
    repairedInterleaved_no_conflict
  apply (halfSixJointIncidenceCover_iff_erased_properties badInterleavedRows
    (by decide) interleavedTerminalMask).mpr
  rw [eraseInterleavedTerminal]
  exact ⟨fun {i j x y} => @unique i j x y, safe⟩

/-- For the same owner-local row lists, one interleaving permits all
13 incidences while the other permits at most 12. Both optima are attained. -/
theorem interleaved_terminal_optimal_mass_depends_on_order :
    (∃ mask, HalfSixJointIncidenceCover goodInterleavedRows mask ∧
      (∑ i, (erasePieceIncidences goodInterleavedRows mask i).length) = 13) ∧
    (∀ mask, HalfSixJointIncidenceCover goodInterleavedRows mask →
      (∑ i, (erasePieceIncidences goodInterleavedRows mask i).length) ≤ 13) ∧
    (∃ mask, HalfSixJointIncidenceCover badInterleavedRows mask ∧
      (∑ i, (erasePieceIncidences badInterleavedRows mask i).length) = 12) ∧
    (∀ mask, HalfSixJointIncidenceCover badInterleavedRows mask →
      (∑ i, (erasePieceIncidences badInterleavedRows mask i).length) ≤ 12) := by
  have goodMass : (∑ i, (goodInterleavedRows i).length) = 13 := by decide +kernel
  refine ⟨⟨∅, goodInterleaved_empty_valid, by simpa [erasePieceIncidences] using goodMass⟩, ?_,
    ⟨interleavedTerminalMask, interleavedTerminalMask_valid, ?_⟩, ?_⟩
  · intro mask _
    rw [← goodMass]
    exact Finset.sum_le_sum fun i _ => (erasePieceIncidences_sublist goodInterleavedRows mask i).length_le
  · rw [eraseInterleavedTerminal]
    decide +kernel
  · intro mask valid
    have simple : ∀ i, (badInterleavedRows i).Nodup := by decide
    have sourceMass : (∑ i, (badInterleavedRows i).length) = 13 := by decide +kernel
    have loss := erasePieceIncidences_mass_add_loss simple Finset.univ mask
    have positive : 0 < (pieceIncidences badInterleavedRows Finset.univ ∩ mask).card := by
      by_contra! zero
      have noHits := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero zero)
      have restricted := valid.restrict_support simple
      rw [Finset.inter_comm, noHits] at restricted
      exact badInterleaved_empty_invalid restricted
    omega

private def interleavedOwnerLayers (g : Fin 2) (v : Fin 9) : Fin 2 :=
  if g = 1 ∨ v = 3 then 1 else 0

private def interleavedOwnerLayerMass (select : Fin 2 → Fin 2) : ℕ :=
  ∑ i, ((badInterleavedRows i).filter (fun v =>
    decide (interleavedOwnerLayers (badInterleavedOwner i) v = select (badInterleavedOwner i)))).length

private theorem interleavedOwnerLayerMass_eq (select : Fin 2 → Fin 2) :
    (∑ i, (erasePieceIncidences badInterleavedRows
      (ownerSupportLayerMask badInterleavedOwner interleavedOwnerLayers ∅ select) i).length) =
        interleavedOwnerLayerMass select := by
  simp only [ownerSupportLayerMask_filter]
  simp [erasePieceIncidences, interleavedOwnerLayerMass]

private theorem interleavedOwnerLayerCover (select : Fin 2 → Fin 2) :
    HalfSixJointIncidenceCover badInterleavedRows
      (ownerSupportLayerMask badInterleavedOwner interleavedOwnerLayers ∅ select) := by
  have on : ∀ i v, v ∈ badInterleavedRows i → v ∈ crossTerminalSupports (badInterleavedOwner i) :=
    by decide +kernel
  have noErase : erasePieceIncidences badInterleavedRows ∅ = badInterleavedRows := by
    funext i
    simp [erasePieceIncidences]
  apply joint_cover_of_selected_conflict_layers badInterleavedRows badInterleavedOwner
    crossTerminalSupports interleavedOwnerLayers ∅ (by decide)
    (fun {i v} => on i v) interleaved_girth ?_ ?_ select
  · rw [noErase]
    have few : ∀ i j : Fin 7, i ≠ j →
        ((badInterleavedRows i).toFinset ∩ (badInterleavedRows j).toFinset).card ≤ 1 := by
      decide +kernel
    refine ⟨?_, badInterleaved_local⟩
    intro i j x y _ ne xi xj yi yj
    exact Finset.card_le_one_iff.mp (few i j ne)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr xi, List.mem_toFinset.mpr xj⟩)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr yi, List.mem_toFinset.mpr yj⟩)
  · simp only [noErase]
    rintro g h v ⟨different, cycle, bridge, _, _, root, terminal⟩
    have shared : ∀ ⦃g h : Fin 2⦄ ⦃v : Fin 9⦄,
        g ≠ h → v ∈ crossTerminalSupports g → v ∈ crossTerminalSupports h → v = 3 := by
      decide +kernel
    have rootMem := on _ _ (cycle.step 0).1
    rw [(cycle.row 0).property, root] at rootMem
    have terminalMem := on _ _ bridge.riverStep.2.1
    change bridge.vertex 2 ∈ crossTerminalSupports (badInterleavedOwner bridge.river.val) at terminalMem
    rw [bridge.river.property, terminal] at terminalMem
    rw [shared different rootMem terminalMem]
    have singleton : ∀ x : Fin 9, interleavedOwnerLayers 0 x = interleavedOwnerLayers 0 3 → x = 3 :=
      by decide +kernel
    fin_cases g <;> fin_cases h
    · exact (different rfl).elim
    · exact Or.inl (fun x _ => singleton x)
    · exact Or.inr (fun x _ => singleton x)
    · exact (different rfl).elim

/-- In these fixed two layers, the best shared choice retains nine
incidences, whereas independent choices can keep eleven. -/
theorem interleaved_terminal_owner_layers_improve_mass :
    (∀ c : Fin 2, (∑ i, (erasePieceIncidences badInterleavedRows
      (ownerSupportLayerMask badInterleavedOwner interleavedOwnerLayers ∅ (fun _ => c)) i).length) ≤ 9) ∧
    (∑ i, (erasePieceIncidences badInterleavedRows
      (ownerSupportLayerMask badInterleavedOwner interleavedOwnerLayers ∅ (fun _ => 1)) i).length) = 9 ∧
    (∀ select : Fin 2 → Fin 2, (∑ i, (erasePieceIncidences badInterleavedRows
      (ownerSupportLayerMask badInterleavedOwner interleavedOwnerLayers ∅ select) i).length) ≤ 11) ∧
    HalfSixJointIncidenceCover badInterleavedRows
      (ownerSupportLayerMask badInterleavedOwner interleavedOwnerLayers ∅ id) ∧
    (∑ i, (erasePieceIncidences badInterleavedRows
      (ownerSupportLayerMask badInterleavedOwner interleavedOwnerLayers ∅ id) i).length) = 11 := by
  simp only [interleavedOwnerLayerMass_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    interleavedOwnerLayerCover id, by decide +kernel⟩

private def paddedInterleavedOwner : Fin 8 → Fin 2 := ![0, 1, 0, 1, 0, 1, 1, 0]

private def paddedInterleavedRows : Fin 8 → List (Fin 9) :=
  ![[2, 3], [7], [3, 4], [5, 3], [4, 2], [5, 6], [6, 3], [7]]

private def paddedInterleavedCoreRow : Fin 8 → Fin 6 := ![0, 0, 1, 3, 2, 4, 5, 3]

private def paddedInterleavedOldRow (i : Fin 8) : Fin 7 := Fin.ofNat 7 i.val

private theorem paddedInterleaved_steps : ∀ i x y, Before paddedInterleavedRows i x y →
    i.val < 7 ∧ Before badInterleavedRows (paddedInterleavedOldRow i) x y := by
  unfold BeforeIn
  decide +kernel

private theorem paddedInterleaved_old_injective {i j : Fin 8} (hi : i.val < 7) (hj : j.val < 7)
    (equal : paddedInterleavedOldRow i = paddedInterleavedOldRow j) : i = j := by
  apply Fin.ext
  have values := congrArg Fin.val equal
  simpa [paddedInterleavedOldRow, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using values

private theorem paddedInterleaved_owner_agrees : ∀ i, i.val < 7 →
    badInterleavedOwner (paddedInterleavedOldRow i) = paddedInterleavedOwner i := by
  decide +kernel

private theorem paddedInterleaved_unique : ∀ ⦃i j x y⦄, i ≠ j →
    x ∈ paddedInterleavedRows i → x ∈ paddedInterleavedRows j →
    y ∈ paddedInterleavedRows i → y ∈ paddedInterleavedRows j → x = y := by
  have few : ∀ i j : Fin 8, i ≠ j →
      ((paddedInterleavedRows i).toFinset ∩ (paddedInterleavedRows j).toFinset).card ≤ 1 := by
    decide +kernel
  intro i j x y different xi xj yi yj
  exact Finset.card_le_one_iff.mp (few i j different)
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr xi, List.mem_toFinset.mpr xj⟩)
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr yi, List.mem_toFinset.mpr yj⟩)

private theorem paddedInterleaved_confined :
    HalfSixMotifsStayWithinOwners paddedInterleavedRows paddedInterleavedOwner := by
  have on : ∀ i v, v ∈ badInterleavedRows i → v ∈ crossTerminalSupports (badInterleavedOwner i) :=
    by decide +kernel
  have original := HalfSixMotifsStayWithinOwners.of_egirth (paths := badInterleavedRows)
    badInterleavedOwner crossTerminalSupports (fun {i v} => on i v) interleaved_girth
  constructor
  · intro i j x y distinct xi xj yi yj
    by_cases same : i = j
    · exact congrArg paddedInterleavedOwner same
    · exact (distinct (paddedInterleaved_unique same xi xj yi yj)).elim
  · intro b k
    have river := paddedInterleaved_steps _ _ _ b.riverStep
    have arcs (i : Fin 2) := paddedInterleaved_steps _ _ _ (b.arcStep i)
    let projected : Bridge (Before badInterleavedRows) 1 :=
      { vertex := b.vertex
        arc := paddedInterleavedOldRow ∘ b.arc
        river := paddedInterleavedOldRow b.river
        distinctVertices := b.distinctVertices
        distinctArcs := fun i j eq =>
          b.distinctArcs (paddedInterleaved_old_injective (arcs i).1 (arcs j).1 eq)
        river_ne_arc := fun i eq => b.river_ne_arc i
          (paddedInterleaved_old_injective river.1 (arcs i).1 eq)
        riverStep := river.2
        arcStep := fun i => (arcs i).2 }
    exact (paddedInterleaved_owner_agrees _ (arcs k).1).symm.trans
      ((original.bridges projected k).trans (paddedInterleaved_owner_agrees _ river.1))
  · intro c k
    have steps (i : Fin 3) := paddedInterleaved_steps _ _ _ (c.step i)
    let projected : DirectedRowTriangle badInterleavedRows :=
      { row := paddedInterleavedOldRow ∘ c.row
        distinctRows := fun i j eq =>
          c.distinctRows (paddedInterleaved_old_injective (steps i).1 (steps j).1 eq)
        vertex := c.vertex
        step := fun i => (steps i).2 }
    exact (paddedInterleaved_owner_agrees _ (steps k).1).symm.trans
      ((original.triangles projected k).trans (paddedInterleaved_owner_agrees _ (steps 2).1))

/-- Adjoining a singleton row makes girth above four impossible for these
owners. The actual motifs still permit a joint-cover erasure of mass twelve. -/
theorem interleaved_terminal_repair_with_unavoidable_short_support_cycle :
    (∀ supports : Fin 2 → List (Fin 9),
      (∀ i v, v ∈ paddedInterleavedRows i → v ∈ supports (paddedInterleavedOwner i)) →
        (pathIncidenceGraph supports).egirth ≤ 4) ∧
      ∃ mask, HalfSixJointIncidenceCover paddedInterleavedRows mask ∧
        (∑ i, (erasePieceIncidences paddedInterleavedRows mask i).length) = 12 := by
  constructor
  · intro supports covered
    apply le_of_not_gt
    intro girth
    have atZero3 : (3 : Fin 9) ∈ supports 0 := covered 0 3 (by decide)
    have atOne3 : (3 : Fin 9) ∈ supports 1 := covered 3 3 (by decide)
    have atZero7 : (7 : Fin 9) ∈ supports 0 := covered 7 7 (by decide)
    have atOne7 : (7 : Fin 9) ∈ supports 1 := covered 1 7 (by decide)
    exact (by decide : (3 : Fin 9) ≠ 7)
      (pathIncidenceGraph_unique_intersections_of_egirth girth
        (by decide : (0 : Fin 2) ≠ 1) atZero3 atOne3 atZero7 atOne7)
  · let supports : Fin 2 → List (Fin 9) := fun g => 7 :: crossTerminalSupports g
    have covered : ∀ i v, v ∈ paddedInterleavedRows i → v ∈ supports (paddedInterleavedOwner i) :=
      by decide +kernel
    have noErase : erasePieceIncidences paddedInterleavedRows ∅ = paddedInterleavedRows := by
      funext i
      simp [erasePieceIncidences]
    let mask := ownerSupportLayerMask paddedInterleavedOwner interleavedOwnerLayers ∅ id
    refine ⟨mask, ?_, ?_⟩
    · apply joint_cover_of_selected_layers_of_owned_motifs paddedInterleavedRows paddedInterleavedOwner
        supports interleavedOwnerLayers ∅ (by decide) (fun {i v} => covered i v) ?_ ?_ ?_ id
      · rw [noErase]
        exact ⟨fun {i j x y} _ => @paddedInterleaved_unique i j x y,
          local_interval_of_core paddedInterleavedCoreRow (by decide +kernel) (by unfold BeforeIn; decide +kernel)⟩
      · simpa only [noErase] using paddedInterleaved_confined
      · simp only [noErase]
        rintro g h v ⟨different, cycle, bridge, _, _, root, terminal⟩
        have singleton : ∀ x : Fin 9, interleavedOwnerLayers 0 x = interleavedOwnerLayers 0 3 → x = 3 :=
          by decide +kernel
        have onOld : ∀ i x y, Before paddedInterleavedRows i x y →
          x ∈ crossTerminalSupports (paddedInterleavedOwner i) ∧
            y ∈ crossTerminalSupports (paddedInterleavedOwner i) := by
          unfold BeforeIn
          decide +kernel
        have left := (onOld _ _ _ (cycle.step 0)).1
        rw [(cycle.row 0).property, root] at left
        have right := (onOld _ _ _ bridge.riverStep).2
        change bridge.vertex 2 ∈ crossTerminalSupports (paddedInterleavedOwner bridge.river.val) at right
        rw [bridge.river.property, terminal] at right
        have shared : ∀ ⦃g h : Fin 2⦄ ⦃v : Fin 9⦄, g ≠ h →
          v ∈ crossTerminalSupports g → v ∈ crossTerminalSupports h → v = 3 := by decide +kernel
        rw [shared different left right]
        fin_cases g <;> fin_cases h
        · exact (different rfl).elim
        · exact Or.inl (fun x _ => singleton x)
        · exact Or.inr (fun x _ => singleton x)
        · exact (different rfl).elim
    · simp only [mask, ownerSupportLayerMask_filter, noErase]
      decide +kernel

end OnlineReachabilityPreservers.SourceAudit
