import OnlineReachabilityPreservers.HighGirthRankedCoverOptimization

/-! Exact and certified mass improvements in a padded two-copy template. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => BeforeIn

private def singletonPaddedRows : Fin 8 → List (Fin 5) :=
  ![[2,3],[3,4],[4,2],[0,2],[0,1],[1,2],[2],[3]]

private def singletonMask : Finset (Fin 8 × Fin 5) := {(6,2),(7,3)}

private def singletonPaddedKeptRows : Fin 8 → List (Fin 5) :=
  ![[2,3],[3,4],[4,2],[0,2],[0,1],[1,2],[],[]]

private theorem singletonPaddedSimple : ∀ i, (singletonPaddedRows i).Nodup := by decide

private theorem singletonPaddedErased :
    erasePieceIncidences singletonPaddedRows singletonMask=singletonPaddedKeptRows := by
  funext i
  fin_cases i <;> simp [erasePieceIncidences,singletonPaddedRows,singletonMask,singletonPaddedKeptRows]

private def singletonCoreRow (i : Fin 8) : Fin 6 :=
  ⟨i.val%6,Nat.mod_lt _ (by decide)⟩

private theorem singletonCoreRow_inj {i j : Fin 8} (hi : i.val<6) (hj : j.val<6)
    (equal : singletonCoreRow i=singletonCoreRow j) : i=j := by
  apply Fin.ext
  simpa [singletonCoreRow,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val equal

private theorem singletonCoreRow_lt {i j : Fin 8} (hi : i.val<6) (hj : j.val<6) (before : i<j) :
    singletonCoreRow i<singletonCoreRow j := by
  change i.val%6<j.val%6
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
  exact before

private theorem singletonCoreRows_before : ∀ i x y, Before singletonPaddedRows i x y →
    i.val<6 ∧ Before benignHalfSixTriangleRows (singletonCoreRow i) x y := by
  unfold BeforeIn
  decide +kernel

private theorem singletonMasked_before {mask : Finset (Fin 8 × Fin 5)} {i x y}
    (step : Before (erasePieceIncidences singletonPaddedRows mask) i x y) :
    i.val<6 ∧ Before benignHalfSixTriangleRows (singletonCoreRow i) x y :=
  singletonCoreRows_before i x y (listBefore_of_sublist (singletonPaddedSimple i)
    (erasePieceIncidences_sublist singletonPaddedRows mask i) step)

private theorem singletonKept_lift : ∀ i x y, Before benignHalfSixTriangleRows i x y →
    Before singletonPaddedKeptRows (Fin.castAdd 2 i) x y := by
  unfold BeforeIn
  decide +kernel

private def singletonCoreBridge {paths : Fin 8 → List (Fin 5)}
    (project : ∀ {i x y}, Before paths i x y → i.val<6 ∧ Before benignHalfSixTriangleRows (singletonCoreRow i) x y)
    {k : ℕ} (b : Bridge (Before paths) k) : Bridge (Before benignHalfSixTriangleRows) k where
  vertex := b.vertex
  arc := singletonCoreRow ∘ b.arc
  river := singletonCoreRow b.river
  distinctVertices := b.distinctVertices
  distinctArcs := fun i j eq => b.distinctArcs
    (singletonCoreRow_inj (project (b.arcStep i)).1 (project (b.arcStep j)).1 eq)
  river_ne_arc := fun i eq => b.river_ne_arc i
    (singletonCoreRow_inj (project b.riverStep).1 (project (b.arcStep i)).1 eq)
  riverStep := (project b.riverStep).2
  arcStep i := (project (b.arcStep i)).2

private def singletonCoreCycle {paths : Fin 8 → List (Fin 5)}
    (project : ∀ {i x y}, Before paths i x y → i.val<6 ∧ Before benignHalfSixTriangleRows (singletonCoreRow i) x y)
    (c : DirectedRowTriangle paths) : DirectedRowTriangle benignHalfSixTriangleRows where
  row := singletonCoreRow ∘ c.row
  distinctRows := fun i j eq => c.distinctRows
    (singletonCoreRow_inj (project (c.step i)).1 (project (c.step j)).1 eq)
  vertex := c.vertex
  step i := (project (c.step i)).2

private theorem singletonPadded_halfFree (cutoff : ℕ) :
    HalfBridgeFree (Before singletonPaddedRows) cutoff := by
  intro k allowed b earlier
  let base := singletonCoreBridge (fun {_ _ _} => singletonCoreRows_before _ _ _) b
  apply benignHalfSixTriangleRows_halfFree cutoff allowed base
  have activeArc := (singletonCoreRows_before _ _ _ (b.arcStep (Fin.last k))).1
  have activeRiver := (singletonCoreRows_before _ _ _ b.riverStep).1
  exact singletonCoreRow_lt activeArc activeRiver earlier

private theorem singletonPadded_disjoint (mask : Finset (Fin 8 × Fin 5)) :
    TemplateTerminalRolesDisjoint (erasePieceIncidences singletonPaddedRows mask) := by
  intro b c earlier equal
  let coreBridge := singletonCoreBridge (fun {_ _ _} => singletonMasked_before) b
  let coreCycle := singletonCoreCycle (fun {_ _ _} => singletonMasked_before) c
  have terminal := (benignHalfSixBridge_fields coreBridge).2.2.2
  have root : coreCycle.vertex 0=2 := equal.symm.trans terminal
  have ordered := (benignHalfSixCycle_fields _ _ _ _ _ _
    (coreCycle.step 0) (coreCycle.step 1) (coreCycle.step 2)).2 root
  have active0 := (singletonMasked_before (c.step 0)).1
  have active2 := (singletonMasked_before (c.step 2)).1
  have reversed : coreCycle.row 2<coreCycle.row 0 := by
    exact singletonCoreRow_lt active2 active0 earlier
  rw [ordered.1,ordered.2] at reversed
  exact (by decide : ¬ (2 : Fin 6)<0) reversed

private theorem singletonPadded_cover (mask : Finset (Fin 8 × Fin 5)) :
    HalfSixJointIncidenceCover singletonPaddedRows mask := by
  have rectangles : commonVertexPairRectangles singletonPaddedRows=∅ := by decide +kernel
  refine ⟨fun edge on => ?_,?_⟩
  · simp [rectangles] at on
  apply (halfSixIntervalTriangleIncidenceCover_iff_erase singletonPaddedRows singletonPaddedSimple mask).mpr
  constructor
  · intro v p
    by_contra! earlier
    exact singletonPadded_disjoint mask p.triangle (DirectedRowTriangle.ofTerminalPattern p) earlier p.terminal
  · intro b c i used
    let coreBridge := singletonCoreBridge (fun {_ _ _} => singletonMasked_before) b
    let coreCycle := singletonCoreCycle (fun {_ _ _} => singletonMasked_before) c
    have fields := benignHalfSixBridge_fields coreBridge
    have rows := (benignHalfSixCycle_fields _ _ _ _ _ _
      (coreCycle.step 0) (coreCycle.step 1) (coreCycle.step 2)).1
    have low (j : Fin 3) : coreCycle.row j<3 := by
      fin_cases j
      · exact rows.1
      · exact rows.2.1
      · exact rows.2.2
    rcases used.usesRow with river | ⟨j,arc⟩
    · have same : coreCycle.row i=coreBridge.river := congrArg singletonCoreRow river.symm
      exact (not_lt_of_ge (show (3:Fin 6)≤coreBridge.river by rw [fields.2.2.1])) (same ▸ low i)
    · have same : coreBridge.arc j=coreCycle.row i := congrArg singletonCoreRow arc
      have high : (3:Fin 6)≤coreBridge.arc j := by
        fin_cases j
        · change (3:Fin 6)≤coreBridge.arc 0
          rw [fields.1]
          decide
        · change (3:Fin 6)≤coreBridge.arc 1
          rw [fields.2.1]
          decide
      exact (not_lt_of_ge high) (same.symm ▸ low i)

private theorem singletonPadded_conflict (mask : Finset (Fin 8 × Fin 5))
    (lift : ∀ {i x y}, Before benignHalfSixTriangleRows i x y →
      Before (erasePieceIncidences singletonPaddedRows mask) (Fin.castAdd 2 i) x y) :
    terminalCollisionLabels (erasePieceIncidences singletonPaddedRows mask) crossTerminalEmbed={3} := by
  classical
  have base := benignHalfSixTriangleRows_cross_support_one_duplicate.1
  rw [← base]
  ext v
  simp only [terminalCollisionLabels,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨early,late,earlier,b,c,reverse,ends,starts⟩
    let coreBridge := singletonCoreBridge (fun {_ _ _} => singletonMasked_before) b
    let coreCycle := singletonCoreCycle (fun {_ _ _} => singletonMasked_before) c
    refine ⟨early,late,earlier,coreBridge,coreCycle,?_,ends,starts⟩
    have active0 := (singletonMasked_before (c.step 0)).1
    have active2 := (singletonMasked_before (c.step 2)).1
    exact singletonCoreRow_lt active2 active0 reverse
  · rintro ⟨early,late,earlier,b,c,reverse,ends,starts⟩
    let liftedBridge := b.mapPaths (Fin.castAdd 2) (Fin.castAdd_injective _ _) (fun _ _ _ => lift)
    let liftedCycle := c.project (Fin.castAdd 2) (Fin.castAdd_injective _ _) id (fun {_ _ _} => lift)
    exact ⟨early,late,earlier,liftedBridge,liftedCycle,reverse,ends,starts⟩

private theorem singletonKept_conflict :
    terminalCollisionLabels (erasePieceIncidences singletonPaddedRows singletonMask) crossTerminalEmbed={3} := by
  apply singletonPadded_conflict
  intro i x y step
  rw [singletonPaddedErased]
  exact singletonKept_lift i x y step

private theorem singletonPadded_degree_at_conflict :
    (occurrences (fun i => (supportTemplateRows singletonPaddedRows crossTerminalEmbed i).toFinset) 3).card=8 := by
  decide +kernel

private theorem singletonKept_degree_at_conflict :
    (occurrences (fun i => (supportTemplateRows singletonPaddedKeptRows crossTerminalEmbed i).toFinset) 3).card=6 := by
  decide +kernel

private theorem singletonPadded_local_mass : (∑ i, (singletonPaddedRows i).length)=14 := by decide +kernel
private theorem singletonKept_local_mass : (∑ i, (singletonPaddedKeptRows i).length)=12 := by decide +kernel

private theorem singletonPadded_charges :
    rankedSectionLossCharge singletonPaddedRows singletonMask crossTerminalEmbed=4 ∧
    rankedSectionRetainedLossCharge singletonPaddedRows singletonMask crossTerminalEmbed=3 := by
  classical
  constructor
  · rw [rankedSectionLossCharge_eq_of_disjoint _ _ _ (singletonPadded_disjoint singletonMask),
      singletonKept_conflict,sum_singleton,singletonPadded_degree_at_conflict]
  · rw [rankedSectionRetainedLossCharge_eq_of_disjoint _ _ _ (singletonPadded_disjoint singletonMask),
      singletonKept_conflict,sum_singleton,singletonPaddedErased,singletonKept_degree_at_conflict]

/-- The local cover removes two singleton incidences from each copy.
The unique remaining conflict has degree six after erasure and degree
eight in the input. Measuring the surviving degree certifies a mass
floor of twenty-one and yields an original-average witness. -/
theorem exists_halfSix_retained_charge_strict_example :
    ∃ (template : Fin 8 → List (Fin 5)) (mask : Finset (Fin 8 × Fin 5)),
      mask.card=2 ∧ HalfSixJointIncidenceCover template mask ∧
      (∀ cutoff, HalfBridgeFree (Before (supportTemplateRows template crossTerminalEmbed)) cutoff) ∧
      2*(∑ i, (template i).length)=28 ∧
      2*(∑ i, (erasePieceIncidences template mask i).length)=24 ∧
      rankedSectionLossCharge template mask crossTerminalEmbed=4 ∧
      rankedSectionRetainedLossCharge template mask crossTerminalEmbed=3 ∧
      terminalCollisionLabels (erasePieceIncidences template mask) crossTerminalEmbed={3} ∧
      ∃ v≤9, ∃ q≤16, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        28≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤28 ∧
        frozenListCaps 9 16 28 clean := by
  have girth := benignHalfSixTriangleRows_cross_support_empty_cover_fails.1
  have finiteGirth (k : ℕ) : (k:ℕ∞)<(pathIncidenceGraph crossTerminalSupports).egirth :=
    girth.symm ▸ ENat.natCast_lt_top _
  have on (g : Fin 2) (v : Fin 5) : crossTerminalEmbed g v∈crossTerminalSupports g :=
    List.mem_ofFn.mpr ⟨v,rfl⟩
  have free (cutoff : ℕ) : HalfBridgeFree (Before (supportTemplateRows singletonPaddedRows crossTerminalEmbed)) cutoff :=
    supportTemplateRows_halfFree _ _ _ singletonPaddedSimple (singletonPadded_halfFree cutoff) on (finiteGirth _)
  obtain ⟨older,newer⟩ := singletonPadded_charges
  have mass : 2*(∑ i, (singletonPaddedRows i).length)=28 := by rw [singletonPadded_local_mass]
  have after : 2*(∑ i, (erasePieceIncidences singletonPaddedRows singletonMask i).length)=24 := by
    rw [singletonPaddedErased,singletonKept_local_mass]
  have floor : 21+rankedSectionRetainedLossCharge singletonPaddedRows singletonMask crossTerminalEmbed≤
      2*(∑ i, (erasePieceIncidences singletonPaddedRows singletonMask i).length) := by
    rw [newer,after]
  have room : (frozenLowerPeelCharge 9 16 28:ℝ) < (21:ℝ) -
      (21:ℝ)^2/(4*(((4*28/9)*9:ℕ):ℝ))-(21:ℝ)^2/(4*(((4*28/16)*16:ℕ):ℝ)) := by
    norm_num [frozenLowerPeelCharge]
  have result := regularization_list_frozen_half_six_of_ranked_section_retained_charge
    singletonPaddedRows singletonMask crossTerminalEmbed crossTerminalSupports singletonPaddedSimple (singletonPadded_cover singletonMask)
    on (finiteGirth _) (free 6) (by decide) (by decide) (by rw [mass]; decide) (by rw [mass]; decide)
    floor (by dsimp only; rw [mass]; exact room)
  dsimp only at result
  rw [mass] at result
  exact ⟨singletonPaddedRows,singletonMask,by decide,(singletonPadded_cover singletonMask),free,mass,after,older,newer,singletonKept_conflict,result⟩

private theorem singletonPadded_unchanged :
    erasePieceIncidences singletonPaddedRows ∅=singletonPaddedRows := by
  funext i
  simp [erasePieceIncidences]

private theorem singletonPadded_lift : ∀ i x y, Before benignHalfSixTriangleRows i x y →
    Before singletonPaddedRows (Fin.castAdd 2 i) x y := by
  unfold BeforeIn
  decide +kernel

private def singletonPaddedTerminalMask : Finset (Fin 8 × Fin 5) := {(3,2)}

private theorem singletonPaddedTerminal_no_bridge :
    IsEmpty (Bridge (Before (erasePieceIncidences singletonPaddedRows singletonPaddedTerminalMask)) 1) := by
  refine ⟨fun b => ?_⟩
  let core := singletonCoreBridge (fun {_ _ _} => singletonMasked_before) b
  have fields := benignHalfSixBridge_fields core
  have river : b.river=3 :=
    singletonCoreRow_inj (singletonMasked_before b.riverStep).1 (by decide) fields.2.2.1
  have terminal : b.vertex 2=2 := fields.2.2.2
  have on := b.riverStep.2.1
  change b.vertex 2∈erasePieceIncidences singletonPaddedRows singletonPaddedTerminalMask b.river at on
  rw [river,terminal] at on
  exact (mem_erasePieceIncidences.mp on).2 (mem_singleton_self _)

private def singletonPaddedTerminalRows : Fin 8 → List (Fin 5) :=
  ![[2,3],[3,4],[4,2],[0],[0,1],[1,2],[2],[3]]

private theorem singletonPaddedTerminal_eq :
    erasePieceIncidences singletonPaddedRows singletonPaddedTerminalMask=singletonPaddedTerminalRows := by
  funext i
  fin_cases i <;> simp [erasePieceIncidences,singletonPaddedRows,singletonPaddedTerminalMask,singletonPaddedTerminalRows]

/-- A legal extra deletion can strictly improve the actual ranked-section
mass even though the supported empty mask is legal. -/
theorem exists_ranked_cover_strict_exact_mass_increase :
    ∃ (template : Fin 8 → List (Fin 5)) (mask : Finset (Fin 8 × Fin 5)),
      mask.card=1 ∧ HalfSixJointIncidenceCover template ∅ ∧
      HalfSixJointIncidenceCover template mask ∧
      (∀ cutoff, HalfBridgeFree (Before (supportTemplateRows template crossTerminalEmbed)) cutoff) ∧
      rankedSectionProjectionMass template ∅ crossTerminalEmbed=25 ∧
      rankedSectionProjectionMass template mask crossTerminalEmbed=26 ∧
      ∀ other, rankedSectionProjectionMass template other crossTerminalEmbed≤26 := by
  classical
  have before := rankedSectionProjectionMass_crossTerminal_of_one_conflict singletonPaddedRows ∅
    singletonPaddedSimple (singletonPadded_disjoint ∅) (singletonPadded_conflict ∅ (by
      intro i x y step
      rw [singletonPadded_unchanged]
      exact singletonPadded_lift i x y step))
  dsimp only at before
  rw [singletonPadded_unchanged] at before
  have arithmetic :
      min (occurrences (fun i => (singletonPaddedRows i).toFinset) 3).card
        (occurrences (fun i => (singletonPaddedRows i).toFinset) 2).card=3 ∧
      (∑ i, (singletonPaddedRows i).length)=14 := by decide +kernel
  rw [arithmetic.1,arithmetic.2] at before
  have exactEmpty : rankedSectionProjectionMass singletonPaddedRows ∅ crossTerminalEmbed=25 := by omega
  have noCollision : terminalCollisionLabels
      (erasePieceIncidences singletonPaddedRows singletonPaddedTerminalMask) crossTerminalEmbed=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨_,_,_,bridge,_,_,_,_⟩ := (mem_filter.mp member).2
    exact singletonPaddedTerminal_no_bridge.false bridge
  have free (cutoff : ℕ) : HalfBridgeFree (Before (supportTemplateRows singletonPaddedRows crossTerminalEmbed)) cutoff := by
    have girth := benignHalfSixTriangleRows_cross_support_empty_cover_fails.1
    exact supportTemplateRows_halfFree _ _ _ singletonPaddedSimple (singletonPadded_halfFree cutoff)
      (fun g v => List.mem_ofFn.mpr ⟨v,rfl⟩) (girth.symm ▸ ENat.natCast_lt_top _)
  refine ⟨singletonPaddedRows,singletonPaddedTerminalMask,by decide,singletonPadded_cover ∅,
    singletonPadded_cover singletonPaddedTerminalMask,free,exactEmpty,?_,?_⟩
  · rw [rankedSectionProjectionMass_eq_kept_mass_of_no_collision _ _ _ singletonPaddedSimple noCollision,
      singletonPaddedTerminal_eq]
    decide +kernel
  · intro other
    have upper := rankedSectionProjectionMass_le_max_empty_and_one_deletion
      singletonPaddedRows other crossTerminalEmbed singletonPaddedSimple
    rw [exactEmpty,singletonPadded_local_mass] at upper
    exact upper

end OnlineReachabilityPreservers.SourceAudit
