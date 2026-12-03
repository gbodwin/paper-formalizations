import OnlineReachabilityPreservers.HighGirthProjectedTerminalRepair

/-! Choose a joint cover by the certified mass after rank projection. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

theorem HalfSixJointIncidenceCover.mono {n p : ℕ} {paths : Fin p → List (Fin n)}
    {deleted further : Finset (Fin p × Fin n)} (cover : HalfSixJointIncidenceCover paths deleted)
    (sub : deleted⊆further) : HalfSixJointIncidenceCover paths further := by
  have bridgeAvoid {k : ℕ} {b : Bridge (SourceAudit.BeforeIn paths) k}
      (kept : b.AvoidsDeletedIncidences further) : b.AvoidsDeletedIncidences deleted :=
    ⟨⟨fun member => kept.1.1 (sub member),fun member => kept.1.2 (sub member)⟩,
      fun i => ⟨fun member => (kept.2 i).1 (sub member),fun member => (kept.2 i).2 (sub member)⟩⟩
  have cycleAvoid {c : DirectedRowTriangle paths}
      (kept : c.AvoidsDeletedIncidences further) : c.AvoidsDeletedIncidences deleted :=
    fun i => ⟨fun member => (kept i).1 (sub member),fun member => (kept i).2 (sub member)⟩
  refine ⟨?_,?_,?_⟩
  · intro edge on
    obtain ⟨ip,member⟩ := cover.1 edge on
    obtain ⟨inEdge,inOld⟩ := mem_inter.mp member
    exact ⟨ip,mem_inter.mpr ⟨inEdge,sub inOld⟩⟩
  · intro v pattern backwards causes
    exact cover.2.1 v pattern backwards ⟨bridgeAvoid causes.1,cycleAvoid causes.2⟩
  · intro b c j interval causes
    exact cover.2.2 b c j interval ⟨bridgeAvoid causes.1,cycleAvoid causes.2⟩

theorem proportional_fiber_charge_mono_copies {a b d : ℕ} (aPos : 0<a) (ordered : a≤b) :
    ((a-1)*d)/a≤((b-1)*d)/b := by
  apply (Nat.le_div_iff_mul_le (aPos.trans_le ordered)).mpr
  refine Nat.le_of_mul_le_mul_right ?_ aPos
  calc
    _ = (((a-1)*d)/a*a)*b := by ring
    _ ≤ ((a-1)*d)*b := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = a*b*d-b*d := by
      simp only [Nat.sub_mul,one_mul]
      rw [show a*d*b=a*b*d by ring, Nat.mul_comm d b]
    _ ≤ a*b*d-a*d := Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ordered) _
    _ = ((b-1)*d)*a := by
      simp only [Nat.sub_mul,one_mul]
      rw [show b*d*a=a*b*d by ring, Nat.mul_comm d a]

theorem projectSectionLossCharge_mono_copies {V : Type*} [Fintype V]
    (lower upper degree : V → ℕ) (positive : ∀ v, 0<lower v) (fit : ∀ v, lower v≤upper v) :
    projectSectionLossCharge lower degree≤projectSectionLossCharge upper degree :=
  sum_le_sum (fun v _ => proportional_fiber_charge_mono_copies (positive v) (fit v))

private theorem erasePieceIncidences_sublist_of_mask_subset {I V : Type*} [DecidableEq V]
    (paths : I → List V) {small large : Finset (I × V)} (maskSub : small⊆large) (i : I) :
    (erasePieceIncidences paths large i).Sublist (erasePieceIncidences paths small i) := by
  classical
  unfold erasePieceIncidences
  let survives (v : V) := decide ((i,v)∉large)
  have same : (paths i).filter survives=((paths i).filter (fun v => decide ((i,v)∉small))).filter survives := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    by_cases present : (i,v)∈large
    · simp [survives,present]
    · have notSmall : (i,v)∉small := fun on => present (maskSub on)
      simp [survives,present,notSmall]
  rw [same]
  exact List.filter_sublist

/-- A larger mask can only reduce the surviving-degree projection
charge, since it reduces both degrees and required copy counts. -/
theorem rankedSectionRetainedLossCharge_anti_mask {n t u m : ℕ}
    (template : Fin t → List (Fin u)) {small large : Finset (Fin t × Fin u)}
    (embed : Fin n → Fin u ↪ Fin m) (simple : ∀ i, (template i).Nodup) (maskSub : small⊆large) :
    rankedSectionRetainedLossCharge template large embed≤rankedSectionRetainedLossCharge template small embed := by
  let smaller := erasePieceIncidences template large
  let larger := erasePieceIncidences template small
  let copiesSmall := terminalRefinementCopiesAt smaller embed
  let copiesLarge := terminalRefinementCopiesAt larger embed
  let degreeSmall (v : Fin m) :=
    (occurrences (fun i => (supportTemplateRows smaller embed i).toFinset) v).card
  let degreeLarge (v : Fin m) :=
    (occurrences (fun i => (supportTemplateRows larger embed i).toFinset) v).card
  have sub (i) : (smaller i).Sublist (larger i) :=
    erasePieceIncidences_sublist_of_mask_subset template maskSub i
  have compareCopies (v) : copiesSmall v≤copiesLarge v :=
    terminalRefinementCopiesAt_le_of_sublist smaller larger embed
      (fun i => (erasePieceIncidences_sublist template small i).nodup (simple i)) sub v
  have compareDegrees (v) : degreeSmall v≤degreeLarge v := by
    apply card_le_card
    intro i present
    simp only [mem_occurrences,List.mem_toFinset] at present ⊢
    let pair := finProdFinEquiv.symm i
    exact ((sub pair.2).map (embed pair.1)).subset present
  exact (projectSectionLossCharge_mono_copies copiesSmall copiesLarge degreeSmall
    (terminalRefinementCopiesAt_pos smaller embed) compareCopies).trans
      (projectSectionLossCharge_mono_degrees copiesLarge degreeSmall degreeLarge compareDegrees)

/-- Removing every actual incidence hits every rectangle and every
terminal or interval conflict. -/
theorem halfSixJointIncidenceCover_all_incidences {n p : ℕ} (paths : Fin p → List (Fin n)) :
    HalfSixJointIncidenceCover paths (pieceIncidences paths univ) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro edge on
    have sub := commonVertexPairRectangles_support paths edge on
    obtain ⟨pair,_,placement⟩ := mem_biUnion.mp on
    obtain ⟨vertices,vOn,eq⟩ := mem_image.mp placement
    have two := (mem_powersetCard.mp vOn).2
    obtain ⟨v,member⟩ := card_pos.mp (by rw [two]; decide)
    have present : (pair.1,v)∈edge := by
      rw [← eq]
      exact mem_product.mpr ⟨mem_insert_self _ _,member⟩
    exact ⟨_,mem_inter.mpr ⟨present,sub present⟩⟩
  · intro _ pattern _ survives
    exact survives.1.1.1 (mem_pieceIncidences.mpr ⟨mem_univ _,pattern.triangle.riverStep.1⟩)
  · intro bridge _ _ _ survives
    exact survives.1.1.1 (mem_pieceIncidences.mpr ⟨mem_univ _,bridge.riverStep.1⟩)

private theorem erasePieceIncidences_inter_pieceIncidences {n p : ℕ}
    (paths : Fin p → List (Fin n)) (mask : Finset (Fin p × Fin n)) :
    erasePieceIncidences paths (mask ∩ pieceIncidences paths univ)=erasePieceIncidences paths mask := by
  classical
  funext i
  unfold erasePieceIncidences
  apply List.filter_congr
  intro v present
  have cell : (i,v)∈pieceIncidences paths univ := mem_pieceIncidences.mpr ⟨mem_univ _,present⟩
  simp [cell]

/-- Unsupported mask entries affect neither erasure nor cover validity. -/
theorem HalfSixJointIncidenceCover.restrict_support {n p : ℕ} {paths : Fin p → List (Fin n)}
    {mask : Finset (Fin p × Fin n)} (cover : HalfSixJointIncidenceCover paths mask)
    (simple : ∀ i, (paths i).Nodup) : HalfSixJointIncidenceCover paths (mask ∩ pieceIncidences paths univ) := by
  classical
  refine ⟨?_,?_⟩
  · intro edge on
    obtain ⟨cell,member⟩ := cover.1 edge on
    obtain ⟨onEdge,onMask⟩ := mem_inter.mp member
    exact ⟨cell,mem_inter.mpr ⟨onEdge,mem_inter.mpr ⟨onMask,commonVertexPairRectangles_support paths edge on onEdge⟩⟩⟩
  · apply (halfSixIntervalTriangleIncidenceCover_iff_erase paths simple _).mpr
    rw [erasePieceIncidences_inter_pieceIncidences]
    exact (halfSixIntervalTriangleIncidenceCover_iff_erase paths simple _).mp cover.2

/-- A certified floor accounts for both the surviving mass after erasure
and the cost of identifying the refined copies. -/
noncomputable def rankedSectionCertifiedMass {n t u m : ℕ} (template : Fin t → List (Fin u))
    (mask : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m) : ℕ :=
  n*(∑ i, (erasePieceIncidences template mask i).length)-rankedSectionRetainedLossCharge template mask embed

private theorem exists_jointCover_max_of_support_invariant {t u : ℕ}
    (template : Fin t → List (Fin u)) (simple : ∀ i, (template i).Nodup)
    (score : Finset (Fin t × Fin u) → ℕ)
    (invariant : ∀ mask, score (mask ∩ pieceIncidences template univ)=score mask) :
    ∃ mask⊆pieceIncidences template univ, HalfSixJointIncidenceCover template mask ∧
      ∀ other, HalfSixJointIncidenceCover template other → score other≤score mask := by
  classical
  let support := pieceIncidences template univ
  let options := support.powerset.filter (HalfSixJointIncidenceCover template)
  have present : support∈options :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),halfSixJointIncidenceCover_all_incidences template⟩
  obtain ⟨mask,on,maximal⟩ := exists_max_image options score ⟨support,present⟩
  obtain ⟨inPower,good⟩ := mem_filter.mp on
  refine ⟨mask,mem_powerset.mp inPower,good,?_⟩
  intro other valid
  have clipped : other ∩ support∈options :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,valid.restrict_support simple⟩
  exact (invariant other) ▸ maximal _ clipped

/-- A supported joint cover attains the largest certified floor among all
joint covers. -/
theorem exists_rankedSection_max_certified_mass {n t u m : ℕ}
    (template : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (simple : ∀ i, (template i).Nodup) :
    ∃ mask⊆pieceIncidences template univ, HalfSixJointIncidenceCover template mask ∧
      ∀ other, HalfSixJointIncidenceCover template other →
        rankedSectionCertifiedMass template other embed≤rankedSectionCertifiedMass template mask embed := by
  apply exists_jointCover_max_of_support_invariant template simple
  intro mask
  unfold rankedSectionCertifiedMass rankedSectionRetainedLossCharge
  rw [erasePieceIncidences_inter_pieceIncidences]

/-- The maximum certified mass is a lower bound for a single safe
projection of a supported joint cover inside the original budgets. -/
theorem exists_halfSix_ranked_section_repair_with_optimal_certificate {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (supports : Fin n → List (Fin m)) (simple : ∀ i, (template i).Nodup)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let paths := supportTemplateRows template embed
    ∃ mask⊆pieceIncidences template univ, HalfSixJointIncidenceCover template mask ∧
      ∃ repaired : Fin (n*t) → List (Fin m),
        (∀ i, (repaired i).Sublist (paths i)) ∧
        (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
          y∈repaired i → y∈repaired j → x=y) ∧
        HalfSixIntervalTrianglesSafe repaired ∧
        rankedSectionCertifiedMass template mask embed≤∑ i, (repaired i).length ∧
        (∀ other, HalfSixJointIncidenceCover template other →
          rankedSectionCertifiedMass template other embed≤rankedSectionCertifiedMass template mask embed) := by
  obtain ⟨mask,supported,cover,optimal⟩ := exists_rankedSection_max_certified_mass template embed simple
  obtain ⟨repaired,sub,unique,safe,_,_,charge,_⟩ :=
    exists_halfSix_ranked_section_repair_with_retained_loss template mask embed supports simple cover covered girth
  exact ⟨mask,supported,cover,repaired,sub,unique,safe,Nat.sub_le_iff_le_add.mpr charge,optimal⟩

/-- The exact maximum mass of a safe ranked section over all joint
covers is attained by a supported cover. -/
theorem exists_halfSix_ranked_section_repair_with_maximum_mass {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (supports : Fin n → List (Fin m)) (simple : ∀ i, (template i).Nodup)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let paths := supportTemplateRows template embed
    ∃ mask⊆pieceIncidences template univ, HalfSixJointIncidenceCover template mask ∧
      ∃ repaired : Fin (n*t) → List (Fin m),
        (∀ i, (repaired i).Sublist (paths i)) ∧
        (∀ ⦃i j x y⦄, i≠j → x∈repaired i → x∈repaired j →
          y∈repaired i → y∈repaired j → x=y) ∧
        HalfSixIntervalTrianglesSafe repaired ∧
        (∑ i, (repaired i).length)=rankedSectionProjectionMass template mask embed ∧
        (∀ other, HalfSixJointIncidenceCover template other →
          rankedSectionProjectionMass template other embed≤∑ i, (repaired i).length) ∧
        let kept := erasePieceIncidences template mask
        ∃ select : Fin m → Fin (terminalRefinementVertexBudget kept embed),
          Function.RightInverse select (rankedTerminalProjection kept embed) ∧
          repaired=projectSectionRows (supportTemplateRows kept (rankedTerminalEmbedding kept embed))
            (rankedTerminalProjection kept embed) select := by
  have invariant (mask : Finset (Fin t × Fin u)) :
      rankedSectionProjectionMass template (mask ∩ pieceIncidences template univ) embed=
        rankedSectionProjectionMass template mask embed := by
    unfold rankedSectionProjectionMass
    rw [erasePieceIncidences_inter_pieceIncidences]
  obtain ⟨mask,supported,cover,optimal⟩ := exists_jointCover_max_of_support_invariant template simple
    (fun mask => rankedSectionProjectionMass template mask embed) invariant
  obtain ⟨repaired,sub,unique,safe,mass,_,_,_,_,sectionWitness⟩ :=
    exists_halfSix_ranked_section_repair_attaining_projection_mass
      template mask embed supports simple cover covered girth
  exact ⟨mask,supported,cover,repaired,sub,unique,safe,mass,
    fun other valid => (optimal other valid).trans_eq mass.symm,sectionWitness⟩

namespace SourceAudit

private def removeRiverTerminal : Finset (Fin 6 × Fin 5) := {(3,2)}

private theorem no_delete : erasePieceIncidences benignHalfSixTriangleRows ∅=benignHalfSixTriangleRows := by
  funext i
  simp [erasePieceIncidences]

private theorem benign_disjoint : TemplateTerminalRolesDisjoint benignHalfSixTriangleRows := by
  intro bridge cycle earlier same
  have root : cycle.vertex 0=2 := same.symm.trans (benignHalfSixBridge_fields bridge).2.2.2
  have ordered := (benignHalfSixCycle_fields _ _ _ _ _ _ (cycle.step 0) (cycle.step 1) (cycle.step 2)).2 root
  rw [ordered.1,ordered.2] at earlier
  exact (by decide : ¬ (2 : Fin 6)<0) earlier

private theorem withoutTerminal_no_full_three :
    IsEmpty (Bridge (Before (erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal)) 1) := by
  refine ⟨fun b => ?_⟩
  have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  let original := b.mapPaths id Function.injective_id
    (fun i _ _ => listBefore_of_sublist (simple i) (erasePieceIncidences_sublist _ _ i))
  have shape := benignHalfSixBridge_fields original
  have river : b.river=3 := shape.2.2.1
  have terminal : b.vertex 2=2 := shape.2.2.2
  have member := b.riverStep.2.1
  change b.vertex 2∈erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal b.river at member
  rw [river,terminal] at member
  exact (mem_erasePieceIncidences.mp member).2 (mem_singleton_self _)

private def rowsWithoutTerminal : Fin 6 → List (Fin 5) := ![[2,3],[3,4],[4,2],[0],[0,1],[1,2]]

private theorem removeRiverTerminal_exact :
    erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal=rowsWithoutTerminal := by
  funext i
  fin_cases i <;> simp [erasePieceIncidences,benignHalfSixTriangleRows,removeRiverTerminal,rowsWithoutTerminal]

private theorem benign_empty_charge :
    rankedSectionRetainedLossCharge benignHalfSixTriangleRows ∅ crossTerminalEmbed=3 := by
  rw [rankedSectionRetainedLossCharge_eq_of_disjoint _ _ _ (no_delete.symm ▸ benign_disjoint),
    no_delete,benignHalfSixTriangleRows_cross_support_one_duplicate.1,sum_singleton]
  decide +kernel

private theorem benign_terminal_charge :
    rankedSectionRetainedLossCharge benignHalfSixTriangleRows removeRiverTerminal crossTerminalEmbed=0 := by
  have disjoint : TemplateTerminalRolesDisjoint (erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal) :=
    fun b => (withoutTerminal_no_full_three.false b).elim
  rw [rankedSectionRetainedLossCharge_eq_of_disjoint _ _ _ disjoint]
  have noCollision :
      terminalCollisionLabels (erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal) crossTerminalEmbed=∅ := by
    classical
    apply eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨_,_,_,bridge,_,_,_,_⟩ := (mem_filter.mp member).2
    exact withoutTerminal_no_full_three.false bridge
  rw [noCollision,sum_empty]

/-- Even when the empty cover is feasible, an extra deletion can
improve the mass floor after projecting the ranked repair. -/
theorem benign_ranked_cover_one_deletion_improves_floor :
    ∃ mask : Finset (Fin 6 × Fin 5), mask.card=1 ∧
      HalfSixJointIncidenceCover benignHalfSixTriangleRows ∅ ∧
      HalfSixJointIncidenceCover benignHalfSixTriangleRows mask ∧
      2*(∑ j, (erasePieceIncidences benignHalfSixTriangleRows (∅ : Finset (Fin 6 × Fin 5)) j).length)=24 ∧
      2*(∑ j, (erasePieceIncidences benignHalfSixTriangleRows mask j).length)=22 ∧
      rankedSectionRetainedLossCharge benignHalfSixTriangleRows ∅ crossTerminalEmbed=3 ∧
      rankedSectionRetainedLossCharge benignHalfSixTriangleRows mask crossTerminalEmbed=0 ∧
      rankedSectionCertifiedMass benignHalfSixTriangleRows ∅ crossTerminalEmbed=21 ∧
      rankedSectionCertifiedMass benignHalfSixTriangleRows mask crossTerminalEmbed=22 := by
  have emptyCover := benignHalfSixTriangleRows_cross_support_empty_cover_fails.2.1
  have before : 2*(∑ j, (erasePieceIncidences benignHalfSixTriangleRows (∅ : Finset (Fin 6 × Fin 5)) j).length)=24 := by
    rw [no_delete]
    decide +kernel
  have after : 2*(∑ j, (erasePieceIncidences benignHalfSixTriangleRows removeRiverTerminal j).length)=22 := by
    rw [removeRiverTerminal_exact]
    decide +kernel
  refine ⟨removeRiverTerminal,by decide,emptyCover,emptyCover.mono (empty_subset _),before,after,
    benign_empty_charge,benign_terminal_charge,?_,?_⟩
  · rw [rankedSectionCertifiedMass,before,benign_empty_charge]
  · rw [rankedSectionCertifiedMass,after,benign_terminal_charge]

/-- The extra deletion achieves the maximum certificate for this
two-support example. Any nonempty supported mask costs at least two
incidences across the two copies. -/
theorem benign_ranked_cover_optimal_floor :
    ∃ mask⊆pieceIncidences benignHalfSixTriangleRows univ,
      HalfSixJointIncidenceCover benignHalfSixTriangleRows mask ∧
      rankedSectionCertifiedMass benignHalfSixTriangleRows mask crossTerminalEmbed=22 ∧
      ∀ other, rankedSectionCertifiedMass benignHalfSixTriangleRows other crossTerminalEmbed≤22 := by
  classical
  have emptyCover := benignHalfSixTriangleRows_cross_support_empty_cover_fails.2.1
  have supported : removeRiverTerminal⊆pieceIncidences benignHalfSixTriangleRows univ := by
    intro pair member
    have eq : pair=((3,2) : Fin 6 × Fin 5) := mem_singleton.mp member
    rw [eq]
    exact mem_pieceIncidences.mpr ⟨mem_univ _,by decide⟩
  have mass : (∑ i, (benignHalfSixTriangleRows i).length)=12 := by decide +kernel
  refine ⟨removeRiverTerminal,supported,emptyCover.mono (empty_subset _),?_,?_⟩
  · rw [rankedSectionCertifiedMass,benign_terminal_charge,removeRiverTerminal_exact]
    decide +kernel
  · intro other
    let ground := pieceIncidences benignHalfSixTriangleRows univ
    by_cases none : other ∩ ground=∅
    · have noErasure : erasePieceIncidences benignHalfSixTriangleRows other=benignHalfSixTriangleRows := by
        rw [← erasePieceIncidences_inter_pieceIncidences,show other ∩ ground=∅ from none,no_delete]
      have charge : rankedSectionRetainedLossCharge benignHalfSixTriangleRows other crossTerminalEmbed=3 := by
        simpa only [rankedSectionRetainedLossCharge,no_delete,noErasure] using benign_empty_charge
      rw [rankedSectionCertifiedMass,noErasure,charge,mass]
      decide
    · have removed : 0<(other ∩ ground).card := card_pos.mpr (nonempty_iff_ne_empty.mpr none)
      have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
      have balance := erasePieceIncidences_mass_add_loss simple univ other
      rw [mass,inter_comm] at balance
      change (∑ i, (erasePieceIncidences benignHalfSixTriangleRows other i).length)+(other ∩ ground).card=12 at balance
      exact (Nat.sub_le _ _).trans (by omega)

end SourceAudit

end OnlineReachabilityPreservers
