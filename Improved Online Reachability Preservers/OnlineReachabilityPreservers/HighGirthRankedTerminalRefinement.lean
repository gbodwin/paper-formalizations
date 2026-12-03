import OnlineReachabilityPreservers.HighGirthTerminalRefinement

/-! Count the exact vertex budget for a projected terminal repair. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Owners with both an earlier root conflict and a later terminal conflict. -/
noncomputable def middleTerminalOwners {n : ℕ} (root terminal : Fin n → Prop) : Finset (Fin n) := by
  classical
  exact univ.filter fun i =>
    ((∃ j < i, root j) ∧ terminal i) ∧ (root i ∧ ∃ j, i<j ∧ terminal j)

/-- An owner is ranked by the number of earlier owners that can be
internal to a chain of terminal conflicts. -/
noncomputable def terminalOwnerRank {n : ℕ} (root terminal : Fin n → Prop) (i : Fin n) : ℕ := by
  classical
  let middle := middleTerminalOwners root terminal
  exact if (∃ j < i, root j) ∧ terminal i then
    if root i ∧ ∃ j, i<j ∧ terminal j then 1+(middle.filter (· < i)).card else 1+middle.card
  else 0

/-- Every actual conflict is strictly increasing in the owner ranks. -/
theorem terminalOwnerRank_lt_of_conflict {n : ℕ} {root terminal : Fin n → Prop} {i j : Fin n}
    (ordered : i<j) (atRoot : root i) (atTerminal : terminal j) :
    terminalOwnerRank root terminal i<terminalOwnerRank root terminal j := by
  classical
  let middle := middleTerminalOwners root terminal
  have hasOut : root i ∧ ∃ k, i<k ∧ terminal k := ⟨atRoot,j,ordered,atTerminal⟩
  have hasIn : (∃ k < j, root k) ∧ terminal j := ⟨⟨i,ordered,atRoot⟩,atTerminal⟩
  unfold terminalOwnerRank
  dsimp only
  rw [ite_eq_left hasIn]
  by_cases atIIn : (∃ k < i, root k) ∧ terminal i
  · rw [ite_eq_left atIIn,ite_eq_left hasOut]
    have iMid : i∈middle := mem_filter.mpr ⟨mem_univ _,atIIn,hasOut⟩
    by_cases atJOut : root j ∧ ∃ k, j<k ∧ terminal k
    · rw [ite_eq_left atJOut]
      apply Nat.add_lt_add_left
      have sub : middle.filter (· < i) ⊆ middle.filter (· < j) := by
        intro a present
        obtain ⟨atMiddle,before⟩ := mem_filter.mp present
        exact mem_filter.mpr ⟨atMiddle,before.trans ordered⟩
      have different : middle.filter (· < i) ≠ middle.filter (· < j) := by
        intro same
        have inI : i∈middle.filter (· < i) := by
          rw [same]
          exact mem_filter.mpr ⟨iMid,ordered⟩
        exact (lt_irrefl i) (mem_filter.mp inI).2
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,different⟩)
    · rw [ite_eq_right atJOut]
      apply Nat.add_lt_add_left
      have different : middle.filter (· < i) ≠ middle := by
        intro same
        have inI : i∈middle.filter (· < i) := by
          rw [same]
          exact iMid
        exact (lt_irrefl i) (mem_filter.mp inI).2
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,different⟩)
  · rw [ite_eq_right atIIn]
    split <;> omega


/-- The available labels for one original vertex are one if there is
no conflict, and otherwise two plus its internal conflicting owners. -/
noncomputable def terminalOwnerCopies {n : ℕ} (root terminal : Fin n → Prop) : ℕ := by
  classical
  exact if ∃ i j, i<j ∧ root i ∧ terminal j then 2+(middleTerminalOwners root terminal).card else 1

theorem terminalOwnerRank_lt_copies {n : ℕ} (root terminal : Fin n → Prop) (i : Fin n) :
    terminalOwnerRank root terminal i<terminalOwnerCopies root terminal := by
  classical
  unfold terminalOwnerRank terminalOwnerCopies
  dsimp only
  by_cases hasIn : (∃ j < i, root j) ∧ terminal i
  · rw [ite_eq_left hasIn]
    obtain ⟨⟨j,ordered,present⟩,target⟩ := hasIn
    have conflict : ∃ j k, j<k ∧ root j ∧ terminal k := ⟨j,i,ordered,present,target⟩
    rw [ite_eq_left conflict]
    split
    · have bound := card_filter_le (middleTerminalOwners root terminal) (fun j => j < i)
      omega
    · omega
  · rw [ite_eq_right hasIn]
    split <;> omega

/-- In a nontrivial conflict fiber, the first root, last terminal,
and all internal owners force mutually different labels. -/
theorem terminalOwnerCopies_le_of_separates {n : ℕ} {root terminal : Fin n → Prop}
    {A : Type*} [Fintype A] [Nonempty A] (label : Fin n → A)
    (separate : ∀ ⦃i j⦄, i<j → root i → terminal j → label i≠label j) :
    terminalOwnerCopies root terminal≤Fintype.card A := by
  classical
  let R := univ.filter root
  let T := univ.filter terminal
  let middle := middleTerminalOwners root terminal
  unfold terminalOwnerCopies
  by_cases conflict : ∃ i j, i<j ∧ root i ∧ terminal j
  · rw [ite_eq_left conflict]
    obtain ⟨i,j,ordered,iRoot,jTerminal⟩ := conflict
    have Rpos : R.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,iRoot⟩⟩
    have Tpos : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,jTerminal⟩⟩
    let first := R.min' Rpos
    let last := T.max' Tpos
    have firstRoot : root first := (mem_filter.mp (min'_mem _ _)).2
    have lastTerminal : terminal last := (mem_filter.mp (max'_mem _ _)).2
    have gap : first<last := (min'_le _ _ (mem_filter.mpr ⟨mem_univ _,iRoot⟩)).trans_lt
      (ordered.trans_le (le_max' _ _ (mem_filter.mpr ⟨mem_univ _,jTerminal⟩)))
    have inner {x} (member : x∈middle) : (first<x ∧ x<last) ∧ root x ∧ terminal x := by
      obtain ⟨_,⟨⟨prior,before,priorRoot⟩,hereTerm⟩,hereRoot,later,after,laterTerm⟩ :=
        mem_filter.mp member
      exact ⟨⟨(min'_le _ _ (mem_filter.mpr ⟨mem_univ _,priorRoot⟩)).trans_lt before,
          after.trans_le (le_max' _ _ (mem_filter.mpr ⟨mem_univ _,laterTerm⟩))⟩,
        hereRoot,hereTerm⟩
    let chosen := insert first (insert last middle)
    have notLast : last∉middle := fun h => lt_irrefl last (inner h).1.2
    have notFirst : first∉insert last middle := by
      intro present
      rcases mem_insert.mp present with eq | innerFirst
      · exact gap.ne eq
      · exact lt_irrefl first (inner innerFirst).1.1
    have count : chosen.card=2+middle.card := by
      dsimp [chosen]
      rw [card_insert_of_notMem notFirst,card_insert_of_notMem notLast]
      omega
    have between {a} (present : a∈chosen) : first≤a ∧ a≤last := by
      rcases mem_insert.mp present with rfl | other
      · exact ⟨le_rfl,gap.le⟩
      rcases mem_insert.mp other with rfl | loc
      · exact ⟨gap.le,le_rfl⟩
      · exact ⟨(inner loc).1.1.le,(inner loc).1.2.le⟩
    have endpoints {a b} (ha : a∈chosen) (hb : b∈chosen) (ordered : a<b) : root a ∧ terminal b := by
      have aNotLast := (ordered.trans_le (between hb).2).ne
      have bNotFirst := ((between ha).1.trans_lt ordered).ne'
      refine ⟨?_,?_⟩
      · rcases mem_insert.mp ha with rfl | other
        · exact firstRoot
        rcases mem_insert.mp other with eq | loc
        · exact (aNotLast eq).elim
        · exact (inner loc).2.1
      · rcases mem_insert.mp hb with eq | other
        · exact (bNotFirst eq).elim
        rcases mem_insert.mp other with rfl | loc
        · exact lastTerminal
        · exact (inner loc).2.2
    have injective : Set.InjOn label chosen := by
      intro a ha b hb eq
      by_contra different
      rcases lt_or_gt_of_ne different with earlier | later
      · obtain ⟨hRoot,hTerminal⟩ := endpoints ha hb earlier
        exact separate earlier hRoot hTerminal eq
      · obtain ⟨hRoot,hTerminal⟩ := endpoints hb ha later
        exact separate later hRoot hTerminal eq.symm
    rw [← show chosen.card=2+(middleTerminalOwners root terminal).card from count,
      ← card_image_of_injOn injective]
    exact card_le_univ _
  · rw [ite_eq_right conflict]
    exact Fintype.card_pos

private def backwardRootAt {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (v : Fin m) (owner : Fin n) : Prop :=
  ∃ cycle : DirectedRowTriangle paths, cycle.row 2<cycle.row 0 ∧ embed owner (cycle.vertex 0)=v

private def bridgeTerminalAt {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (v : Fin m) (owner : Fin n) : Prop :=
  ∃ bridge : Bridge (Before paths) 1, embed owner (bridge.vertex 2)=v

/-- Preserve one label per original vertex and use the optimal number
of copies in each fiber that contains a terminal conflict. -/
noncomputable def terminalRefinementVertexBudget {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) : ℕ :=
  ∑ v : Fin m, terminalOwnerCopies (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v)

private noncomputable def rankedTerminalIndex {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) :
    ((v : Fin m) × Fin (terminalOwnerCopies (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v))) ≃
      Fin (terminalRefinementVertexBudget paths embed) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,terminalRefinementVertexBudget])

private noncomputable def rankedTerminalLabel {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (g : Fin n) (x : Fin u) :
    (v : Fin m) × Fin (terminalOwnerCopies (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v)) :=
  let v := embed g x
  ⟨v,⟨terminalOwnerRank (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v) g,
    terminalOwnerRank_lt_copies _ _ g⟩⟩

/-- Refine each original label by the rank of its owner at that label. -/
noncomputable def rankedTerminalEmbedding {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (g : Fin n) : Fin u ↪ Fin (terminalRefinementVertexBudget paths embed) :=
  (⟨rankedTerminalLabel paths embed g,fun _ _ same => (embed g).injective (congrArg Sigma.fst same)⟩ :
    Fin u ↪ ((v : Fin m) ×
      Fin (terminalOwnerCopies (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v)))).trans
    (rankedTerminalIndex paths embed).toEmbedding

/-- Forget the owner rank and retain the original ambient vertex. -/
noncomputable def rankedTerminalProjection {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) : Fin (terminalRefinementVertexBudget paths embed) → Fin m :=
  Sigma.fst ∘ (rankedTerminalIndex paths embed).symm

theorem rankedTerminalProjection_surjective {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) : Function.Surjective (rankedTerminalProjection paths embed) := by
  intro v
  have positive : 0<terminalOwnerCopies (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v) := by
    unfold terminalOwnerCopies
    split <;> omega
  exact ⟨rankedTerminalIndex paths embed ⟨v,⟨0,positive⟩⟩,by simp [rankedTerminalProjection]⟩

theorem rankedTerminalEmbedding_projects {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (g : Fin n) (x : Fin u) :
    rankedTerminalProjection paths embed (rankedTerminalEmbedding paths embed g x)=embed g x := by
  change ((rankedTerminalIndex paths embed).symm
    (rankedTerminalIndex paths embed (rankedTerminalLabel paths embed g x))).1=embed g x
  rw [Equiv.symm_apply_apply]
  rfl

theorem rankedTerminalEmbedding_roles {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) :
    SupportTemplateTerminalRolesOrdered paths (rankedTerminalEmbedding paths embed) := by
  intro early late earlier bridge cycle meets
  by_contra! reversed
  have equal := (rankedTerminalIndex paths embed).injective meets
  have same : embed late (bridge.vertex 2)=embed early (cycle.vertex 0) := congrArg Sigma.fst equal
  let v := embed late (bridge.vertex 2)
  have root : backwardRootAt paths embed v early := ⟨cycle,reversed,same.symm⟩
  have terminal : bridgeTerminalAt paths embed v late := ⟨bridge,rfl⟩
  have ranks := terminalOwnerRank_lt_of_conflict earlier root terminal
  have equalRank := congrArg (fun code => code.2.val) equal
  change terminalOwnerRank (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v) late=
    terminalOwnerRank (backwardRootAt paths embed (embed early (cycle.vertex 0)))
      (bridgeTerminalAt paths embed (embed early (cycle.vertex 0))) early at equalRank
  rw [← same] at equalRank
  exact ranks.ne equalRank.symm

/-- No projected refinement that retains every original label and
separates all terminal conflicts can use fewer ambient labels. -/
theorem terminalRefinementVertexBudget_le_of_projects {n t u m m' : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (refined : Fin n → Fin u ↪ Fin m') (project : Fin m' → Fin m)
    (projects : ∀ g x, project (refined g x)=embed g x) (onto : Function.Surjective project)
    (safe : SupportTemplateTerminalRolesOrdered paths refined) :
    terminalRefinementVertexBudget paths embed≤m' := by
  classical
  let fiber (v : Fin m) := univ.filter fun w => project w=v
  have lower (v : Fin m) :
      terminalOwnerCopies (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v)≤(fiber v).card := by
    obtain ⟨base,baseEq⟩ := onto v
    let fallback : fiber v := ⟨base,mem_filter.mpr ⟨mem_univ _,baseEq⟩⟩
    let : Nonempty (fiber v) := ⟨fallback⟩
    let label (g : Fin n) : fiber v :=
      if known : ∃ x, embed g x=v then
        ⟨refined g known.choose,mem_filter.mpr ⟨mem_univ _,(projects _ _).trans known.choose_spec⟩⟩
      else fallback
    have labelEq (g : Fin n) (x : Fin u) (hx : embed g x=v) : (label g).val=refined g x := by
      have known : ∃ a, embed g a=v := ⟨x,hx⟩
      dsimp only [label]
      rw [dite_eq_left known]
      exact congrArg (refined g) ((embed g).injective (known.choose_spec.trans hx.symm))
    rw [← Fintype.card_coe]
    apply terminalOwnerCopies_le_of_separates label
    intro i j earlier root terminal same
    obtain ⟨cycle,reversed,x⟩ := root
    obtain ⟨bridge,y⟩ := terminal
    have equal := congrArg Subtype.val same
    rw [labelEq i (cycle.vertex 0) x,labelEq j (bridge.vertex 2) y] at equal
    exact (not_le_of_gt reversed) (safe earlier bridge cycle equal.symm)
  have total : (∑ v : Fin m, (fiber v).card)=m' := by
    simpa only [fiber,mem_univ,filter_true,card_univ,Fintype.card_fin] using
      sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m')) (univ : Finset (Fin m)) project
  exact (sum_le_sum (fun v _ => lower v)).trans_eq total

/-- Refining the vertices by rank lifts the same local joint mask,
including when one template vertex plays both terminal roles. -/
theorem halfSixJointIncidenceCover_supportTemplateRows_ranked {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let refined := rankedTerminalEmbedding (erasePieceIncidences template deleted) embed
    HalfSixJointIncidenceCover (supportTemplateRows template refined) (supportTemplateMask deleted refined) := by
  let kept := erasePieceIncidences template deleted
  let refined := rankedTerminalEmbedding kept embed
  let refinedSupports := refinedTemplateSupports refined
  have refinedGirth := refinedTemplateSupports_girth embed refined (rankedTerminalProjection kept embed)
    supports covered (rankedTerminalEmbedding_projects kept embed)
  have on (g : Fin n) (x : Fin u) : refined g x∈refinedSupports g :=
    List.mem_ofFn.mpr ⟨x,rfl⟩
  exact (halfSixJointIncidenceCover_supportTemplateRows_iff_terminal_roles template deleted
    refined refinedSupports simple cover on (girth.trans_le refinedGirth)).mpr
    (rankedTerminalEmbedding_roles kept embed)

/-- The rank construction uses the least budget among projected
refinements retaining all original labels and lifting the same mask. -/
theorem terminalRefinementVertexBudget_le_of_joint_cover {n t u m m' : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (refined : Fin n → Fin u ↪ Fin m') (project : Fin m' → Fin m)
    (projects : ∀ g x, project (refined g x)=embed g x) (onto : Function.Surjective project)
    (lifted : HalfSixJointIncidenceCover (supportTemplateRows template refined) (supportTemplateMask deleted refined)) :
    terminalRefinementVertexBudget (erasePieceIncidences template deleted) embed≤m' := by
  let refinedSupports := refinedTemplateSupports refined
  have on (g : Fin n) (x : Fin u) : refined g x∈refinedSupports g :=
    List.mem_ofFn.mpr ⟨x,rfl⟩
  have refinedGirth := refinedTemplateSupports_girth embed refined project supports covered projects
  have roles := (halfSixJointIncidenceCover_supportTemplateRows_iff_terminal_roles template deleted
    refined refinedSupports simple cover on (girth.trans_le refinedGirth)).mp lifted
  exact terminalRefinementVertexBudget_le_of_projects _ embed refined project projects onto roles

/-- The exact number of refined labels over a specified original vertex. -/
noncomputable def terminalRefinementCopiesAt {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (v : Fin m) : ℕ :=
  terminalOwnerCopies (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v)

/-- A disjoint-role refinement adds a second copy precisely at the
ambient vertices where terminal roles conflict. -/
theorem terminalRefinementCopiesAt_eq_of_disjoint {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m) (v : Fin m)
    (disjoint : TemplateTerminalRolesDisjoint paths) :
    terminalRefinementCopiesAt paths embed v=
      1+(if v∈terminalCollisionLabels paths embed then 1 else 0) := by
  classical
  let collisions := terminalCollisionLabels paths embed
  change terminalOwnerCopies (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v)=
    1+(if v∈collisions then 1 else 0)
  have emptyMiddle : middleTerminalOwners (backwardRootAt paths embed v) (bridgeTerminalAt paths embed v)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i member
    obtain ⟨_,⟨_,bridge,atTerminal⟩,⟨cycle,reversed,atRoot⟩,_⟩ := mem_filter.mp member
    exact disjoint bridge cycle reversed ((embed i).injective (atTerminal.trans atRoot.symm))
  have accepts :
      (∃ i j, i<j ∧ backwardRootAt paths embed v i ∧ bridgeTerminalAt paths embed v j) ↔
        v∈collisions := by
    constructor
    · rintro ⟨i,j,earlier,⟨cycle,reversed,atRoot⟩,bridge,atTerminal⟩
      exact mem_filter.mpr ⟨mem_univ _,i,j,earlier,bridge,cycle,reversed,atTerminal,atRoot⟩
    · intro collision
      obtain ⟨i,j,earlier,bridge,cycle,reversed,atTerminal,atRoot⟩ := (mem_filter.mp collision).2
      exact ⟨i,j,earlier,⟨cycle,reversed,atRoot⟩,bridge,atTerminal⟩
  unfold terminalOwnerCopies
  split
  · rename_i detected
    simp [emptyMiddle,accepts.mp detected]
  · rename_i absent
    simp [show v∉collisions from fun h => absent (accepts.mpr h)]

/-- With disjoint roles the rank budget reduces to one extra label
per conflicting ambient vertex. -/
theorem terminalRefinementVertexBudget_eq_of_disjoint {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (disjoint : TemplateTerminalRolesDisjoint paths) :
    terminalRefinementVertexBudget paths embed=m+(terminalCollisionLabels paths embed).card := by
  classical
  change (∑ v, terminalRefinementCopiesAt paths embed v)=_
  simp [terminalRefinementCopiesAt_eq_of_disjoint paths embed _ disjoint,sum_add_distrib]

/-- A projected rank refinement preserves the prescribed half-bridge
cutoff when the original support girth exceeds twice that cutoff. -/
theorem supportTemplateRows_halfFree_ranked {n t u m cutoff : ℕ} [Nonempty (Fin u)]
    (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (allowed : HalfBridgeFree (Before template) cutoff)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : ((2*cutoff:ℕ):ℕ∞)<(pathIncidenceGraph supports).egirth) :
    HalfBridgeFree (Before (supportTemplateRows template
      (rankedTerminalEmbedding (erasePieceIncidences template deleted) embed))) cutoff := by
  let kept := erasePieceIncidences template deleted
  let refined := rankedTerminalEmbedding kept embed
  have refinedGirth := refinedTemplateSupports_girth embed refined (rankedTerminalProjection kept embed)
    supports covered (rankedTerminalEmbedding_projects kept embed)
  exact supportTemplateRows_halfFree template refined (refinedTemplateSupports refined)
    simple allowed (fun g x => List.mem_ofFn.mpr ⟨x,rfl⟩) (girth.trans_le refinedGirth)

theorem rankedTerminalProjection_card_fiber {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (v : Fin m) :
    (univ.filter (fun w => rankedTerminalProjection paths embed w=v)).card=
      terminalRefinementCopiesAt paths embed v := by
  classical
  let encode := rankedTerminalIndex paths embed
  let atVertex : Fin (terminalRefinementCopiesAt paths embed v) ↪ Fin (terminalRefinementVertexBudget paths embed) :=
    ⟨fun slot => encode ⟨v,slot⟩,fun _ _ equal => eq_of_heq ((Sigma.mk.inj_iff.mp (encode.injective equal)).2)⟩
  have fiber : univ.filter (fun w => rankedTerminalProjection paths embed w=v)=univ.map atVertex := by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro atV
      change (encode.symm w).1=v at atV
      rcases decoding : encode.symm w with ⟨base,slot⟩
      rw [decoding] at atV
      change base=v at atV
      subst base
      exact ⟨slot,(congrArg encode decoding.symm).trans (encode.apply_symm_apply w)⟩
    · rintro ⟨slot,rfl⟩
      change (encode.symm (encode ⟨v,slot⟩)).1=v
      rw [Equiv.symm_apply_apply]
  rw [fiber,card_map,card_univ,Fintype.card_fin]


/-- There are never more copies at one vertex than there are owners
when at least one owner is available. -/
theorem terminalRefinementCopiesAt_le_owners {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (v : Fin m) (positive : 0<n) :
    terminalRefinementCopiesAt paths embed v≤n := by
  let : Nonempty (Fin n) := ⟨⟨0,positive⟩⟩
  simpa only [terminalRefinementCopiesAt,Fintype.card_fin] using
    (terminalOwnerCopies_le_of_separates (root := backwardRootAt paths embed v)
      (terminal := bridgeTerminalAt paths embed v) (id : Fin n → Fin n) (fun {_ _} earlier _ _ => earlier.ne))

/-- Two copies suffice in each fiber when terminal roles are disjoint. -/
theorem terminalRefinementCopiesAt_le_two_of_disjoint {n t u m : ℕ} (paths : Fin t → List (Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (v : Fin m) (disjoint : TemplateTerminalRolesDisjoint paths) :
    terminalRefinementCopiesAt paths embed v≤2 := by
  classical
  rw [terminalRefinementCopiesAt_eq_of_disjoint paths embed v disjoint]
  split <;> decide

theorem terminalOwnerCopies_mono {n : ℕ} {root terminal root' terminal' : Fin n → Prop}
    (rootSub : ∀ i, root i → root' i) (terminalSub : ∀ i, terminal i → terminal' i) :
    terminalOwnerCopies root terminal≤terminalOwnerCopies root' terminal' := by
  classical
  unfold terminalOwnerCopies
  by_cases old : ∃ i j, i<j ∧ root i ∧ terminal j
  · obtain ⟨i,j,ordered,iRoot,jTerminal⟩ := old
    have new : ∃ i j, i<j ∧ root' i ∧ terminal' j :=
      ⟨i,j,ordered,rootSub _ iRoot,terminalSub _ jTerminal⟩
    rw [ite_eq_left ⟨i,j,ordered,iRoot,jTerminal⟩,ite_eq_left new]
    apply Nat.add_le_add_left
    apply card_le_card
    intro k member
    obtain ⟨_,⟨⟨before,hBefore,oldRoot⟩,oldTerminal⟩,atRoot,after,hAfter,laterTerminal⟩ :=
      mem_filter.mp member
    exact mem_filter.mpr ⟨mem_univ _,⟨⟨before,hBefore,rootSub _ oldRoot⟩,terminalSub _ oldTerminal⟩,
      rootSub _ atRoot,after,hAfter,terminalSub _ laterTerminal⟩
  · rw [ite_eq_right old]
    split <;> omega

theorem terminalRefinementCopiesAt_pos {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m) (v : Fin m) :
    0<terminalRefinementCopiesAt paths embed v := by
  unfold terminalRefinementCopiesAt terminalOwnerCopies
  split <;> omega

/-- Restricting each simple row preserves the ability to separate
terminal roles with the old labels. -/
theorem terminalRefinementCopiesAt_le_of_sublist {n t u m : ℕ}
    (kept paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i)) (v : Fin m) :
    terminalRefinementCopiesAt kept embed v≤terminalRefinementCopiesAt paths embed v := by
  have steps {i x y} (old : Before kept i x y) : Before paths i x y :=
    listBefore_of_sublist (simple i) (sub i) old
  unfold terminalRefinementCopiesAt
  apply terminalOwnerCopies_mono
  · rintro owner ⟨cycle,earlier,atRoot⟩
    let lift : DirectedRowTriangle paths := ⟨cycle.row,cycle.distinctRows,cycle.vertex,fun i => steps (cycle.step i)⟩
    exact ⟨lift,earlier,atRoot⟩
  · rintro owner ⟨bridge,atTerminal⟩
    let lift := bridge.mapPaths id Function.injective_id (fun _ _ _ => steps)
    exact ⟨lift,atTerminal⟩

end OnlineReachabilityPreservers
