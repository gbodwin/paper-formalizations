import OnlineReachabilityPreservers.HighGirthIntervalJointCover

/-! Refine only the ambient labels with conflicting terminal roles. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

/-- A graph map that is injective on edges cannot decrease girth in its domain. -/
theorem egirth_le_of_edge_injective_hom {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G →g H) (edges : Set.InjOn (Sym2.map f) G.edgeSet) :
    H.egirth≤G.egirth := by
  classical
  refine SimpleGraph.le_egirth.mpr (fun a w cycle => ?_)
  have circuit : (w.map f).IsCircuit := by
    refine ⟨?_,?_⟩
    · rw [Walk.isTrail_def,Walk.edges_map]
      exact cycle.edges_nodup.map_on (fun _ left _ right eq =>
        edges (w.edges_subset_edgeSet left) (w.edges_subset_edgeSet right) eq)
    · intro nil
      have length := cycle.three_le_length
      rw [← Walk.length_map (f := f),nil,Walk.length_nil] at length
      omega
  have bound := circuit.isCycle_cycleBypass.egirth_le_length
  have shorter := (w.map f).length_cycleBypass_le_length
  rw [Walk.length_map] at shorter
  exact bound.trans (by exact_mod_cast shorter)

/-- The incidence support of a refined template consists of its images. -/
def refinedTemplateSupports {n u : ℕ} {W : Type*} (refined : Fin n → Fin u ↪ W)
    (g : Fin n) : List W := List.ofFn (refined g)

/-- Projecting a refinement back to an injectively embedded template
preserves support girth even if the projection identifies vertices. -/
theorem refinedTemplateSupports_girth {n u : ℕ} {V W : Type*}
    (embed : Fin n → Fin u ↪ V) (refined : Fin n → Fin u ↪ W) (project : W → V)
    (supports : Fin n → List V) (covered : ∀ g x, embed g x∈supports g)
    (projects : ∀ g x, project (refined g x)=embed g x) :
    (pathIncidenceGraph supports).egirth≤(pathIncidenceGraph (refinedTemplateSupports refined)).egirth := by
  have members {g : Fin n} {w : W} (present : w∈refinedTemplateSupports refined g) :
      project w∈supports g := by
    obtain ⟨x,rfl⟩ := List.mem_ofFn.mp present
    rw [projects]
    exact covered _ x
  let forget := pathIncidenceGraph_hom id project (fun {_ _} => members)
  refine egirth_le_of_edge_injective_hom forget
    (pathIncidenceGraph_hom_edge_injective id project (fun {_ _} => members) ?_)
  intro i j x y inI inJ sameOwner sameVertex
  change i=j at sameOwner
  subst j
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp inI
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp inJ
  rw [projects,projects] at sameVertex
  obtain rfl := (embed i).injective sameVertex
  exact ⟨rfl,rfl⟩

/-- The ambient labels at which an earlier backward cycle root meets a
later full three-bridge terminal. -/
noncomputable def terminalCollisionLabels {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m) : Finset (Fin m) := by
  classical
  exact univ.filter fun v =>
    ∃ early late, early<late ∧ ∃ (bridge : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths),
      cycle.row 2<cycle.row 0 ∧ embed late (bridge.vertex 2)=v ∧ embed early (cycle.vertex 0)=v

/-- A template vertex cannot simultaneously end a full three-bridge
and root a backwards directed triangle. -/
def TemplateTerminalRolesDisjoint {t u : ℕ} (paths : Fin t → List (Fin u)) : Prop :=
  ∀ (bridge : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths),
    cycle.row 2<cycle.row 0 → bridge.vertex 2≠cycle.vertex 0

private noncomputable def terminalCollisionIndex {m : ℕ} (collisions : Finset (Fin m)) :
    (Fin m ⊕ ↥collisions) ≃ Fin (m+collisions.card) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) collisions.equivFin).trans finSumFinEquiv

private noncomputable def terminalCollisionLabel {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m) (g : Fin n) (x : Fin u) :
    Fin m ⊕ ↥(terminalCollisionLabels paths embed) := by
  classical
  exact if hit : (embed g x)∈terminalCollisionLabels paths embed ∧
      ∃ b : Bridge (Before paths) 1, b.vertex 2=x then
    Sum.inr ⟨embed g x,hit.1⟩ else Sum.inl (embed g x)

private def terminalCollisionBase {m : ℕ} {collisions : Finset (Fin m)} :
    Fin m ⊕ ↥collisions → Fin m := Sum.elim id Subtype.val

private theorem terminalCollisionLabel_projects {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m) (g : Fin n) (x : Fin u) :
    terminalCollisionBase (terminalCollisionLabel paths embed g x)=embed g x := by
  classical
  unfold terminalCollisionLabel
  split <;> rfl

/-- Use one extra label per conflicting ambient vertex, sending the
bridge-terminal occurrences of those vertices to the extra labels. -/
noncomputable def terminalCollisionEmbedding {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m) (g : Fin n) :
    Fin u ↪ Fin (m+(terminalCollisionLabels paths embed).card) :=
  (⟨terminalCollisionLabel paths embed g,fun x y eq => (embed g).injective (by
      simpa only [terminalCollisionLabel_projects] using congrArg terminalCollisionBase eq)⟩ :
      Fin u ↪ Fin m ⊕ ↥(terminalCollisionLabels paths embed)).trans
    (terminalCollisionIndex (terminalCollisionLabels paths embed)).toEmbedding

/-- Forget which copy of the original label is being used. -/
noncomputable def terminalCollisionProjection {m : ℕ} (collisions : Finset (Fin m)) :
    Fin (m+collisions.card) → Fin m :=
  terminalCollisionBase ∘ (terminalCollisionIndex collisions).symm

theorem terminalCollisionProjection_surjective {m : ℕ} (collisions : Finset (Fin m)) :
    Function.Surjective (terminalCollisionProjection collisions) := by
  intro v
  exact ⟨terminalCollisionIndex collisions (.inl v),by
    simp [terminalCollisionProjection,terminalCollisionBase]⟩

theorem terminalCollisionEmbedding_projects {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m) (g : Fin n) (x : Fin u) :
    terminalCollisionProjection (terminalCollisionLabels paths embed) (terminalCollisionEmbedding paths embed g x)=
      embed g x := by
  change terminalCollisionBase ((terminalCollisionIndex _).symm
    (terminalCollisionIndex _ (terminalCollisionLabel paths embed g x)))=embed g x
  rw [Equiv.symm_apply_apply,terminalCollisionLabel_projects]

theorem terminalCollisionEmbedding_roles {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (disjoint : TemplateTerminalRolesDisjoint paths) :
    SupportTemplateTerminalRolesOrdered paths (terminalCollisionEmbedding paths embed) := by
  classical
  intro early late earlier bridge cycle same
  by_contra! reversed
  have original : embed late (bridge.vertex 2)=embed early (cycle.vertex 0) := by
    simpa only [terminalCollisionEmbedding_projects] using
      congrArg (terminalCollisionProjection (terminalCollisionLabels paths embed)) same
  have recorded : embed late (bridge.vertex 2)∈terminalCollisionLabels paths embed :=
    mem_filter.mpr ⟨mem_univ _,early,late,earlier,bridge,cycle,reversed,rfl,original.symm⟩
  have notTerminal : ¬∃ b : Bridge (Before paths) 1, b.vertex 2=cycle.vertex 0 := by
    rintro ⟨b,eq⟩
    exact disjoint b cycle reversed eq
  have eq := (terminalCollisionIndex (terminalCollisionLabels paths embed)).injective same
  change terminalCollisionLabel paths embed late (bridge.vertex 2)=
    terminalCollisionLabel paths embed early (cycle.vertex 0) at eq
  unfold terminalCollisionLabel at eq
  rw [dite_eq_left ⟨recorded,bridge,rfl⟩,dite_eq_right (fun h => notTerminal h.2)] at eq
  cases eq


/-- With no conflicting ambient label, the original embedding already
satisfies the cross-support arrival test. -/
theorem terminalCollisionLabels_eq_empty_iff {n t u m : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m) :
    terminalCollisionLabels paths embed=∅ ↔ SupportTemplateTerminalRolesOrdered paths embed := by
  classical
  constructor
  · intro empty early late earlier bridge cycle meets
    by_contra! reversed
    have recorded : embed late (bridge.vertex 2)∈terminalCollisionLabels paths embed :=
      mem_filter.mpr ⟨mem_univ _,early,late,earlier,bridge,cycle,reversed,rfl,meets.symm⟩
    simp [empty] at recorded
  · intro safe
    apply eq_empty_iff_forall_notMem.mpr
    intro v recorded
    obtain ⟨early,late,earlier,bridge,cycle,reversed,endPt,rootPt⟩ := (mem_filter.mp recorded).2
    exact (not_le_of_gt reversed) (safe earlier bridge cycle (endPt.trans rootPt.symm))

/-- Every projected relabeling that retains all original labels needs
at least one extra label for each conflicting original vertex. -/
theorem terminalCollisionLabels_minimum_vertex_budget {n t u m m' : ℕ}
    (paths : Fin t → List (Fin u)) (embed : Fin n → Fin u ↪ Fin m)
    (refined : Fin n → Fin u ↪ Fin m') (project : Fin m' → Fin m)
    (projects : ∀ g x, project (refined g x)=embed g x) (onto : Function.Surjective project)
    (safe : SupportTemplateTerminalRolesOrdered paths refined) :
    m+(terminalCollisionLabels paths embed).card≤m' := by
  classical
  let collisions := terminalCollisionLabels paths embed
  let fiber (v : Fin m) := univ.filter fun w => project w=v
  have lower (v : Fin m) : 1+(if v∈collisions then 1 else 0)≤(fiber v).card := by
    by_cases collision : v∈collisions
    · rw [ite_eq_left collision]
      obtain ⟨early,late,ordered,bridge,cycle,reversed,endPt,rootPt⟩ := (mem_filter.mp collision).2
      have different : refined late (bridge.vertex 2)≠refined early (cycle.vertex 0) :=
        fun same => (not_le_of_gt reversed) (safe ordered bridge cycle same)
      apply Nontrivial.two_le_card
      exact ⟨_,mem_filter.mpr ⟨mem_univ _,(projects _ _).trans endPt⟩,
        _,mem_filter.mpr ⟨mem_univ _,(projects _ _).trans rootPt⟩,different⟩
    · rw [ite_eq_right collision,Nat.add_zero,one_le_card]
      obtain ⟨w,eq⟩ := onto v
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have total : (∑ v : Fin m, (fiber v).card)=m' := by
    simpa only [fiber,mem_univ,filter_true,card_univ,Fintype.card_fin] using
      sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m')) (univ : Finset (Fin m)) project
  calc
    m+collisions.card = ∑ v : Fin m, (1+(if v∈collisions then 1 else 0)) := by
      simp [sum_add_distrib]
    _ ≤ ∑ v : Fin m, (fiber v).card := sum_le_sum (fun v _ => lower v)
    _ = m' := total

/-- With disjoint local terminal roles, splitting just the conflicting
ambient labels suffices for the original joint mask to lift. -/
theorem halfSixJointIncidenceCover_supportTemplateRows_terminalRefinement {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (disjoint : TemplateTerminalRolesDisjoint (erasePieceIncidences template deleted)) :
    let refined := terminalCollisionEmbedding (erasePieceIncidences template deleted) embed
    HalfSixJointIncidenceCover (supportTemplateRows template refined) (supportTemplateMask deleted refined) := by
  let kept := erasePieceIncidences template deleted
  let refined := terminalCollisionEmbedding kept embed
  let project := terminalCollisionProjection (terminalCollisionLabels kept embed)
  let refinedSupports := refinedTemplateSupports refined
  have refinedGirth := refinedTemplateSupports_girth embed refined project supports covered
    (terminalCollisionEmbedding_projects kept embed)
  have on (g : Fin n) (x : Fin u) : refined g x∈refinedSupports g :=
    List.mem_ofFn.mpr ⟨x,rfl⟩
  exact (halfSixJointIncidenceCover_supportTemplateRows_iff_terminal_roles template deleted
    refined refinedSupports simple cover on (girth.trans_le refinedGirth)).mpr
    (terminalCollisionEmbedding_roles kept embed disjoint)

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- One extra label repairs the two-copy cross-support counterexample
while keeping every incidence and every finite half-bridge cutoff. -/
theorem benignHalfSixTriangleRows_cross_support_one_duplicate :
    terminalCollisionLabels benignHalfSixTriangleRows crossTerminalEmbed={3} ∧
    let refined := terminalCollisionEmbedding benignHalfSixTriangleRows crossTerminalEmbed
    HalfSixJointIncidenceCover (supportTemplateRows benignHalfSixTriangleRows refined) ∅ ∧
    ∀ cutoff, HalfBridgeFree (Before (supportTemplateRows benignHalfSixTriangleRows refined)) cutoff := by
  classical
  obtain ⟨girthTop,cover,_,fails⟩ := benignHalfSixTriangleRows_cross_support_empty_cover_fails
  have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  have covered (g : Fin 2) (x : Fin 5) : crossTerminalEmbed g x∈crossTerminalSupports g :=
    List.mem_ofFn.mpr ⟨x,rfl⟩
  have girth : (6:ℕ∞)<(pathIncidenceGraph crossTerminalSupports).egirth := by
    rw [girthTop]
    exact ENat.natCast_lt_top _
  have unchanged : erasePieceIncidences benignHalfSixTriangleRows ∅=benignHalfSixTriangleRows := by
    funext i
    simp [erasePieceIncidences]
  have disjoint : TemplateTerminalRolesDisjoint benignHalfSixTriangleRows := by
    intro bridge cycle reversed same
    have root : cycle.vertex 0=2 := same.symm.trans (benignHalfSixBridge_fields bridge).2.2.2
    have ordered := (benignHalfSixCycle_fields _ _ _ _ _ _
      (cycle.step 0) (cycle.step 1) (cycle.step 2)).2 root
    rw [ordered.1,ordered.2] at reversed
    exact (by decide : ¬(2:Fin 6)<0) reversed
  have nonempty : (terminalCollisionLabels benignHalfSixTriangleRows crossTerminalEmbed).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro empty
    have roles := (terminalCollisionLabels_eq_empty_iff benignHalfSixTriangleRows crossTerminalEmbed).mp empty
    exact fails ((halfSixJointIncidenceCover_supportTemplateRows_iff_terminal_roles benignHalfSixTriangleRows
      ∅ crossTerminalEmbed crossTerminalSupports simple cover covered girth).mpr (unchanged.symm ▸ roles))
  have only : terminalCollisionLabels benignHalfSixTriangleRows crossTerminalEmbed⊆{3} := by
    intro v member
    obtain ⟨early,late,earlier,bridge,_,_,atLate,_⟩ := (mem_filter.mp member).2
    have last : late=1 := Fin.ext (by have := late.isLt; have h : early.val<late.val := earlier; omega)
    rw [last,(benignHalfSixBridge_fields bridge).2.2.2] at atLate
    exact mem_singleton.mpr (atLate.symm.trans (rfl : crossTerminalEmbed 1 2=3))
  have exactLabels : terminalCollisionLabels benignHalfSixTriangleRows crossTerminalEmbed={3} := by
    apply subset_antisymm only
    obtain ⟨v,member⟩ := nonempty
    exact singleton_subset_iff.mpr (mem_singleton.mp (only member) ▸ member)
  let refined := terminalCollisionEmbedding benignHalfSixTriangleRows crossTerminalEmbed
  have repaired := halfSixJointIncidenceCover_supportTemplateRows_terminalRefinement benignHalfSixTriangleRows
    ∅ crossTerminalEmbed crossTerminalSupports simple cover covered girth (unchanged.symm ▸ disjoint)
  dsimp only at repaired
  rw [unchanged] at repaired
  have emptyLift : supportTemplateMask (n := 2) (t := 6) ∅ refined=∅ := by
    classical
    simp [supportTemplateMask]
  refine ⟨exactLabels,emptyLift ▸ repaired,?_⟩
  intro cutoff
  have refinedGirth := refinedTemplateSupports_girth crossTerminalEmbed refined
    (terminalCollisionProjection (terminalCollisionLabels benignHalfSixTriangleRows crossTerminalEmbed))
    crossTerminalSupports covered (terminalCollisionEmbedding_projects benignHalfSixTriangleRows crossTerminalEmbed)
  have on (g : Fin 2) (x : Fin 5) : refined g x∈refinedTemplateSupports refined g :=
    List.mem_ofFn.mpr ⟨x,rfl⟩
  apply supportTemplateRows_halfFree benignHalfSixTriangleRows refined (refinedTemplateSupports refined)
    simple (benignHalfSixTriangleRows_halfFree cutoff) on
  exact (show ((2*cutoff:ℕ):ℕ∞)<(pathIncidenceGraph crossTerminalSupports).egirth by
    rw [girthTop]
    exact ENat.natCast_lt_top _).trans_le refinedGirth

end OnlineReachabilityPreservers.SourceAudit
