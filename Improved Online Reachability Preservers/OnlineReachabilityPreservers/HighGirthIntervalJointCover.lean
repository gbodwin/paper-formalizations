import OnlineReachabilityPreservers.HighGirthJointIncidenceCover

/-! Lift interval repair along high-girth supports and isolate cross-support terminal arrivals. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- A three-bridge and a directed triangle sharing a row live on the
same support. Sharing only a vertex does not give this conclusion. -/
theorem threeBridge_directedRowTriangle_same_support_of_shared_row {I J V : Type*} [DecidableEq V]
    {paths : I → List V} {supports : J → List V}
    (bridge : Bridge (Before paths) 1) (cycle : DirectedRowTriangle paths)
    (owner : I → J) (on : ∀ {i x}, x∈paths i → x∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    {j : Fin 3} (shared : bridge.UsesRow (cycle.row j)) :
    (∀ i, owner (bridge.arc i)=owner bridge.river) ∧ ∀ i, owner (cycle.row i)=owner bridge.river := by
  have arcOwners := bridge.owners_eq_river_of_egirth owner (fun {_ _} => on) (cutoff := 3) (by decide) girth
  have cycleOwners := cycle.owners_eq_of_egirth owner (fun {_ _} => on) girth
  have common : owner (cycle.row j)=owner bridge.river := by
    rcases shared with river | ⟨i,arc⟩
    · exact congrArg owner river.symm
    · exact (congrArg owner arc.symm).trans (arcOwners i)
  exact ⟨arcOwners,fun i => ((cycleOwners i).trans (cycleOwners j).symm).trans common⟩

private abbrev supportOwner {n t : ℕ} (i : Fin (n*t)) : Fin n :=
  (finProdFinEquiv.symm i).1

private abbrev ownerRows {n t : ℕ} (g : Fin n) :=
  {i : Fin (n*t) // supportOwner i=g}

private def ownerSlot {n t : ℕ} (g : Fin n) : ownerRows (t := t) g ↪o Fin t where
  toFun i := (finProdFinEquiv.symm i.val).2
  inj' i j eq :=
    Subtype.ext (finProdFinEquiv.symm.injective (Prod.ext (i.property.trans j.property.symm) eq))
  map_rel_iff' := by
    intro i j
    let label : Fin (n*t) ≃ Fin n × Fin t := finProdFinEquiv.symm
    have encode (k : ownerRows (t := t) g) : finProdFinEquiv (g,(label k.val).2)=k.val := by
      apply label.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext k.property.symm rfl
    change (label i.val).2≤(label j.val).2 ↔ i.val≤j.val
    conv_rhs => rw [← encode i,← encode j]
    change (label i.val).2.val≤(label j.val).2.val ↔
      (label i.val).2.val+t*g.val≤(label j.val).2.val+t*g.val
    omega

private theorem ownerSlot_before {n t : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V] [Nonempty U]
    {template : Fin t → List U} {embed : Fin n → U ↪ V} {g : Fin n}
    (simple : ∀ i, (template i).Nodup) {i : ownerRows (t := t) g} {x y : V}
    (h : Before (fun j : ownerRows (t := t) g => supportTemplateRows template embed j) i x y) :
    Before template (ownerSlot g i) (Function.invFun (embed g) x) (Function.invFun (embed g) y) := by
  let project := Function.invFun (embed g)
  have left (a : U) : project (embed g a)=a := Function.leftInverse_invFun (embed g).injective a
  have row : (supportTemplateRows template embed i).map project=template (ownerSlot g i) := by
    change ((template (ownerSlot g i)).map (embed (supportOwner i.val))).map project=_
    rw [i.property,List.map_map,show project ∘ embed g=id from funext left,List.map_id_fun,id_eq]
  have simpleMap : ((supportTemplateRows template embed i).map project).Nodup :=
    row.symm ▸ simple _
  simpa only [SourceAudit.BeforeIn,row] using listBefore_map project simpleMap h

private theorem supportTemplateRows_on_support {n t : ℕ} {U V : Type*}
    {template : Fin t → List U} {embed : Fin n → U ↪ V} {supports : Fin n → List V}
    (covered : ∀ g x, embed g x∈supports g) {i : Fin (n*t)} {v : V}
    (present : v∈supportTemplateRows template embed i) : v∈supports (supportOwner i) := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp present
  exact covered _ _

private abbrev ownerPaths {n t : ℕ} {U V : Type*} (template : Fin t → List U)
    (embed : Fin n → U ↪ V) (g : Fin n) (i : ownerRows (t := t) g) : List V :=
  supportTemplateRows template embed i

private def restrictBridgeToOwner {n t : ℕ} {U V : Type*} [DecidableEq V]
    {template : Fin t → List U} {embed : Fin n → U ↪ V}
    (bridge : Bridge (Before (supportTemplateRows template embed)) 1)
    (arcs : ∀ i, supportOwner (bridge.arc i)=supportOwner bridge.river) :
    Bridge (Before (ownerPaths template embed (supportOwner bridge.river))) 1 where
  vertex := bridge.vertex
  arc i := ⟨bridge.arc i,arcs i⟩
  river := ⟨bridge.river,rfl⟩
  distinctVertices := bridge.distinctVertices
  distinctArcs := fun _ _ eq => bridge.distinctArcs (congrArg Subtype.val eq)
  river_ne_arc := fun i eq => bridge.river_ne_arc i (congrArg Subtype.val eq)
  riverStep := bridge.riverStep
  arcStep := bridge.arcStep

private def restrictCycleToOwner {n t : ℕ} {U V : Type*} [DecidableEq V]
    {template : Fin t → List U} {embed : Fin n → U ↪ V}
    (cycle : DirectedRowTriangle (supportTemplateRows template embed)) {g : Fin n}
    (owners : ∀ i, supportOwner (cycle.row i)=g) : DirectedRowTriangle (ownerPaths template embed g) where
  row i := ⟨cycle.row i,owners i⟩
  distinctRows := fun _ _ eq => cycle.distinctRows (congrArg Subtype.val eq)
  vertex := cycle.vertex
  step := cycle.step

/-- The return interval condition transfers along high-girth supports.
A shared row forces both patterns into a common copy of the template. -/
theorem FullThreeReturnIntervalsAvoidDirectedTriangles.supportTemplateRows {n t : ℕ}
    {U V : Type*} [DecidableEq U] [DecidableEq V] [Nonempty U]
    {template : Fin t → List U} (safe : FullThreeReturnIntervalsAvoidDirectedTriangles template)
    (embed : Fin n → U ↪ V) (supports : Fin n → List V)
    (simple : ∀ i, (template i).Nodup) (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    FullThreeReturnIntervalsAvoidDirectedTriangles (supportTemplateRows template embed) := by
  intro bridge cycle j hit
  let g := supportOwner bridge.river
  obtain ⟨arcOwners,cycleOwners⟩ :=
    threeBridge_directedRowTriangle_same_support_of_shared_row bridge cycle supportOwner
      (fun {_ _} => supportTemplateRows_on_support covered) girth hit.usesRow
  let localBridge := restrictBridgeToOwner bridge arcOwners
  let localCycle := restrictCycleToOwner cycle cycleOwners
  apply safe.of_projection (ownerSlot g) (ownerSlot g).injective (Function.invFun (embed g))
    (fun {_ _ _} => ownerSlot_before simple) localBridge localCycle j
  rcases hit with ⟨i,same,first,last⟩ | ⟨same,first,middle,last⟩
  · exact Or.inl ⟨i,Subtype.ext same,first,last⟩
  · exact Or.inr ⟨Subtype.ext same,first,middle,last⟩

/-- Order the first and last rows of each terminal cycle whose
three-bridge belongs to a different copy of the template. -/
def CrossSupportTerminalArrivals {n t : ℕ} {V : Type*} [DecidableEq V]
    (paths : Fin (n*t) → List V) : Prop :=
  ∀ v (pattern : HalfSixTerminalPattern paths v),
    (finProdFinEquiv.symm (pattern.cycle 2)).1≠(finProdFinEquiv.symm pattern.triangle.river).1 →
    pattern.cycle 0≤pattern.cycle 2

/-- The only terminal arrivals requiring a separate gluing check are
those whose full bridge and cycle belong to different supports. -/
theorem halfSixIntervalTrianglesSafe_supportTemplateRows_of_cross_terminal {n t : ℕ}
    {U V : Type*} [DecidableEq U] [DecidableEq V] [Nonempty U]
    {template : Fin t → List U} (safe : HalfSixIntervalTrianglesSafe template)
    (embed : Fin n → U ↪ V) (supports : Fin n → List V)
    (simple : ∀ i, (template i).Nodup) (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (cross : CrossSupportTerminalArrivals (n := n) (t := t) (supportTemplateRows template embed)) :
    HalfSixIntervalTrianglesSafe (supportTemplateRows template embed) := by
  refine ⟨?_,safe.2.supportTemplateRows embed supports simple covered girth⟩
  intro v pattern
  let g := supportOwner pattern.triangle.river
  by_cases same : supportOwner (pattern.cycle 2)=g
  · have arcOwners := pattern.triangle.owners_eq_river_of_egirth supportOwner
      (fun {_ _} => supportTemplateRows_on_support covered) (cutoff := 3) (by decide) girth
    have cycleOwners : ∀ i, supportOwner (pattern.cycle i)=g := fun i =>
      ((DirectedRowTriangle.ofTerminalPattern pattern).owners_eq_of_egirth supportOwner
        (fun {_ _} => supportTemplateRows_on_support covered) girth i).trans same
    let paths : ownerRows (t := t) g → List V := fun i => supportTemplateRows template embed i
    let localBridge := restrictBridgeToOwner pattern.triangle arcOwners
    let localPattern : HalfSixTerminalPattern paths v :=
      { triangle := localBridge
        terminal := pattern.terminal
        cycle := fun i => ⟨pattern.cycle i,cycleOwners i⟩
        distinctCycleRows := fun _ _ eq => pattern.distinctCycleRows (congrArg Subtype.val eq)
        river_ne_cycle := fun i eq => pattern.river_ne_cycle i (congrArg Subtype.val eq)
        arc_ne_cycle := fun i j eq => pattern.arc_ne_cycle i j (congrArg Subtype.val eq)
        firstCorner := pattern.firstCorner
        secondCorner := pattern.secondCorner
        outStep := pattern.outStep
        middleStep := pattern.middleStep
        inStep := pattern.inStep
        earlier := pattern.earlier }
    exact (safe.of_projection (ownerSlot g) (Function.invFun (embed g))
      (fun {_ _ _} => ownerSlot_before simple)).1 v localPattern
  · exact cross v pattern same


/-- Across an earlier and a later support, a cycle rooted at the later
bridge's terminal must have its first row no later than its last. -/
def SupportTemplateTerminalRolesOrdered {n t : ℕ} {U V : Type*} [DecidableEq U]
    (template : Fin t → List U) (embed : Fin n → U ↪ V) : Prop :=
  ∀ ⦃early late⦄, early<late →
    ∀ (bridge : Bridge (Before template) 1) (cycle : DirectedRowTriangle template),
      embed late (bridge.vertex 2)=embed early (cycle.vertex 0) → cycle.row 0≤cycle.row 2

private theorem supportOwner_lt_of_index_lt {n t : ℕ} {i j : Fin (n*t)}
    (earlier : i<j) (apart : supportOwner i≠supportOwner j) : supportOwner i<supportOwner j := by
  let label : Fin (n*t) ≃ Fin n × Fin t := finProdFinEquiv.symm
  have encode (k : Fin (n*t)) : finProdFinEquiv (label k)=k := finProdFinEquiv.apply_symm_apply k
  rw [← encode i,← encode j] at earlier
  change (label i).2.val+t*(label i).1.val<(label j).2.val+t*(label j).1.val at earlier
  change (label i).1<(label j).1
  by_contra! reversed
  have strict : (label j).1<(label i).1 := lt_of_le_of_ne reversed apart.symm
  have scaled := Nat.mul_le_mul_left t (show (label j).1.val+1≤(label i).1.val from strict)
  rw [Nat.mul_add,Nat.mul_one] at scaled
  have bound := (label j).2.isLt
  omega

private theorem templateRows_before_onOwner {n t : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {template : Fin t → List U} {embed : Fin n → U ↪ V}
    (simple : ∀ i, (template i).Nodup) (g : Fin n) {i : Fin t} {x y : U}
    (step : Before template i x y) :
    Before (supportTemplateRows template embed) (finProdFinEquiv (g,i)) (embed g x) (embed g y) := by
  simpa only [SourceAudit.BeforeIn,supportTemplateRows,Equiv.symm_apply_apply] using
    listBefore_map (embed g) ((simple i).map (embed g).injective) step

private theorem ownerProjection_recovers {n t : ℕ} {U V : Type*} [Nonempty U]
    {template : Fin t → List U} {embed : Fin n → U ↪ V} {g : Fin n}
    {i : ownerRows (t := t) g} {x : V} (mem : x∈ownerPaths template embed g i) :
    embed g (Function.invFun (embed g) x)=x := by
  obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
  change embed (supportOwner i.val) a=x at eq
  rw [i.property] at eq
  rw [← eq,Function.leftInverse_invFun (embed g).injective]

/-- The cross-support test can be applied using only one template's
three-bridge terminals and rooted cycles, together with the embeddings. -/
theorem crossSupportTerminalArrivals_iff_template_roles {n t : ℕ}
    {U V : Type*} [DecidableEq U] [DecidableEq V] [Nonempty U]
    (template : Fin t → List U) (embed : Fin n → U ↪ V) (supports : Fin n → List V)
    (simple : ∀ i, (template i).Nodup) (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    CrossSupportTerminalArrivals (n := n) (t := t) (supportTemplateRows template embed) ↔
      SupportTemplateTerminalRolesOrdered template embed := by
  constructor
  · intro cross early late ordered bridge cycle meets
    let index (g : Fin n) (i : Fin t) := finProdFinEquiv (g,i)
    have injective (g : Fin n) : Function.Injective (index g) :=
      fun i j eq => congrArg Prod.snd (finProdFinEquiv.injective eq)
    have separate {i j : Fin t} : index late i≠index early j := fun eq =>
      ordered.ne' (congrArg Prod.fst (finProdFinEquiv.injective eq))
    have before {i j : Fin t} : index early i < index late j := by
      change i.val+t*early.val<j.val+t*late.val
      have scaled := Nat.mul_le_mul_left t (show early.val+1≤late.val from ordered)
      rw [Nat.mul_add,Nat.mul_one] at scaled
      have bound := i.isLt
      omega
    let mapped := bridge.mapVertices (embed late) (embed late).injective
      (after := Before fun i => (template i).map (embed late))
      (fun i _ _ step => listBefore_map (embed late) ((simple i).map (embed late).injective) step)
    let placed : Bridge (Before (supportTemplateRows template embed)) 1 :=
      mapped.mapPaths (index late) (injective late) (fun i _ _ step => by
        simpa only [SourceAudit.BeforeIn,supportTemplateRows,index,Equiv.symm_apply_apply] using step)
    let pattern : HalfSixTerminalPattern (supportTemplateRows template embed) (embed early (cycle.vertex 0)) :=
      { triangle := placed
        terminal := meets
        cycle := index early ∘ cycle.row
        distinctCycleRows := (injective early).comp cycle.distinctRows
        river_ne_cycle := fun _ => separate
        arc_ne_cycle := fun _ _ => separate
        firstCorner := embed early (cycle.vertex 1)
        secondCorner := embed early (cycle.vertex 2)
        outStep := templateRows_before_onOwner simple early (cycle.step 0)
        middleStep := templateRows_before_onOwner simple early (cycle.step 1)
        inStep := templateRows_before_onOwner simple early (cycle.step 2)
        earlier := before }
    have apart : supportOwner (pattern.cycle 2)≠supportOwner pattern.triangle.river := by
      change supportOwner (index early (cycle.row 2))≠supportOwner (index late bridge.river)
      simpa only [supportOwner,index,Equiv.symm_apply_apply] using ordered.ne
    have arrive : index early (cycle.row 0) ≤ index early (cycle.row 2) := cross _ pattern apart
    change (cycle.row 0).val+t*early.val≤(cycle.row 2).val+t*early.val at arrive
    exact Nat.le_of_add_le_add_right arrive
  · intro roles v pattern apart
    let bridge := pattern.triangle
    let cycle := DirectedRowTriangle.ofTerminalPattern pattern
    let late := supportOwner bridge.river
    let early := supportOwner (cycle.row 2)
    have ordered : early<late := supportOwner_lt_of_index_lt pattern.earlier apart
    have bridgeOwners := bridge.owners_eq_river_of_egirth supportOwner
      (fun {_ _} => supportTemplateRows_on_support covered) (cutoff := 3) (by decide) girth
    have cycleOwners := cycle.owners_eq_of_egirth supportOwner
      (fun {_ _} => supportTemplateRows_on_support covered) girth
    let b := restrictBridgeToOwner bridge bridgeOwners
    let c := restrictCycleToOwner cycle cycleOwners
    let bProj := Function.invFun (embed late)
    let cProj := Function.invFun (embed early)
    let localBridge := threeListBridge ((ownerSlot late).injective.ne (b.distinctArcs.ne (by decide)))
      ((ownerSlot late).injective.ne (b.river_ne_arc 0)) ((ownerSlot late).injective.ne (b.river_ne_arc 1))
      (ownerSlot_before simple (b.arcStep 0)) (ownerSlot_before simple (b.arcStep 1))
      (ownerSlot_before simple b.riverStep)
    let localCycle := c.project (ownerSlot early) (ownerSlot early).injective cProj
      (fun {_ _ _} => ownerSlot_before simple)
    have meets : embed late (localBridge.vertex 2)=embed early (localCycle.vertex 0) := by
      change embed late (bProj (bridge.vertex 2))=embed early (cProj (cycle.vertex 0))
      have bTerminal : embed late (bProj (bridge.vertex 2))=bridge.vertex 2 :=
        ownerProjection_recovers (i := b.river) b.riverStep.2.1
      have cStart : embed early (cProj (cycle.vertex 0))=cycle.vertex 0 :=
        ownerProjection_recovers (i := c.row 0) (c.step 0).1
      rw [bTerminal,cStart]
      exact pattern.terminal
    exact (ownerSlot early).le_iff_le.mp (roles ordered localBridge localCycle meets)

/-- Above support girth six, a local joint cover lifts exactly when the
surviving terminal patterns spanning distinct supports have the required arrival order. -/
theorem halfSixJointIncidenceCover_supportTemplateRows_iff_cross_terminal {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    HalfSixJointIncidenceCover (supportTemplateRows template embed) (supportTemplateMask deleted embed) ↔
      CrossSupportTerminalArrivals (n := n) (t := t)
        (supportTemplateRows (erasePieceIncidences template deleted) embed) := by
  let paths := supportTemplateRows template embed
  let mask := supportTemplateMask deleted embed
  have globalSimple (i : Fin (n*t)) : (paths i).Nodup :=
    (simple (finProdFinEquiv.symm i).2).map (embed (finProdFinEquiv.symm i).1).injective
  have intervalIff := halfSixIntervalTriangleIncidenceCover_iff_erase paths globalSimple mask
  rw [erasePieceIncidences_supportTemplateRows template deleted embed] at intervalIff
  constructor
  · intro lifted v pattern _
    exact (intervalIff.mp lifted.2).1 v pattern
  · intro cross
    have localSafe := (halfSixJointIncidenceCover_erased_properties template simple deleted cover).2
    have localSimple (i : Fin t) : (erasePieceIncidences template deleted i).Nodup :=
      (erasePieceIncidences_sublist template deleted i).nodup (simple i)
    have globalSafe := halfSixIntervalTrianglesSafe_supportTemplateRows_of_cross_terminal localSafe
      embed supports localSimple covered girth cross
    exact ⟨supportTemplateMask_hits_rectangles template deleted embed supports simple cover covered
      (lt_trans (by norm_num : (4:ℕ∞)<6) girth),intervalIff.mpr globalSafe⟩


/-- The lifted joint mask is a cover exactly when the local roles of the
erased template satisfy the cross-support arrival condition. -/
theorem halfSixJointIncidenceCover_supportTemplateRows_iff_terminal_roles {n t u m : ℕ}
    [Nonempty (Fin u)] (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g) (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    HalfSixJointIncidenceCover (supportTemplateRows template embed) (supportTemplateMask deleted embed) ↔
      SupportTemplateTerminalRolesOrdered (erasePieceIncidences template deleted) embed :=
  (halfSixJointIncidenceCover_supportTemplateRows_iff_cross_terminal template deleted embed supports
    simple cover covered girth).trans
    (crossSupportTerminalArrivals_iff_template_roles _ embed supports
      (fun i => (erasePieceIncidences_sublist template deleted i).nodup (simple i)) covered girth)

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => SourceAudit.BeforeIn

private def crossTerminalVertices (g : Fin 2) : Fin 5 → Fin 9 :=
  if g=0 then ![0,1,2,3,4] else ![5,6,3,7,8]

private def crossTerminalEmbed (g : Fin 2) : Fin 5 ↪ Fin 9 :=
  ⟨crossTerminalVertices g,by fin_cases g <;> decide⟩

private def crossTerminalSupports (g : Fin 2) : List (Fin 9) :=
  List.ofFn (crossTerminalEmbed g)

private def crossTerminalGraph := pathIncidenceGraph crossTerminalSupports

private theorem crossTerminalGirth : crossTerminalGraph.egirth=⊤ := by
  have connected : crossTerminalGraph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inr 3,?_⟩
    intro w
    cases w with
    | inl w => fin_cases w <;> apply SimpleGraph.Adj.reachable <;>
        change (3:Fin 9)∈crossTerminalSupports _ <;> decide
    | inr w =>
        have left : crossTerminalGraph.Adj (.inr 3) (.inl 0) := by
          change (3:Fin 9)∈crossTerminalSupports 0
          decide
        have right : crossTerminalGraph.Adj (.inr 3) (.inl 1) := by
          change (3:Fin 9)∈crossTerminalSupports 1
          decide
        have member : ∀ v : Fin 9, v∈crossTerminalSupports 0 ∨ v∈crossTerminalSupports 1 := by decide
        rcases member w with h | h
        · exact left.reachable.trans ((show crossTerminalGraph.Adj (.inl 0) (.inr w) from h).reachable)
        · exact right.reachable.trans ((show crossTerminalGraph.Adj (.inl 1) (.inr w) from h).reachable)
  let : DecidableRel crossTerminalGraph.Adj := fun x y =>
    match x,y with
    | .inl i,.inr v => (inferInstance : Decidable (v∈crossTerminalSupports i))
    | .inr v,.inl i => (inferInstance : Decidable (v∈crossTerminalSupports i))
    | .inl _,.inl _ => (inferInstance : Decidable False)
    | .inr _,.inr _ => (inferInstance : Decidable False)
  have count : Nat.card crossTerminalGraph.edgeSet+1=Nat.card (Fin 2 ⊕ Fin 9) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    decide +kernel
  exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected,count⟩).isAcyclic.egirth_eq_top

/-- Two locally safe copies can make a backward terminal pattern across
a tree of supports. The empty local mask then fails globally. -/
theorem benignHalfSixTriangleRows_cross_support_empty_cover_fails :
    (pathIncidenceGraph crossTerminalSupports).egirth=⊤ ∧
    HalfSixJointIncidenceCover benignHalfSixTriangleRows ∅ ∧
    (∀ cutoff, HalfBridgeFree (Before (supportTemplateRows benignHalfSixTriangleRows crossTerminalEmbed)) cutoff) ∧
    ¬HalfSixJointIncidenceCover (supportTemplateRows benignHalfSixTriangleRows crossTerminalEmbed)
      (supportTemplateMask ∅ crossTerminalEmbed) := by
  have simple : ∀ i, (benignHalfSixTriangleRows i).Nodup := by decide
  have covered (g : Fin 2) (x : Fin 5) : crossTerminalEmbed g x∈crossTerminalSupports g :=
    List.mem_ofFn.mpr ⟨x,rfl⟩
  have noRectangles : commonVertexPairRectangles benignHalfSixTriangleRows=∅ := by decide +kernel
  have cover : HalfSixJointIncidenceCover benignHalfSixTriangleRows ∅ := by
    refine ⟨?_,benignHalfSixTriangleRows_empty_cover_gap.1.intervalCover⟩
    intro edge member
    simp [noRectangles] at member
  have girth : (6:ℕ∞)<(pathIncidenceGraph crossTerminalSupports).egirth := by
    rw [show (pathIncidenceGraph crossTerminalSupports).egirth=⊤ from crossTerminalGirth]
    exact ENat.natCast_lt_top 6
  refine ⟨crossTerminalGirth,cover,?_,?_⟩
  · intro cutoff
    apply supportTemplateRows_halfFree benignHalfSixTriangleRows crossTerminalEmbed crossTerminalSupports simple
      (benignHalfSixTriangleRows_halfFree cutoff) covered
    rw [show (pathIncidenceGraph crossTerminalSupports).egirth=⊤ from crossTerminalGirth]
    exact ENat.natCast_lt_top _
  intro lifted
  have roles := (halfSixJointIncidenceCover_supportTemplateRows_iff_terminal_roles benignHalfSixTriangleRows
    ∅ crossTerminalEmbed crossTerminalSupports simple cover covered girth).mp lifted
  have unchanged : erasePieceIncidences benignHalfSixTriangleRows ∅=benignHalfSixTriangleRows := by
    funext i
    simp [erasePieceIncidences]
  rw [unchanged] at roles
  have first : Before benignHalfSixTriangleRows 4 0 1 := by unfold SourceAudit.BeforeIn; decide
  have last : Before benignHalfSixTriangleRows 5 1 2 := by unfold SourceAudit.BeforeIn; decide
  have river : Before benignHalfSixTriangleRows 3 0 2 := by unfold SourceAudit.BeforeIn; decide
  let bridge := threeListBridge (by decide) (by decide) (by decide) first last river
  have xy : Before benignHalfSixTriangleRows 1 3 4 := by unfold SourceAudit.BeforeIn; decide
  have yz : Before benignHalfSixTriangleRows 2 4 2 := by unfold SourceAudit.BeforeIn; decide
  have zx : Before benignHalfSixTriangleRows 0 2 3 := by unfold SourceAudit.BeforeIn; decide
  let cycle := DirectedRowTriangle.ofSteps (by decide) (by decide) (by decide) xy yz zx
  have meets : crossTerminalEmbed 1 (bridge.vertex 2)=crossTerminalEmbed 0 (cycle.vertex 0) := rfl
  have impossible : (1:Fin 6)≤0 := roles (show (0:Fin 2)<1 by decide) bridge cycle meets
  exact (by decide : ¬(1:Fin 6)≤0) impossible

end OnlineReachabilityPreservers.SourceAudit
