import OnlineReachabilityPreservers.HighGirthJointIncidenceCover

/-! Lift interval repair along high-girth supports and isolate cross-support terminal arrivals. -/

namespace OnlineReachabilityPreservers

open Finset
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

private abbrev rowsOfOwner {I J V : Type*} (paths : I → List V) (owner : I → J)
    (g : J) (i : {i : I // owner i=g}) : List V :=
  paths i.val

private def bridgeOnOwner {I J V : Type*} [DecidableEq V] {paths : I → List V} {owner : I → J}
    {k : ℕ} (bridge : Bridge (Before paths) k) (arcs : ∀ i, owner (bridge.arc i)=owner bridge.river) :
    Bridge (Before (rowsOfOwner paths owner (owner bridge.river))) k where
  vertex := bridge.vertex
  arc i := ⟨bridge.arc i,arcs i⟩
  river := ⟨bridge.river,rfl⟩
  distinctVertices := bridge.distinctVertices
  distinctArcs := fun _ _ eq => bridge.distinctArcs (congrArg Subtype.val eq)
  river_ne_arc := fun i eq => bridge.river_ne_arc i (congrArg Subtype.val eq)
  riverStep := bridge.riverStep
  arcStep := bridge.arcStep

private def triangleOnOwner {I J V : Type*} [DecidableEq V] {paths : I → List V} {owner : I → J}
    (cycle : DirectedRowTriangle paths) {g : J} (owners : ∀ i, owner (cycle.row i)=g) :
    DirectedRowTriangle (rowsOfOwner paths owner g) where
  row i := ⟨cycle.row i,owners i⟩
  distinctRows := fun _ _ eq => cycle.distinctRows (congrArg Subtype.val eq)
  vertex := cycle.vertex
  step := cycle.step

private def terminalPatternOnOwner {I J V : Type*} [LinearOrder I] [DecidableEq V]
    {paths : I → List V} {owner : I → J} {v : V} (pattern : HalfSixTerminalPattern paths v)
    (arcs : ∀ i, owner (pattern.triangle.arc i)=owner pattern.triangle.river)
    (cycle : ∀ i, owner (pattern.cycle i)=owner pattern.triangle.river) :
    HalfSixTerminalPattern (rowsOfOwner paths owner (owner pattern.triangle.river)) v where
  triangle := bridgeOnOwner pattern.triangle arcs
  terminal := pattern.terminal
  cycle i := ⟨pattern.cycle i,cycle i⟩
  distinctCycleRows := fun _ _ eq => pattern.distinctCycleRows (congrArg Subtype.val eq)
  river_ne_cycle := fun i eq => pattern.river_ne_cycle i (congrArg Subtype.val eq)
  arc_ne_cycle := fun i j eq => pattern.arc_ne_cycle i j (congrArg Subtype.val eq)
  firstCorner := pattern.firstCorner
  secondCorner := pattern.secondCorner
  outStep := pattern.outStep
  middleStep := pattern.middleStep
  inStep := pattern.inStep
  earlier := pattern.earlier

/-- High-girth support gluing is valid for arbitrary row ownership.
Different supports may carry different numbers and shapes of rows. -/
theorem halfSixIntervalTrianglesSafe_iff_on_owners_and_cross_terminals
    {I J V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (owner : I → J) (supports : J → List V)
    (on : ∀ {i x}, x∈paths i → x∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    HalfSixIntervalTrianglesSafe paths ↔
      (∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : I // owner i=g} => paths i.val)) ∧
      (∀ v (pattern : HalfSixTerminalPattern paths v),
        owner (pattern.cycle 2) ≠ owner pattern.triangle.river → pattern.cycle 0≤pattern.cycle 2) := by
  constructor
  · intro safe
    refine ⟨fun g => ?_,fun v pattern _ => safe.1 v pattern⟩
    let includeOwner : {i : I // owner i=g} ↪o I :=
      ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩
    exact safe.of_projection includeOwner id (fun {_ _ _} step => step)
  · rintro ⟨localSafe,cross⟩
    constructor
    · intro v pattern
      let g := owner pattern.triangle.river
      by_cases same : owner (pattern.cycle 2)=g
      · have arcOwners := pattern.triangle.owners_eq_river_of_egirth owner
          (fun {_ _} => on) (cutoff := 3) (by decide) girth
        have cycleOwners : ∀ i, owner (pattern.cycle i)=g := fun i =>
          ((DirectedRowTriangle.ofTerminalPattern pattern).owners_eq_of_egirth owner
            (fun {_ _} => on) girth i).trans same
        exact (localSafe g).1 v (terminalPatternOnOwner pattern arcOwners cycleOwners)
      · exact cross v pattern same
    · intro bridge cycle j hit
      let g := owner bridge.river
      obtain ⟨arcOwners,cycleOwners⟩ := threeBridge_directedRowTriangle_same_support_of_shared_row
        bridge cycle owner (fun {_ _} => on) girth hit.usesRow
      apply (localSafe g).2 (bridgeOnOwner bridge arcOwners) (triangleOnOwner cycle cycleOwners) j
      rcases hit with ⟨i,same,first,last⟩ | ⟨same,first,middle,last⟩
      · exact Or.inl ⟨i,Subtype.ext same,first,last⟩
      · exact Or.inr ⟨Subtype.ext same,first,middle,last⟩

/-- A short bridge cannot involve more than one owner when support girth
exceeds twice the cutoff. Half exclusion can therefore be checked owner by owner. -/
theorem halfBridgeFree_iff_on_owners_of_egirth {I J V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (owner : I → J) (supports : J → List V) (cutoff : ℕ)
    (on : ∀ {i x}, x∈paths i → x∈supports (owner i))
    (girth : ((2*cutoff:ℕ):ℕ∞)<(pathIncidenceGraph supports).egirth) :
    HalfBridgeFree (Before paths) cutoff ↔
      ∀ g, HalfBridgeFree (Before (fun i : {i : I // owner i=g} => paths i.val)) cutoff := by
  constructor
  · intro free g k size b earlier
    exact free size (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step)) earlier
  · intro free k size b earlier
    have arcs := b.owners_eq_river_of_egirth owner (fun {_ _} => on) size girth
    exact free (owner b.river) size (bridgeOnOwner b arcs) earlier


/-- Full bridge exclusion also reduces to the individual owners when
support incidence girth exceeds twice the cutoff. -/
theorem bridgeFree_iff_on_owners_of_egirth {I J V : Type*} [DecidableEq V]
    (paths : I → List V) (owner : I → J) (supports : J → List V) (cutoff : ℕ)
    (on : ∀ {i x}, x∈paths i → x∈supports (owner i))
    (girth : ((2*cutoff:ℕ):ℕ∞)<(pathIncidenceGraph supports).egirth) :
    BridgeFree (Before paths) cutoff ↔
      ∀ g, BridgeFree (Before (fun i : {i : I // owner i=g} => paths i.val)) cutoff := by
  constructor
  · intro free g k size
    exact ⟨fun b => (free size).false (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))⟩
  · intro free k size
    refine ⟨fun b => ?_⟩
    have arcs := b.owners_eq_river_of_egirth owner (fun {_ _} => on) size girth
    exact (free (owner b.river) size).false (bridgeOnOwner b arcs)

/-- On owner-ordered rows, the cross-owner test uses only the motifs on
the individual supports and their shared ambient labels. -/
theorem crossOwnerTerminalArrivals_iff_local_roles {I J V : Type*}
    [LinearOrder I] [LinearOrder J] [DecidableEq V]
    (paths : I → List V) (owner : I → J) (monotone : Monotone owner) (supports : J → List V)
    (on : ∀ {i x}, x∈paths i → x∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    (∀ v (pattern : HalfSixTerminalPattern paths v),
      owner (pattern.cycle 2)≠owner pattern.triangle.river → pattern.cycle 0≤pattern.cycle 2) ↔
      ∀ ⦃early late : J⦄, early<late →
        ∀ (bridge : Bridge (Before (fun i : {i : I // owner i=late} => paths i.val)) 1)
          (cycle : DirectedRowTriangle (fun i : {i : I // owner i=early} => paths i.val)),
          bridge.vertex 2=cycle.vertex 0 → cycle.row 0≤cycle.row 2 := by
  constructor
  · intro cross early late earlier bridge cycle meets
    let placed : Bridge (Before paths) 1 :=
      bridge.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step)
    have ordered {a : {i : I // owner i=early}} {b : {i : I // owner i=late}} : a.val<b.val := by
      by_contra! reversed
      have back := monotone reversed
      rw [a.property,b.property] at back
      exact earlier.not_ge back
    have distinct {a : {i : I // owner i=late}} {b : {i : I // owner i=early}} : a.val≠b.val :=
      (ordered (a := b) (b := a)).ne'
    let pattern : HalfSixTerminalPattern paths (cycle.vertex 0) :=
      { triangle := placed
        terminal := meets
        cycle := Subtype.val ∘ cycle.row
        distinctCycleRows := Subtype.val_injective.comp cycle.distinctRows
        river_ne_cycle := fun _ => distinct
        arc_ne_cycle := fun _ _ => distinct
        firstCorner := cycle.vertex 1
        secondCorner := cycle.vertex 2
        outStep := cycle.step 0
        middleStep := cycle.step 1
        inStep := cycle.step 2
        earlier := ordered }
    have apart : owner (pattern.cycle 2)≠owner pattern.triangle.river := by
      change owner (cycle.row 2).val≠owner bridge.river.val
      rw [(cycle.row 2).property,bridge.river.property]
      exact earlier.ne
    exact cross _ pattern apart
  · intro roles v pattern apart
    let bridge := pattern.triangle
    let cycle := DirectedRowTriangle.ofTerminalPattern pattern
    have ordered : owner (pattern.cycle 2)<owner bridge.river :=
      (monotone pattern.earlier.le).lt_of_ne apart
    have bridgeOwners := bridge.owners_eq_river_of_egirth owner
      (fun {_ _} => on) (cutoff := 3) (by decide) girth
    let c := triangleOnOwner cycle (cycle.owners_eq_of_egirth owner (fun {_ _} => on) girth)
    exact roles ordered (bridgeOnOwner bridge bridgeOwners) c pattern.terminal

/-- Unique intersections on the individual supports glue without an
extra compatibility test. Two different owners have at most one
common vertex when the support incidence girth exceeds four. -/
theorem rows_unique_intersections_iff_on_owners_of_egirth {I J V : Type*}
    (paths : I → List V) (owner : I → J) (supports : J → List V)
    (on : ∀ {i x}, x∈paths i → x∈supports (owner i))
    (girth : (4:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    (∀ ⦃i j x y⦄, i≠j → x∈paths i → x∈paths j → y∈paths i → y∈paths j → x=y) ↔
      (∀ g, ∀ ⦃i j : {i : I // owner i=g}⦄ ⦃x y⦄,
        i≠j → x∈paths i.val → x∈paths j.val → y∈paths i.val → y∈paths j.val → x=y) := by
  constructor
  · intro unique _ i j x y ne xi xj yi yj
    exact unique (fun eq => ne (Subtype.ext eq)) xi xj yi yj
  · intro localUnique i j x y ne xi xj yi yj
    by_cases same : owner i=owner j
    · exact @localUnique (owner j) ⟨i,same⟩ ⟨j,rfl⟩ x y
        (fun eq => ne (congrArg Subtype.val eq)) xi xj yi yj
    · exact pathIncidenceGraph_unique_intersections_of_egirth girth same
        (on xi) (on xj) (on yi) (on yj)


/-- A joint mask for heterogeneous supports is valid exactly when the
erased rows satisfy each owner's local tests and the cross-owner
terminal test. -/
theorem halfSixJointIncidenceCover_iff_erased_owner_properties {J : Type*} {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (mask : Finset (Fin p × Fin n)) (owner : Fin p → J) (supports : J → List (Fin n))
    (on : ∀ {i x}, x∈paths i → x∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    let kept := erasePieceIncidences paths mask
    HalfSixJointIncidenceCover paths mask ↔
      (∀ g,
        (∀ ⦃i j : {i : Fin p // owner i=g}⦄ ⦃x y⦄,
          i≠j → x∈kept i.val → x∈kept j.val → y∈kept i.val → y∈kept j.val → x=y) ∧
        HalfSixIntervalTrianglesSafe (fun i : {i : Fin p // owner i=g} => kept i.val)) ∧
      (∀ v (pattern : HalfSixTerminalPattern kept v),
        owner (pattern.cycle 2)≠owner pattern.triangle.river → pattern.cycle 0≤pattern.cycle 2) := by
  let kept := erasePieceIncidences paths mask
  have remain {i x} (present : x∈kept i) : x∈supports (owner i) :=
    on (mem_erasePieceIncidences.mp present).1
  have intersections := rows_unique_intersections_iff_on_owners_of_egirth kept owner supports
    (fun {_ _} => remain) ((show (4:ℕ∞)<6 by norm_num).trans girth)
  have intervals := halfSixIntervalTrianglesSafe_iff_on_owners_and_cross_terminals kept owner supports
    (fun {_ _} => remain) girth
  have coverIff := halfSixJointIncidenceCover_iff_erased_properties paths simple mask
  dsimp only at coverIff ⊢
  rw [coverIff]
  change (_ ∧ HalfSixIntervalTrianglesSafe kept) ↔ _
  rw [intersections,intervals,← and_assoc,← forall_and]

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
    Bridge (Before (ownerPaths template embed (supportOwner bridge.river))) 1 :=
  bridgeOnOwner bridge arcs

private def restrictCycleToOwner {n t : ℕ} {U V : Type*} [DecidableEq V]
    {template : Fin t → List U} {embed : Fin n → U ↪ V}
    (cycle : DirectedRowTriangle (supportTemplateRows template embed)) {g : Fin n}
    (owners : ∀ i, supportOwner (cycle.row i)=g) : DirectedRowTriangle (ownerPaths template embed g) :=
  triangleOnOwner cycle owners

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
  apply (halfSixIntervalTrianglesSafe_iff_on_owners_and_cross_terminals
    (supportTemplateRows template embed) supportOwner supports
    (fun {_ _} => supportTemplateRows_on_support covered) girth).mpr
  exact ⟨fun g => safe.of_projection (ownerSlot g) (Function.invFun (embed g))
    (fun {_ _ _} => ownerSlot_before simple),cross⟩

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

open SimpleGraph in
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

/-- In an interleaved family, use the actual last cycle row and actual
river row to detect a conflict between two owners at an original vertex. -/
def OwnerTerminalConflictAt {I J V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (owner : I → J) (v : V) (root terminal : J) : Prop :=
  root≠terminal ∧
    ∃ (cycle : DirectedRowTriangle (fun i : {i : I // owner i=root} => paths i.val))
      (bridge : Bridge (Before (fun i : {i : I // owner i=terminal} => paths i.val)) 1),
      cycle.row 2<cycle.row 0 ∧ (cycle.row 2).val<bridge.river.val ∧
        cycle.vertex 0=v ∧ bridge.vertex 2=v

/-- Two owners that have a terminal conflict must get different labels at
that vertex. The relation can use the exact interleaving of the rows. -/
def OwnerTerminalConflictsSeparated {I J V W : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (owner : I → J) (label : J → V → W) : Prop :=
  ∀ ⦃v g h⦄, OwnerTerminalConflictAt paths owner v g h → label g v≠label h v

/-- From a safe relabeling, actual terminal conflicts must be separated.
This direction only needs injectivity of each owner's relabeling. -/
theorem ownerTerminalConflictsSeparated_of_interval_safe {I J V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W]
    (paths : I → List V) (owner : I → J) (label : J → V → W)
    (simple : ∀ i, (paths i).Nodup) (injective : ∀ g, Function.Injective (label g))
    (safe : HalfSixIntervalTrianglesSafe (fun i => (paths i).map (label (owner i)))) :
    OwnerTerminalConflictsSeparated paths owner label := by
  intro v g h conflict same
  obtain ⟨different,cycle,bridge,reverse,earlier,root,terminal⟩ := conflict
  let rows (i : I) := (paths i).map (label (owner i))
  have mappedStep {k : J} {i : {i : I // owner i=k}} {x y}
      (step : Before (fun j : {i : I // owner i=k} => paths j.val) i x y) :
      Before rows i.val (label k x) (label k y) := by
    have mapped := listBefore_map (label k) ((simple i.val).map (injective k)) step
    simpa only [SourceAudit.BeforeIn,rows,i.property] using mapped
  let relabeled := bridge.mapVertices (label h) (injective h)
    (after := Before (fun (i : {i : I // owner i=h}) => (paths i.val).map (label h)))
    (fun i _ _ step => listBefore_map (label h) ((simple i.val).map (injective h)) step)
  let placed : Bridge (Before rows) 1 :=
    relabeled.mapPaths Subtype.val Subtype.val_injective (fun i _ _ step => by
      simpa only [SourceAudit.BeforeIn,rows,i.property] using step)
  have distinct {x : {i : I // owner i=h}} {y : {i : I // owner i=g}} : x.val≠y.val := by
    intro eq
    exact different (y.property.symm.trans ((congrArg owner eq.symm).trans x.property))
  let pattern : HalfSixTerminalPattern rows (label g (cycle.vertex 0)) :=
    { triangle := placed
      terminal := by
        change label h (bridge.vertex 2)=label g (cycle.vertex 0)
        rw [terminal,root,← same]
      cycle := Subtype.val ∘ cycle.row
      distinctCycleRows := Subtype.val_injective.comp cycle.distinctRows
      river_ne_cycle := fun _ => distinct
      arc_ne_cycle := fun _ _ => distinct
      firstCorner := label g (cycle.vertex 1)
      secondCorner := label g (cycle.vertex 2)
      outStep := mappedStep (cycle.step 0)
      middleStep := mappedStep (cycle.step 1)
      inStep := mappedStep (cycle.step 2)
      earlier := earlier }
  exact (not_le_of_gt reverse) (safe.1 _ pattern)

/-- The projection of an owner-wise relabeling preserves the support girth
when it recovers the original labels within each support. -/
theorem pathIncidenceGraph_egirth_le_of_owner_relabeling {J V W : Type*}
    (supports : J → List V) (label : J → V → W) (project : W → V)
    (projects : ∀ g v, v∈supports g → project (label g v)=v) :
    (pathIncidenceGraph supports).egirth≤
      (pathIncidenceGraph (fun g => (supports g).map (label g))).egirth := by
  let ranked (g : J) := (supports g).map (label g)
  have members {g w} (present : w∈ranked g) : project w∈supports g := by
    obtain ⟨v,on,rfl⟩ := List.mem_map.mp present
    rwa [projects g v on]
  refine egirth_le_of_edge_injective_hom
    (pathIncidenceGraph_hom id project (fun {_ _} => members))
    (pathIncidenceGraph_hom_edge_injective id project (fun {_ _} => members) ?_)
  intro i j x y onX onY sameOwner sameVertex
  change i=j at sameOwner
  subst j
  obtain ⟨a,onA,rfl⟩ := List.mem_map.mp onX
  obtain ⟨b,onB,rfl⟩ := List.mem_map.mp onY
  change project (label i a)=project (label i b) at sameVertex
  rw [projects i a onA,projects i b onB] at sameVertex
  subst b
  exact ⟨rfl,rfl⟩

/-- On high-girth supports passing the local interval tests, arbitrary
owner interleaving is safe exactly when the relabeling separates the
conflicts recorded in the actual arrival order. -/
theorem ownerRelabeling_interval_safe_iff_terminalConflictsSeparated {I J V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W]
    (paths : I → List V) (owner : I → J) (supports : J → List V)
    (simple : ∀ i, (paths i).Nodup) (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (label : J → V → W) (project : W → V) (projects : ∀ g v, project (label g v)=v)
    (localSafe : ∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : I // owner i=g} => paths i.val)) :
    HalfSixIntervalTrianglesSafe (fun i => (paths i).map (label (owner i))) ↔
      OwnerTerminalConflictsSeparated paths owner label := by
  constructor
  · exact ownerTerminalConflictsSeparated_of_interval_safe paths owner label simple
      (fun g => (show Function.LeftInverse project (label g) from projects g).injective)
  · intro separates
    let rows (i : I) := (paths i).map (label (owner i))
    let lifted (g : J) := (supports g).map (label g)
    have covered {i w} (present : w∈rows i) : w∈lifted (owner i) := by
      obtain ⟨v,mem,rfl⟩ := List.mem_map.mp present
      exact List.mem_map.mpr ⟨v,on mem,rfl⟩
    have liftedGirth := girth.trans_le (pathIncidenceGraph_egirth_le_of_owner_relabeling
      supports label project (fun g v _ => projects g v))
    have recover (i : I) : (rows i).map project=paths i := by
      rw [List.map_map,show project ∘ label (owner i)=id from funext (projects (owner i))]
      simp
    have step {g : J} {i : {i : I // owner i=g}} {x y}
        (h : Before (fun j : {i : I // owner i=g} => rows j.val) i x y) :
        Before (fun j : {i : I // owner i=g} => paths j.val) i (project x) (project y) := by
      have mapped : ((rows i.val).map project).Nodup := (recover i.val).symm ▸ simple i.val
      simpa only [SourceAudit.BeforeIn,recover i.val] using listBefore_map project mapped h
    apply (halfSixIntervalTrianglesSafe_iff_on_owners_and_cross_terminals rows owner lifted
      (fun {_ _} => covered) liftedGirth).mpr
    refine ⟨fun g => (localSafe g).of_projection (OrderIso.refl _).toOrderEmbedding project
      (fun {_ _ _} h => step h),?_⟩
    intro v pattern apart
    by_contra! reverse
    let globalBridge := pattern.triangle
    let globalCycle := DirectedRowTriangle.ofTerminalPattern pattern
    have arcs := globalBridge.owners_eq_river_of_egirth owner (fun {_ _} => covered) (cutoff := 3)
      (by decide) liftedGirth
    have cycles := globalCycle.owners_eq_of_egirth owner (fun {_ _} => covered) liftedGirth
    let bridge := bridgeOnOwner globalBridge arcs
    let cycle := triangleOnOwner globalCycle cycles
    let b := threeListBridge (bridge.distinctArcs.ne (by decide)) (bridge.river_ne_arc 0) (bridge.river_ne_arc 1)
      (step (bridge.arcStep 0)) (step (bridge.arcStep 1)) (step bridge.riverStep)
    let c := cycle.project id Function.injective_id project (fun {_ _ _} h => step h)
    let g := owner (pattern.cycle 2)
    let h := owner pattern.triangle.river
    have conflict : OwnerTerminalConflictAt paths owner (project v) g h :=
      ⟨apart,c,b,reverse,pattern.earlier,rfl,congrArg project pattern.terminal⟩
    have labelAt {k : J} {i : {i : I // owner i=k}} {w}
        (present : w∈rows i.val) : label k (project w)=w := by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp present
      rw [projects,i.property]
    have atRoot := labelAt (i := cycle.row 0) ((cycle.step 0).1)
    have atTerminal := labelAt (i := bridge.river) (bridge.riverStep.2.1)
    have left : label g (project v)=v := atRoot
    have right : label h (project v)=v := by
      rw [← pattern.terminal]
      exact atTerminal
    exact separates conflict (left.trans right.symm)


/-- Per-owner relabeling preserves unique intersections when they hold
in each original owner family and distinct supports intersect at most once. -/
theorem ownerRelabeling_unique_intersections {I J V W : Type*}
    (paths : I → List V) (owner : I → J) (supports : J → List V)
    (on : ∀ {i v}, v∈paths i → v∈supports (owner i))
    (girth : (4:ℕ∞)<(pathIncidenceGraph supports).egirth)
    (label : J → V → W) (project : W → V) (projects : ∀ g v, project (label g v)=v)
    (localUnique : ∀ ⦃i j x y⦄, owner i=owner j → i≠j →
      x∈paths i → x∈paths j → y∈paths i → y∈paths j → x=y) :
    let rows (i : I) := (paths i).map (label (owner i))
    ∀ ⦃i j x y⦄, i≠j → x∈rows i → x∈rows j → y∈rows i → y∈rows j → x=y := by
  let rows (i : I) := (paths i).map (label (owner i))
  let lifted (g : J) := (supports g).map (label g)
  have covered {i w} (present : w∈rows i) : w∈lifted (owner i) := by
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp present
    exact List.mem_map.mpr ⟨v,on mem,rfl⟩
  have liftedGirth := girth.trans_le (pathIncidenceGraph_egirth_le_of_owner_relabeling
    supports label project (fun g v _ => projects g v))
  apply (rows_unique_intersections_iff_on_owners_of_egirth rows owner lifted
    (fun {_ _} => covered) liftedGirth).mpr
  intro g i j x y different xi xj yi yj
  obtain ⟨a,ai,ax⟩ := List.mem_map.mp xi
  obtain ⟨b,bj,bx⟩ := List.mem_map.mp xj
  obtain ⟨c,ci,cy⟩ := List.mem_map.mp yi
  obtain ⟨d,dj,dy⟩ := List.mem_map.mp yj
  have ab : a=b := (projects _ a).symm.trans ((congrArg project (ax.trans bx.symm)).trans (projects _ b))
  have cd : c=d := (projects _ c).symm.trans ((congrArg project (cy.trans dy.symm)).trans (projects _ d))
  have ac : a=c := localUnique (i.property.trans j.property.symm)
    (fun equal => different (Subtype.ext equal)) ai (ab.symm ▸ bj) ci (cd.symm ▸ dj)
  exact ax.symm.trans ((congrArg (label (owner i.val)) ac).trans cy)

/-- A terminal conflict in ordered sublists is already present in the
original rows. The compared vertices and arrival indices are unchanged. -/
theorem OwnerTerminalConflictAt.of_sublist {I J V : Type*} [LinearOrder I] [DecidableEq V]
    {paths kept : I → List V} {owner : I → J} {v : V} {g h : J}
    (conflict : OwnerTerminalConflictAt kept owner v g h)
    (simple : ∀ i, (paths i).Nodup) (sub : ∀ i, (kept i).Sublist (paths i)) :
    OwnerTerminalConflictAt paths owner v g h := by
  obtain ⟨different, cycle, bridge, reverse, earlier, root, terminal⟩ := conflict
  let c : DirectedRowTriangle (fun i : {i : I // owner i = g} => paths i.val) :=
    cycle.project id Function.injective_id id
    (fun {i _ _} edge => listBefore_of_sublist (simple i.val) (sub i.val) edge)
  let b : Bridge (Before (fun i : {i : I // owner i = h} => paths i.val)) 1 :=
    bridge.mapPaths id Function.injective_id
    (fun i _ _ edge => listBefore_of_sublist (simple i.val) (sub i.val) edge)
  exact ⟨different, c, b, reverse, earlier, root, terminal⟩

/-- Every repeated intersection, three-bridge and directed triangle is
contained in one owner, independently of cycles in the chosen supports. -/
structure HalfSixMotifsStayWithinOwners {I J V : Type*} [DecidableEq V]
    (paths : I → List V) (owner : I → J) : Prop where
  intersections : ∀ ⦃i j x y⦄, x ≠ y →
    x ∈ paths i → x ∈ paths j → y ∈ paths i → y ∈ paths j → owner i = owner j
  bridges : ∀ (bridge : Bridge (Before paths) 1) i, owner (bridge.arc i) = owner bridge.river
  triangles : ∀ (cycle : DirectedRowTriangle paths) i, owner (cycle.row i) = owner (cycle.row 2)

theorem HalfSixMotifsStayWithinOwners.of_sublist {I J V : Type*} [DecidableEq V]
    {paths kept : I → List V} {owner : I → J}
    (confined : HalfSixMotifsStayWithinOwners paths owner) (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (kept i).Sublist (paths i)) : HalfSixMotifsStayWithinOwners kept owner where
  intersections {_ _ _ _} distinct xi xj yi yj :=
    confined.intersections distinct ((sub _).subset xi) ((sub _).subset xj)
      ((sub _).subset yi) ((sub _).subset yj)
  bridges b i :=
    confined.bridges (b.mapPaths id Function.injective_id
      (fun j _ _ edge => listBefore_of_sublist (simple j) (sub j) edge)) i
  triangles c i :=
    confined.triangles (c.project id Function.injective_id id
      (fun {j _ _} edge => listBefore_of_sublist (simple j) (sub j) edge)) i

theorem HalfSixMotifsStayWithinOwners.of_egirth {I J V : Type*} [DecidableEq V]
    {paths : I → List V} (owner : I → J) (supports : J → List V)
    (on : ∀ ⦃i x⦄, x ∈ paths i → x ∈ supports (owner i))
    (girth : (6 : ℕ∞) < (pathIncidenceGraph supports).egirth) :
    HalfSixMotifsStayWithinOwners paths owner where
  intersections {_ _ _ _} distinct xi xj yi yj := by
    by_contra across
    exact distinct (pathIncidenceGraph_unique_intersections_of_egirth
      ((show (4 : ℕ∞) < 6 by norm_num).trans girth) across (on xi) (on xj) (on yi) (on yj))
  bridges bridge := bridge.owners_eq_river_of_egirth owner (fun {_ _} h => on h)
    (cutoff := 3) (by decide) girth
  triangles cycle := cycle.owners_eq_of_egirth owner (fun {_ _} h => on h) girth

/-- Once the motifs themselves stay within owners, local tests and the
actual cross-owner terminal conflicts characterize interval safety. -/
theorem halfSixIntervalTrianglesSafe_iff_of_owned_motifs
    {I J V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (owner : I → J) (simple : ∀ i, (paths i).Nodup)
    (confined : HalfSixMotifsStayWithinOwners paths owner) :
    HalfSixIntervalTrianglesSafe paths ↔
      (∀ g, HalfSixIntervalTrianglesSafe (fun i : {i : I // owner i = g} => paths i.val)) ∧
        (∀ ⦃v g h⦄, ¬ OwnerTerminalConflictAt paths owner v g h) := by
  constructor
  · intro safe
    refine ⟨fun g => ?_, ?_⟩
    · let includeOwner : {i : I // owner i = g} ↪o I :=
        ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
      exact safe.of_projection includeOwner id (fun {_ _ _} step => step)
    · have mapped : HalfSixIntervalTrianglesSafe (fun i => (paths i).map id) := by simpa using safe
      intro v g h conflict
      exact ownerTerminalConflictsSeparated_of_interval_safe paths owner (fun _ v => v)
        simple (fun _ => Function.injective_id) mapped conflict rfl
  · rintro ⟨localSafe, noCross⟩
    constructor
    · intro v pattern
      let g := owner (pattern.cycle 2)
      let h := owner pattern.triangle.river
      let cycle := DirectedRowTriangle.ofTerminalPattern pattern
      have arcs := confined.bridges pattern.triangle
      have rows := confined.triangles cycle
      by_cases same : g = h
      · exact (localSafe h).1 v (terminalPatternOnOwner pattern arcs (fun i => (rows i).trans same))
      · by_contra! reverse
        exact @noCross v g h ⟨same, triangleOnOwner cycle rows, bridgeOnOwner pattern.triangle arcs,
          reverse, pattern.earlier, rfl, pattern.terminal⟩
    · intro bridge cycle j hit
      let h := owner bridge.river
      have arcs := confined.bridges bridge
      have rows := confined.triangles cycle
      have shared : owner (cycle.row j) = h := by
        rcases hit.usesRow with river | ⟨i, arc⟩
        · exact congrArg owner river.symm
        · exact (congrArg owner arc.symm).trans (arcs i)
      have oneOwner : ∀ i, owner (cycle.row i) = h := fun i => (rows i).trans ((rows j).symm.trans shared)
      apply (localSafe h).2 (bridgeOnOwner bridge arcs) (triangleOnOwner cycle oneOwner) j
      rcases hit with ⟨i, same, first, last⟩ | ⟨same, first, middle, last⟩
      · exact Or.inl ⟨i, Subtype.ext same, first, last⟩
      · exact Or.inr ⟨Subtype.ext same, first, middle, last⟩

/-- Connect two distinct rows when they participate in the same repeated
intersection, three-bridge or directed triangle. -/
def halfSixMotifGraph {I V : Type*} [DecidableEq V] (paths : I → List V) : SimpleGraph I where
  Adj i j := i ≠ j ∧
    ((∃ x y, x ≠ y ∧ x ∈ paths i ∧ x ∈ paths j ∧ y ∈ paths i ∧ y ∈ paths j) ∨
     (∃ b : Bridge (Before paths) 1, b.UsesRow i ∧ b.UsesRow j) ∨
     (∃ (c : DirectedRowTriangle paths) (s t : Fin 3), c.row s = i ∧ c.row t = j))
  symm := ⟨by
    rintro i j ⟨different, ⟨x, y, distinct, xi, xj, yi, yj⟩ | ⟨b, left, right⟩ |
      ⟨c, a, b, left, right⟩⟩
    · exact ⟨different.symm, Or.inl ⟨x, y, distinct, xj, xi, yj, yi⟩⟩
    · exact ⟨different.symm, Or.inr (Or.inl ⟨b, right, left⟩)⟩
    · exact ⟨different.symm, Or.inr (Or.inr ⟨c, b, a, right, left⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- This partition confines the motifs, and every other confining ownership
is constant on its connected components. -/
theorem halfSixMotifGraph_component_ownership {I V : Type*} [DecidableEq V]
    (paths : I → List V) :
    HalfSixMotifsStayWithinOwners paths (halfSixMotifGraph paths).connectedComponentMk ∧
      ∀ {J : Type*} {owner : I → J}, HalfSixMotifsStayWithinOwners paths owner →
        ∀ ⦃i j⦄, (halfSixMotifGraph paths).connectedComponentMk i =
          (halfSixMotifGraph paths).connectedComponentMk j → owner i = owner j := by
  classical
  let G := halfSixMotifGraph paths
  have same {i j} (rel : G.Adj i j) : G.connectedComponentMk i = G.connectedComponentMk j :=
    SimpleGraph.ConnectedComponent.sound rel.reachable
  constructor
  · constructor
    · intro i j x y xy xi xj yi yj
      by_cases ij : i = j
      · exact congrArg G.connectedComponentMk ij
      · exact same ⟨ij, Or.inl ⟨x, y, xy, xi, xj, yi, yj⟩⟩
    · intro triangle i
      exact same ⟨(triangle.river_ne_arc i).symm, Or.inr (Or.inl
        ⟨triangle, Or.inr ⟨i, rfl⟩, Or.inl rfl⟩)⟩
    · intro cycle i
      by_cases iLast : i = 2
      · rw [iLast]
      · exact same ⟨cycle.distinctRows.ne iLast, Or.inr (Or.inr ⟨cycle, i, 2, rfl, rfl⟩)⟩
  · intro J owner confined i j component
    have alongEdge {a b : I} (edge : G.Adj a b) : owner a = owner b := by
      obtain ⟨_, ⟨x, y, different, xa, xb, ya, yb⟩ | ⟨bridge, left, right⟩ |
        ⟨cycle, s, t, left, right⟩⟩ := edge
      · exact confined.intersections different xa xb ya yb
      · have atRiver {i} (used : bridge.UsesRow i) : owner i = owner bridge.river := by
          rcases used with river | ⟨arc, atArc⟩
          · exact congrArg owner river.symm
          · exact (congrArg owner atArc.symm).trans (confined.bridges bridge arc)
        exact (atRiver left).trans (atRiver right).symm
      · exact (congrArg owner left.symm).trans <|
          (confined.triangles cycle s).trans <|
          (confined.triangles cycle t).symm.trans (congrArg owner right)
    have reachable : G.Reachable i j := SimpleGraph.ConnectedComponent.exact component
    obtain ⟨walk⟩ := reachable
    clear component
    induction walk with
    | nil => rfl
    | cons edge tail ih => exact (alongEdge edge).trans ih

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => SourceAudit.BeforeIn

private def crossTerminalVertices (g : Fin 2) : Fin 5 → Fin 9 :=
  if g=0 then ![0,1,2,3,4] else ![5,6,3,7,8]

def crossTerminalEmbed (g : Fin 2) : Fin 5 ↪ Fin 9 :=
  ⟨crossTerminalVertices g,by fin_cases g <;> decide⟩

def crossTerminalSupports (g : Fin 2) : List (Fin 9) :=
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
