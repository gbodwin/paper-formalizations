import OnlineReachabilityPreservers.HalfFiveCombinedResidualRepair

/-! Complete marking for the half-five residual criterion. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Use the reciprocal rule at incidences with an opposite comparison,
and mark the other incidences with their own row label. -/
noncomputable def maximalCompatibleOppositeMarks (rows : Fin p → List V)
    (i : Fin p) (x : V) : Option (Fin p) :=
  if ∃ j, OppositeAtVertex rows x i j then markReciprocalOppositeCohorts rows i x else some i

/-- The additional self-labels never occur in an opposite quartet. -/
theorem maximalCompatibleOppositeMarks_compatible (rows : Fin p → List V) :
    MarkedOppositeCohorts rows (maximalCompatibleOppositeMarks rows) := by
  intro i j x y forward backward
  have xi : ∃ k, OppositeAtVertex rows x i k := ⟨j, y, Or.inl ⟨forward, backward⟩⟩
  have yi : ∃ k, OppositeAtVertex rows y i k := ⟨j, x, Or.inr ⟨backward, forward⟩⟩
  have xj : ∃ k, OppositeAtVertex rows x j k := ⟨i, y, Or.inr ⟨forward, backward⟩⟩
  have yj : ∃ k, OppositeAtVertex rows y j k := ⟨i, x, Or.inl ⟨backward, forward⟩⟩
  simpa only [maximalCompatibleOppositeMarks, ite_eq_left xi, ite_eq_left yi,
    ite_eq_left xj, ite_eq_left yj] using
    (markedOppositeCohorts_markReciprocalOppositeCohorts rows forward backward)

/-- Every incidence that any compatible assignment marks is marked
by the canonical assignment. -/
theorem maximalCompatibleOppositeMarks_marks_of_compatible {rows : Fin p → List V}
    {marked : Fin p → V → Option (Fin p)} (compatible : MarkedOppositeCohorts rows marked)
    {i : Fin p} {x : V} (tag : marked i x ≠ none) :
    maximalCompatibleOppositeMarks rows i x ≠ none := by
  intro canonicalNone
  by_cases opposite : ∃ j, OppositeAtVertex rows x i j
  · have noX : markReciprocalOppositeCohorts rows i x = none := by
      simpa only [maximalCompatibleOppositeMarks, ite_eq_left opposite] using canonicalNone
    obtain ⟨j, y, forward | backward⟩ := opposite
    · rcases markedOppositeCohorts_markReciprocalOppositeCohorts rows forward.1 forward.2 with no | yes
      · exact tag (unmarkedRowOppositeGraph_reciprocal_le rows marked compatible i
          ⟨⟨j, Or.inl forward⟩, noX, no.2.1⟩).2.1
      · exact Option.some_ne_none _ (yes.1.symm.trans noX)
    · rcases markedOppositeCohorts_markReciprocalOppositeCohorts rows backward.2 backward.1 with no | yes
      · exact tag (unmarkedRowOppositeGraph_reciprocal_le rows marked compatible i
          ⟨⟨j, Or.inr backward⟩, noX, no.1⟩).2.1
      · exact Option.some_ne_none _ (yes.2.1.symm.trans noX)
  · exact Option.some_ne_none _ (by simpa only [maximalCompatibleOppositeMarks, ite_eq_right opposite]
      using canonicalNone)

/-- The canonical marking maximizes the protected incidence count
over all compatible assignments on the same rows. -/
theorem protectedIncidenceCount_le_maximalCompatibleOppositeMarks {rows : Fin p → List V}
    {marked : Fin p → V → Option (Fin p)} (compatible : MarkedOppositeCohorts rows marked) :
    protectedIncidenceCount rows marked ≤ protectedIncidenceCount rows (maximalCompatibleOppositeMarks rows) := by
  unfold protectedIncidenceCount
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro x inMarked
  obtain ⟨listed, tag⟩ := mem_filter.mp inMarked
  exact mem_filter.mpr ⟨listed, maximalCompatibleOppositeMarks_marks_of_compatible compatible tag⟩

/-- Adding marks embeds the remaining incidence graph by the identity
on its row-label pairs. -/
def residualIncidenceGraph_embedding_of_more_marks {rows : Fin p → List V}
    {old new : Fin p → V → Option (Fin p)}
    (more : ∀ i x, new i x = none → old i x = none) :
    residualIncidenceGraph rows new ↪g residualIncidenceGraph rows old where
  toFun a := ⟨a.val, a.property.1, more _ _ a.property.2⟩
  inj' := fun _ _ eq => Subtype.ext (congrArg (fun z : ResidualRowIncidence rows old => z.val) eq)
  map_rel_iff' := by
    intro a b
    constructor
    · intro edge
      exact ⟨edge.1, edge.2.1, a.property.2, edge.1.symm ▸ b.property.2⟩
    · intro edge
      exact ⟨edge.1, edge.2.1, more _ _ a.property.2, edge.1.symm ▸ more _ _ b.property.2⟩

omit [Fintype V] in
/-- A compatible additional marking can delete only whole opposite
components. In particular, no edge leaves the image of the embedding. -/
theorem residualIncidenceGraph_embedding_range_closed {rows : Fin p → List V}
    {old new : Fin p → V → Option (Fin p)}
    (more : ∀ i x, new i x = none → old i x = none)
    (compatible : MarkedOppositeCohorts rows new)
    (a : ResidualRowIncidence rows new) (b : ResidualRowIncidence rows old)
    (edge : (residualIncidenceGraph rows old).Adj
      (residualIncidenceGraph_embedding_of_more_marks more a) b) :
    ∃ v, residualIncidenceGraph_embedding_of_more_marks more v = b := by
  have same : a.val.1 = b.val.1 := edge.1
  have tag : new a.val.1 b.val.2 = none := by
    obtain ⟨j, forward | backward⟩ := edge.2.1
    · rcases compatible forward.1 forward.2 with no | yes
      · exact no.2.1
      · exact (Option.some_ne_none _ (yes.1.symm.trans a.property.2)).elim
    · rcases compatible backward.2 backward.1 with no | yes
      · exact no.1
      · exact (Option.some_ne_none _ (yes.2.1.symm.trans a.property.2)).elim
  exact ⟨⟨b.val, b.property.1, same ▸ tag⟩, Subtype.ext rfl⟩

section ClosedGraphEmbedding

variable {A B : Type*} {H : SimpleGraph A} {G : SimpleGraph B}

/-- Walks starting in a neighbor-closed image lift along the embedding. -/
private theorem liftReachable_of_closed_embedding (embed : H ↪g G)
    (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b)
    {x y : B} (path : G.Reachable x y) :
    ∀ a, embed a = x → ∃ b, embed b = y ∧ H.Reachable a b := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil =>
    intro a image
    exact ⟨a, image, Reachable.refl _⟩
  | cons step rest ih =>
    intro a image
    rw [← image] at step
    obtain ⟨middle, atMiddle⟩ := closed a _ step
    obtain ⟨b, atEnd, reached⟩ := ih middle atMiddle
    rw [← atMiddle] at step
    exact ⟨b, atEnd, ((embed.map_rel_iff).mp step).reachable.trans reached⟩

/-- A neighbor-closed embedding induces an injection on connected components. -/
theorem componentMap_injective_of_closed_embedding (embed : H ↪g G)
    (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b) :
    Function.Injective (ConnectedComponent.map embed.toHom) :=
  ConnectedComponent.ind₂ fun x y eq => by
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk] at eq
    obtain ⟨b, image, reached⟩ :=
      liftReachable_of_closed_embedding embed closed (ConnectedComponent.exact eq) x rfl
    exact ConnectedComponent.sound ((embed.injective image) ▸ reached)

/-- Each surviving component has exactly the same labels and edges
as its image component. -/
noncomputable def componentSupportEquiv_of_closed_embedding (embed : H ↪g G)
    (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b) (c : H.ConnectedComponent) :
    ↥c.supp ≃ ↥(c.map embed.toHom).supp := by
  let send (a : ↥c.supp) : ↥(c.map embed.toHom).supp :=
    ⟨embed a.val, by
      have eq := (ConnectedComponent.mem_supp_iff c a.val).mp a.property
      exact (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.map_mk _ _).symm.trans (congrArg (ConnectedComponent.map embed.toHom) eq))⟩
  apply Equiv.ofBijective send
  constructor
  · intro a b same
    exact Subtype.ext (embed.injective (congrArg Subtype.val same))
  · intro b
    obtain ⟨a, rfl⟩ := ConnectedComponent.exists.mp
      (show ∃ component : H.ConnectedComponent, component = c from ⟨c, rfl⟩)
    have same := (ConnectedComponent.mem_supp_iff _ _).mp b.property
    have actual : G.connectedComponentMk b.val = G.connectedComponentMk (embed a) :=
      same.trans (ConnectedComponent.map_mk _ _)
    obtain ⟨z, image, reached⟩ := liftReachable_of_closed_embedding embed closed
      (ConnectedComponent.exact actual.symm) a rfl
    exact ⟨⟨z, ConnectedComponent.sound reached.symm⟩, Subtype.ext image⟩

private theorem phaseComponentSize_eq_card_support {W : Type*} [Fintype W]
    {F : SimpleGraph W} (c : F.ConnectedComponent) :
    phaseComponentSize c = Fintype.card ↥c.supp := by
  rw [phaseComponentSize, Fintype.card_of_subtype]
  intro x
  simp

private theorem closedEmbedding_phaseComponentSize [Fintype A] [Fintype B]
    (embed : H ↪g G) (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b)
    (c : H.ConnectedComponent) : phaseComponentSize c = phaseComponentSize (c.map embed.toHom) := by
  rw [phaseComponentSize_eq_card_support, phaseComponentSize_eq_card_support]
  exact Fintype.card_congr (componentSupportEquiv_of_closed_embedding embed closed c)

private theorem closedEmbedding_degree_eq [Fintype A] [Fintype B]
    (embed : H ↪g G) (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b) (a : A) :
    H.degree a = G.degree (embed a) := by
  let forward (b : H.neighborSet a) : G.neighborSet (embed a) :=
    ⟨embed b.val, (embed.map_rel_iff).mpr b.property⟩
  have bijective : Function.Bijective forward := by
    constructor
    · intro u v same
      exact Subtype.ext (embed.injective (congrArg Subtype.val same))
    · intro b
      obtain ⟨v, value⟩ := closed a b.val b.property
      have edge : H.Adj a v := (embed.map_rel_iff).mp (value.symm ▸ b.property)
      exact ⟨⟨v, edge⟩, Subtype.ext value⟩
  simpa only [card_neighborSet_eq_degree] using Fintype.card_congr (Equiv.ofBijective forward bijective)

private theorem closedEmbedding_mask_safe (embed : H ↪g G) (s : Finset B)
    (safe : HasAtMostOneNeighbor G.Adj s) :
    HasAtMostOneNeighbor H.Adj (s.preimage embed embed.injective.injOn) := by
  intro a b d onA onB onD ab ad
  exact embed.injective (safe (mem_preimage.mp onA) (mem_preimage.mp onB) (mem_preimage.mp onD)
    (ab.imp (embed.map_rel_iff.mpr) (embed.map_rel_iff.mpr))
    (ad.imp (embed.map_rel_iff.mpr) (embed.map_rel_iff.mpr)))

private theorem closedEmbedding_mask_card (embed : H ↪g G)
    (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b) (c : H.ConnectedComponent)
    {s : Finset B} (inside : ∀ b ∈ s, b ∈ (c.map embed.toHom).supp) :
    (s.preimage embed embed.injective.injOn).card = s.card := by
  rw [Finset.card_preimage]
  congr 1
  apply filter_eq_self.mpr
  intro b on
  obtain ⟨a, image⟩ :=
    (componentSupportEquiv_of_closed_embedding embed closed c).surjective ⟨b, inside b on⟩
  exact ⟨a.val, congrArg Subtype.val image⟩

private theorem occupiedMaskEndpoints_preimage (embed : H ↪g G)
    (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b) (s : Finset B) :
    occupiedMaskEndpoints H (s.preimage embed embed.injective.injOn) =
      (occupiedMaskEndpoints G s).preimage embed embed.injective.injOn := by
  ext a
  simp only [occupiedMaskEndpoints, mem_filter, mem_preimage]
  constructor
  · rintro ⟨onA, b, onB, adj⟩
    exact ⟨onA, embed b, onB, (embed.map_rel_iff).mpr adj⟩
  · rintro ⟨onA, b, onB, adj⟩
    obtain ⟨v, eq⟩ := closed a b adj
    exact ⟨onA, v, eq.symm ▸ onB, (embed.map_rel_iff).mp (eq.symm ▸ adj)⟩

private theorem closedEmbedding_pullback_fixed [Fintype A] [Fintype B]
    (embed : H ↪g G) (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b)
    (c : H.ConnectedComponent) (mask : BudgetedFixedComponentMask (c.map embed.toHom)) :
    Nonempty (BudgetedFixedComponentMask c) := by
  have inj := componentMap_injective_of_closed_embedding embed closed
  have inside : ∀ b ∈ mask.kept, b ∈ (c.map embed.toHom).supp := mask.inside
  refine ⟨⟨mask.kept.preimage embed embed.injective.injOn, ?_, closedEmbedding_mask_safe embed _ mask.safe, ?_⟩⟩
  · intro a on
    apply inj
    exact (ConnectedComponent.map_mk _ _).trans (mask.inside _ (mem_preimage.mp on))
  · have activeInside : ∀ b ∈ occupiedMaskEndpoints G mask.kept, b ∈ (c.map embed.toHom).supp :=
      fun b on => inside b (mem_filter.mp on).1
    rw [closedEmbedding_phaseComponentSize embed closed c, occupiedMaskEndpoints_preimage embed closed,
      closedEmbedding_mask_card embed closed c inside, closedEmbedding_mask_card embed closed c activeInside]
    exact mask.balance

private theorem closedEmbedding_pullback_passive [Fintype A] [Fintype B]
    (embed : H ↪g G) (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b)
    (c : H.ConnectedComponent) (data : PassiveComponentMasks (c.map embed.toHom)) :
    Nonempty (PassiveComponentMasks c) := by
  have inj := componentMap_injective_of_closed_embedding embed closed
  let kept (a : Fin data.count) := (data.mask a).preimage embed embed.injective.injOn
  refine ⟨⟨data.count, data.positive, kept, ?_, fun a => closedEmbedding_mask_safe embed _ (data.safe a), ?_, ?_⟩⟩
  · intro a x on
    apply inj
    exact (ConnectedComponent.map_mk _ _).trans (data.inside a _ (mem_preimage.mp on))
  · have sizes (a : Fin data.count) : (kept a).card = (data.mask a).card :=
      closedEmbedding_mask_card embed closed c (data.inside a)
    simpa only [closedEmbedding_phaseComponentSize embed closed c, sizes] using data.mass
  · intro d whereD
    let edge : G.Dart := ⟨(embed d.fst, embed d.snd), (embed.map_rel_iff).mpr d.adj⟩
    have edgeOn : G.connectedComponentMk edge.fst = c.map embed.toHom := by
      change G.connectedComponentMk (embed d.fst) = c.map embed.toHom
      exact (ConnectedComponent.map_mk embed.toHom d.fst).symm.trans
        (congrArg (ConnectedComponent.map embed.toHom) whereD)
    convert data.edgeBound edge edgeOn using 2
    apply congrArg Finset.card
    ext a
    simp [kept, edge, mem_preimage]

end ClosedGraphEmbedding

/-- The three local certificates used by the half-five selection. -/
def hasLocalResidualMask {W : Type*} [Fintype W] {H : SimpleGraph W} (c : H.ConnectedComponent) : Prop :=
  Nonempty (BudgetedFixedComponentMask c) ∨ Nonempty (PassiveComponentMasks c) ∨
    ∀ v ∈ c.supp, H.degree v ≤ 2

private theorem hasLocalResidualMask_of_closedEmbedding {A B : Type*}
    [Fintype A] [Fintype B] {H : SimpleGraph A} {G : SimpleGraph B} (embed : H ↪g G)
    (closed : ∀ a b, G.Adj (embed a) b → ∃ v, embed v = b) (c : H.ConnectedComponent)
    (covered : hasLocalResidualMask (c.map embed.toHom)) : hasLocalResidualMask c := by
  rcases covered with fixed | passive | degree
  · obtain ⟨mask⟩ := fixed
    exact Or.inl (closedEmbedding_pullback_fixed embed closed c mask)
  · obtain ⟨data⟩ := passive
    exact Or.inr (Or.inl (closedEmbedding_pullback_passive embed closed c data))
  · refine Or.inr (Or.inr ?_)
    intro a on
    rw [closedEmbedding_degree_eq embed closed a]
    apply degree
    exact (ConnectedComponent.map_mk _ _).symm.trans (congrArg (ConnectedComponent.map embed.toHom) on)

/-- Exactly the components without any usable local certificate must
be omitted for a fixed marking. -/
noncomputable def uncertifiedResidualComponents (rows : Fin p → List V)
    (marked : Fin p → V → Option (Fin p)) :
    Finset (residualIncidenceGraph rows marked).ConnectedComponent :=
  univ.filter fun c => ¬ hasLocalResidualMask c

theorem hasLocalResidualMask_of_notMem_uncertifiedResidualComponents {rows : Fin p → List V}
    {marked : Fin p → V → Option (Fin p)} {c : (residualIncidenceGraph rows marked).ConnectedComponent}
    (on : c ∉ uncertifiedResidualComponents rows marked) : hasLocalResidualMask c := by
  simpa [uncertifiedResidualComponents] using on

/-- The canonical marking protects at least as many incidences as any
compatible assignment and cannot increase the mass of uncertified
components. Hence it suffices for the combined loss test. -/
theorem exists_compatible_omission_budget_iff_maximal_marks (rows : Fin p → List V)
    (removed M : ℕ) :
    (∃ marked : Fin p → V → Option (Fin p), MarkedOppositeCohorts rows marked ∧
      ∃ omitted : Finset (residualIncidenceGraph rows marked).ConnectedComponent,
        (∀ c ∉ omitted, hasLocalResidualMask c) ∧
        120 * (removed + ∑ c ∈ omitted, phaseComponentSize c) ≤
          M + 80 * protectedIncidenceCount rows marked) ↔
    120 * (removed + ∑ c ∈ uncertifiedResidualComponents rows (maximalCompatibleOppositeMarks rows),
        phaseComponentSize c) ≤ M + 80 * protectedIncidenceCount rows (maximalCompatibleOppositeMarks rows) := by
  constructor
  · rintro ⟨marked, compatible, omitted, shape, cost⟩
    let canonical := maximalCompatibleOppositeMarks rows
    let missing := uncertifiedResidualComponents rows canonical
    have more (i : Fin p) (x : V) (none : canonical i x = Option.none) : marked i x = Option.none := by
      by_contra mark
      exact maximalCompatibleOppositeMarks_marks_of_compatible compatible mark none
    let embed := residualIncidenceGraph_embedding_of_more_marks (rows := rows) more
    let send := ConnectedComponent.map embed.toHom
    have closed := residualIncidenceGraph_embedding_range_closed more (maximalCompatibleOppositeMarks_compatible rows)
    have injective : Function.Injective send := componentMap_injective_of_closed_embedding embed closed
    have within : missing.image send ⊆ omitted := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
      by_contra on
      exact (mem_filter.mp hc).2 (hasLocalResidualMask_of_closedEmbedding embed closed c (shape (send c) on))
    have loss : (∑ c ∈ missing, phaseComponentSize c) ≤ ∑ d ∈ omitted, phaseComponentSize d := by
      calc
        _ = ∑ c ∈ missing, phaseComponentSize (send c) :=
          sum_congr rfl fun c _ => closedEmbedding_phaseComponentSize embed closed c
        _ = ∑ d ∈ missing.image send, phaseComponentSize d := (sum_image injective.injOn).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg within (fun _ _ _ => Nat.zero_le _)
    have marks : protectedIncidenceCount rows marked ≤ protectedIncidenceCount rows canonical :=
      protectedIncidenceCount_le_maximalCompatibleOppositeMarks compatible
    change 120 * (removed + ∑ c ∈ missing, phaseComponentSize c) ≤ M + 80 * protectedIncidenceCount rows canonical
    omega
  · intro cost
    exact ⟨maximalCompatibleOppositeMarks rows, maximalCompatibleOppositeMarks_compatible rows,
      uncertifiedResidualComponents rows (maximalCompatibleOppositeMarks rows),
      fun _ on => hasLocalResidualMask_of_notMem_uncertifiedResidualComponents on, cost⟩

/-- Apply the joint loss test directly to the canonical marking and
the components that fail the local mask criterion. -/
theorem regularization_list_frozen_half_five_of_canonical_residual_budget {n p : ℕ}
    (rows restricted : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (sub : ∀ i, (restricted i).Sublist (rows i))
    (removed : ℕ) (account : (∑ i, (rows i).length) ≤ (∑ i, (restricted i).length) + removed)
    (cost : 120 * (removed + ∑ c ∈ uncertifiedResidualComponents restricted
        (maximalCompatibleOppositeMarks restricted), phaseComponentSize c) ≤
      (∑ i, (rows i).length) + 80 * protectedIncidenceCount restricted (maximalCompatibleOppositeMarks restricted))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  regularization_list_frozen_half_five_of_restricted_masks_with_omissions rows restricted
    simple free sub removed account _ (maximalCompatibleOppositeMarks_compatible restricted)
    _ (fun _ on => hasLocalResidualMask_of_notMem_uncertifiedResidualComponents on)
    cost hn hp dense long

end OnlineReachabilityPreservers
