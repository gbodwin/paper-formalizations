import OnlineReachabilityPreservers.HalfFiveDenseNestedTileAudit
import OnlineReachabilityPreservers.HalfFiveMaximalOppositeMarks

/-! A dense half-five-free family outside the zero-erasure omission criterion. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset SimpleGraph
open scoped Classical Prod.Lex

noncomputable section

local instance denseMarkGroupFintype (w q r : ℕ) : Fintype (RectangularSupportGroup w q r) := by
  classical
  let _ := Fintype.ofFinite (ReducedWordBall (w*q) r)
  exact inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (w*q) r)))

local instance denseMarkGroupOrder (w q r : ℕ) : LinearOrder (RectangularSupportGroup w q r) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin (RectangularSupportGroup w q r)).injective

variable {s w : ℕ}

private def denseTileRow (a : LayeredOwner w (omittedTileOwnerCount s*3) 10)
    (g : Fin (omittedTileOwnerCount s)) (i : Fin 3) : OmittedTileOuterRow s w :=
  rectangularLayer a (finProdFinEquiv (g,i))

private def denseTileLabel (a : LayeredOwner w (omittedTileOwnerCount s*3) 10)
    (g : Fin (omittedTileOwnerCount s)) (x : Fin 5) : OmittedTileOuterVertex s w :=
  (a,omittedTileLabelMap s g x)

private theorem denseTileRow_injective (a : LayeredOwner w (omittedTileOwnerCount s*3) 10)
    (g : Fin (omittedTileOwnerCount s)) : Function.Injective (denseTileRow a g) := by
  intro i j same
  exact congrArg Prod.snd (finProdFinEquiv.injective
    (congrArg (fun r : OmittedTileOuterRow s w => (ofLex r).1) same))

private theorem denseTileStep (a : LayeredOwner w (omittedTileOwnerCount s*3) 10)
    (g : Fin (omittedTileOwnerCount s)) {i x y} (step : BeforeIn omittedTileRows i x y) :
    BeforeIn (omittedTileDenseRows s w) (denseTileRow a g i) (denseTileLabel a g x) (denseTileLabel a g y) := by
  let rows := supportTemplateRows omittedTileRows (omittedTileLabelMap s)
  have simple (j : Fin (omittedTileOwnerCount s*3)) : (rows j).Nodup :=
    ((omittedTile_valid.2 (finProdFinEquiv.symm j).2).2).map (omittedTileLabelMap s _).injective
  apply rectangularLayeredRows_step (tile := rows) simple a (i := denseTileRow a g i) rfl
  change BeforeIn rows (finProdFinEquiv (g,i)) (omittedTileLabelMap s g x) (omittedTileLabelMap s g y)
  simpa only [BeforeIn,rows,supportTemplateRows,Equiv.symm_apply_apply] using
    (mappedTemplate_before_iff (omittedTileLabelMap s g) (omittedTile_valid.2 i).2).mpr step

/-- Every compatible mark on the glued dense family is absent at each
occupied cell. Pull back the marks along the row and label maps of its tile. -/
theorem omittedTileDenseRows_forced_unmarked
    {marks : OmittedTileOuterRow s w → OmittedTileOuterVertex s w → Option (OmittedTileOuterRow s w)}
    (compatible : MarkedOppositeCohorts (omittedTileDenseRows s w) marks) :
    ∀ i v, v ∈ omittedTileDenseRows s w i → marks i v = none := by
  intro i v on
  obtain ⟨a,l⟩ := v
  have onLayer := rectangularLayeredRows_mem.mp on
  obtain ⟨⟨g,r⟩,code⟩ := finProdFinEquiv.surjective (ofLex i).1
  rw [← code] at onLayer
  obtain ⟨x,xOn,xEq⟩ := List.mem_map.mp (by simpa only [supportTemplateRows,Equiv.symm_apply_apply] using onLayer.1)
  have iEq : denseTileRow a g r = i := onLayer.2
  change omittedTileLabelMap s g x = l at xEq
  rw [← iEq,← xEq]
  let index := Function.invFun (denseTileRow a g)
  have inverse (k : Fin 3) : index (denseTileRow a g k) = k :=
    Function.leftInverse_invFun (denseTileRow_injective a g) k
  let localMarks (j : Fin 3) (y : Fin 5) := (marks (denseTileRow a g j) (denseTileLabel a g y)).map index
  have matched : MarkedOppositeCohorts omittedTileRows localMarks := by
    intro j k y z forward backward
    rcases compatible (denseTileStep a g forward) (denseTileStep a g backward) with h | h
    · exact Or.inl (by simp [localMarks,h.1,h.2.1,h.2.2.1,h.2.2.2])
    · exact Or.inr (by simp [localMarks,h.1,h.2.1,h.2.2.1,h.2.2.2,inverse])
  exact Option.map_eq_none_iff.mp (omittedTileRows_forced_unmarked matched r x xOn)


private abbrev DenseRowCount (s w : ℕ) := Fintype.card (OmittedTileOuterRow s w)

private def denseRowOrder (s w : ℕ) : Fin (DenseRowCount s w) ≃o OmittedTileOuterRow s w :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- Chronological indices for the dense family, as used by the component
omission criterion. -/
def omittedTileIndexedRows (s w : ℕ) : Fin (DenseRowCount s w) → List (OmittedTileOuterVertex s w) :=
  omittedTileDenseRows s w ∘ denseRowOrder s w

local instance denseVertexOrder (s w : ℕ) : LinearOrder (OmittedTileOuterVertex s w) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin (OmittedTileOuterVertex s w)).injective

private theorem indexedRows_forced_unmarked
    {marks : Fin (DenseRowCount s w) → OmittedTileOuterVertex s w → Option (Fin (DenseRowCount s w))}
    (compatible : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) :
    ∀ i v, v ∈ omittedTileIndexedRows s w i → marks i v = none := by
  let outerMarks (i : OmittedTileOuterRow s w) (v : OmittedTileOuterVertex s w) :=
    (marks ((denseRowOrder s w).symm i) v).map (denseRowOrder s w)
  have matched : MarkedOppositeCohorts (omittedTileDenseRows s w) outerMarks := by
    intro i j x y forward backward
    have lift {i x y} (step : BeforeIn (omittedTileDenseRows s w) i x y) :
        BeforeIn (omittedTileIndexedRows s w) ((denseRowOrder s w).symm i) x y := by
      simpa only [BeforeIn,omittedTileIndexedRows,Function.comp_apply,OrderIso.apply_symm_apply] using step
    rcases compatible (lift forward) (lift backward) with h | h
    · exact Or.inl (by simp only [outerMarks,h.1,h.2.1,h.2.2.1,h.2.2.2,Option.map_none,and_self])
    · exact Or.inr (by simp only [outerMarks,h.1,h.2.1,h.2.2.1,h.2.2.2,Option.map_some,OrderIso.apply_symm_apply,and_self])
  intro i v on
  have unmarked := omittedTileDenseRows_forced_unmarked matched ((denseRowOrder s w) i) v on
  exact Option.map_eq_none_iff.mp (by simpa only [outerMarks,OrderIso.symm_apply_apply] using unmarked)

private abbrev DenseOwner (s w : ℕ) := LayeredOwner w (omittedTileOwnerCount s*3) 10
private abbrev DenseTile (s w : ℕ) := DenseOwner s w × Fin (omittedTileOwnerCount s)

private def denseIndexedTileRow (t : DenseTile s w) (i : Fin 3) : Fin (DenseRowCount s w) :=
  (denseRowOrder s w).symm (denseTileRow t.1 t.2 i)

private def denseLastLabel (t : DenseTile s w) (x : Fin 4) : OmittedTileOuterVertex s w :=
  denseTileLabel t.1 t.2 (Fin.castLE (by decide) x)

private theorem lastLabel_membership (t : DenseTile s w) (x : Fin 4) :
    denseLastLabel t x ∈ omittedTileIndexedRows s w (denseIndexedTileRow t 2) := by
  have on (x : Fin 4) : Fin.castLE (by decide : 4 ≤ 5) x ∈ omittedTileRows (2 : Fin 3) := by
    fin_cases x <;> decide
  simp only [omittedTileIndexedRows,Function.comp_apply,denseIndexedTileRow,OrderIso.apply_symm_apply]
  apply rectangularLayeredRows_mem.mpr
  refine ⟨?_,rfl⟩
  change omittedTileLabelMap s t.2 (Fin.castLE (by decide) x) ∈
    supportTemplateRows omittedTileRows (omittedTileLabelMap s) (finProdFinEquiv (t.2,2))
  simp only [supportTemplateRows,Equiv.symm_apply_apply]
  exact List.mem_map.mpr ⟨_,on x,rfl⟩

private theorem denseLastLabel_injective (t : DenseTile s w) : Function.Injective (denseLastLabel t) := by
  intro x y same
  apply Fin.ext
  exact congrArg (Fin.val (n := 5)) ((omittedTileLabelMap s t.2).injective (congrArg Prod.snd same))

private theorem indexed_tile_step (t : DenseTile s w) {i x y} (step : BeforeIn omittedTileRows i x y) :
    BeforeIn (omittedTileIndexedRows s w) (denseIndexedTileRow t i)
      (denseTileLabel t.1 t.2 x) (denseTileLabel t.1 t.2 y) := by
  simpa only [BeforeIn,omittedTileIndexedRows,Function.comp_apply,denseIndexedTileRow,OrderIso.apply_symm_apply]
    using denseTileStep t.1 t.2 step

private theorem dense_last_opposite (t : DenseTile s w) {x y : Fin 4} (apart : x ≠ y) :
    (rowOppositeGraph (omittedTileIndexedRows s w) (denseIndexedTileRow t 2)).Adj
      (denseLastLabel t x) (denseLastLabel t y) := by
  have h := (omittedTile_last_graph (Fin.castLE (by decide) x) (Fin.castLE (by decide) y)).mpr
    ⟨x.isLt,y.isLt,fun eq => apart (Fin.ext (congrArg (Fin.val (n := 5)) eq))⟩
  obtain ⟨j,forward | backward⟩ := h
  · exact ⟨denseIndexedTileRow t j,Or.inl ⟨indexed_tile_step t forward.1,indexed_tile_step t forward.2⟩⟩
  · exact ⟨denseIndexedTileRow t j,Or.inr ⟨indexed_tile_step t backward.1,indexed_tile_step t backward.2⟩⟩

private theorem dense_opposite_same_owner {i : Fin (DenseRowCount s w)} {x y : OmittedTileOuterVertex s w}
    (edge : (rowOppositeGraph (omittedTileIndexedRows s w) i).Adj x y) : x.1 = y.1 := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  obtain ⟨j,⟨forward,backward⟩ | ⟨forward,backward⟩⟩ := edge
  · exact rectangularLayeredRows_opposite_owner_eq (tile := supportTemplateRows omittedTileRows (omittedTileLabelMap s)) (by decide : 4 ≤ 10) (i := denseRowOrder s w i)
      (j := denseRowOrder s w j) forward backward
  · exact rectangularLayeredRows_opposite_owner_eq (tile := supportTemplateRows omittedTileRows (omittedTileLabelMap s)) (by decide : 4 ≤ 10) (i := denseRowOrder s w j)
      (j := denseRowOrder s w i) forward backward

private theorem dense_last_label_on_tile (t : DenseTile s w) {v : OmittedTileOuterVertex s w}
    (on : v ∈ omittedTileIndexedRows s w (denseIndexedTileRow t 2)) (owner : v.1 = t.1) :
    ∃ x : Fin 4, denseLastLabel t x = v := by
  obtain ⟨a,z⟩ := v
  change a = t.1 at owner
  subst a
  simp only [omittedTileIndexedRows,Function.comp_apply,denseIndexedTileRow,OrderIso.apply_symm_apply] at on
  have present := (rectangularLayeredRows_mem.mp on).1
  change z ∈ supportTemplateRows omittedTileRows (omittedTileLabelMap s) (finProdFinEquiv (t.2,2)) at present
  simp only [supportTemplateRows,Equiv.symm_apply_apply,List.mem_map] at present
  obtain ⟨x,hx,rfl⟩ := present
  have fit (x : Fin 5) : x ∈ omittedTileRows 2 → x.val < 4 := by
    fin_cases x <;> decide
  exact ⟨⟨x.val,fit x hx⟩,rfl⟩


private abbrev DenseMarks (s w : ℕ) :=
  Fin (DenseRowCount s w) → OmittedTileOuterVertex s w → Option (Fin (DenseRowCount s w))

private def denseLastCell {marks : DenseMarks s w} (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks)
    (t : DenseTile s w) (x : Fin 4) : ResidualRowIncidence (omittedTileIndexedRows s w) marks :=
  ⟨(denseIndexedTileRow t 2,denseLastLabel t x),lastLabel_membership t x,
    indexedRows_forced_unmarked matched _ _ (lastLabel_membership t x)⟩

private theorem denseLastCell_injective {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) (t : DenseTile s w) :
    Function.Injective (denseLastCell matched t) :=
  fun _ _ eq => denseLastLabel_injective t (congrArg (fun a => a.val.2) eq)

private theorem rowOppositeGraph_decEq {V : Type*} {p : ℕ} (rows : Fin p → List V) (i : Fin p)
    (first second : DecidableEq V) : @rowOppositeGraph V first p rows i = @rowOppositeGraph V second p rows i := by
  rw [Subsingleton.elim first second]

private theorem denseLastCell_adj {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) (t : DenseTile s w)
    (x y : Fin 4) (apart : x ≠ y) :
    (residualIncidenceGraph (omittedTileIndexedRows s w) marks).Adj
      (denseLastCell matched t x) (denseLastCell matched t y) :=
  ⟨rfl,by
    rw [rowOppositeGraph_decEq _ _ _ (inferInstance : DecidableEq (OmittedTileOuterVertex s w))]
    exact dense_last_opposite t apart,
    (denseLastCell matched t x).property.2,(denseLastCell matched t y).property.2⟩

private theorem denseLastCell_closed {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) (t : DenseTile s w)
    {x : Fin 4} {v : ResidualRowIncidence (omittedTileIndexedRows s w) marks}
    (edge : (residualIncidenceGraph (omittedTileIndexedRows s w) marks).Adj (denseLastCell matched t x) v) :
    ∃ y, denseLastCell matched t y = v := by
  have row : denseIndexedTileRow t 2 = v.val.1 := edge.1
  have opposite : (rowOppositeGraph (omittedTileIndexedRows s w) (denseIndexedTileRow t 2)).Adj
      (denseLastLabel t x) v.val.2 := by
    rw [rowOppositeGraph_decEq _ _ _ (fun a b => LinearOrder.toDecidableEq a b)]
    exact edge.2.1
  have owner : v.val.2.1 = t.1 := (dense_opposite_same_owner opposite).symm
  obtain ⟨y,hy⟩ := dense_last_label_on_tile t (row.symm ▸ v.property.1) owner
  exact ⟨y,Subtype.ext (Prod.ext row hy)⟩

private def denseLastComponent {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) (t : DenseTile s w) :=
  (residualIncidenceGraph (omittedTileIndexedRows s w) marks).connectedComponentMk (denseLastCell matched t 0)

private theorem denseLastComponent_mem_iff {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) (t : DenseTile s w)
    {v : ResidualRowIncidence (omittedTileIndexedRows s w) marks} :
    v ∈ (denseLastComponent matched t).supp ↔ ∃ x, denseLastCell matched t x = v := by
  let H := residualIncidenceGraph (omittedTileIndexedRows s w) marks
  constructor
  · intro member
    have path : H.Reachable (denseLastCell matched t 0) v := ConnectedComponent.exact member.symm
    obtain ⟨walk⟩ := path
    have follow {a b} (w : H.Walk a b) (start : ∃ x, denseLastCell matched t x = a) :
        ∃ y, denseLastCell matched t y = b := by
      induction w with
      | nil => exact start
      | cons edge _ step =>
        obtain ⟨x,rfl⟩ := start
        exact step (denseLastCell_closed matched t edge)
    exact follow walk ⟨0,rfl⟩
  · rintro ⟨x,rfl⟩
    by_cases same : x = 0
    · subst x
      rfl
    · exact ConnectedComponent.sound (denseLastCell_adj matched t x 0 same).reachable

private def denseLastComponentCoord {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) (t : DenseTile s w) :
    Fin 4 ≃ (denseLastComponent matched t).supp :=
  Equiv.ofBijective (fun x => ⟨denseLastCell matched t x,(denseLastComponent_mem_iff matched t).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ eq => denseLastCell_injective matched t (congrArg Subtype.val eq),
      fun v => by
        obtain ⟨x,eq⟩ := (denseLastComponent_mem_iff matched t).mp v.property
        exact ⟨x, Subtype.ext eq⟩⟩


private theorem noLocalResidualMask_of_fourClique {V : Type*} [Fintype V] {H : SimpleGraph V}
    {c : H.ConnectedComponent} (coordinate : Fin 4 ≃ c.supp)
    (adjacency : ∀ x y, x ≠ y → H.Adj (coordinate x).val (coordinate y).val) :
    ¬ hasLocalResidualMask c := by
  have size : phaseComponentSize c = 4 := by
    calc
      _ = Fintype.card (Fin 4) := by
        rw [Fintype.card_congr coordinate,phaseComponentSize,Fintype.card_of_subtype]
        intro a
        simp
      _ = 4 := Fintype.card_fin 4
  have complete {x y : V} (hx : x ∈ c.supp) (hy : y ∈ c.supp) (apart : x ≠ y) : H.Adj x y := by
    obtain ⟨a,ea⟩ := coordinate.surjective ⟨x,hx⟩
    obtain ⟨b,eb⟩ := coordinate.surjective ⟨y,hy⟩
    have diff : a ≠ b := fun eq => apart (congrArg Subtype.val (ea.symm.trans (eq ▸ eb)))
    have edge := adjacency a b diff
    rw [ea,eb] at edge
    exact edge
  have safeCard (kept : Finset V) (inside : ∀ x ∈ kept, x ∈ c.supp)
      (safe : HasAtMostOneNeighbor H.Adj kept) : kept.card ≤ 2 := by
    by_contra! bigger
    obtain ⟨a,b,d,onA,onB,onD,ab,ad,bd⟩ := Finset.two_lt_card_iff.mp bigger
    exact bd (safe onA onB onD (Or.inl (complete (inside a onA) (inside b onB) ab))
      (Or.inl (complete (inside a onA) (inside d onD) ad)))
  intro shape
  rcases shape with fixed | phases | degreeTwo
  · obtain ⟨fixed⟩ := fixed
    have upper := safeCard fixed.kept fixed.inside fixed.safe
    have enough := fixed.balance
    rw [size] at enough
    omega
  · obtain ⟨phases⟩ := phases
    have total : (∑ a, (phases.mask a).card) ≤ 2 * phases.count := by
      calc
        _ ≤ ∑ _ : Fin phases.count, 2 := sum_le_sum fun a _ => safeCard (phases.mask a) (phases.inside a) (phases.safe a)
        _ = _ := by simp [mul_comm]
    have enough := phases.mass
    rw [size] at enough
    have positive := phases.positive
    omega
  · let center := (coordinate 0).val
    let neighbor (i : Fin 3) : H.neighborSet center :=
      ⟨(coordinate i.succ).val,adjacency 0 i.succ (Fin.succ_ne_zero i).symm⟩
    have injective : Function.Injective neighbor := by
      intro x y eq
      apply Fin.succ_injective
      apply coordinate.injective
      apply Subtype.ext
      exact congrArg (fun x : H.neighborSet center => x.val) eq
    have many : 3 ≤ H.degree center := by
      simpa only [Fintype.card_fin,card_neighborSet_eq_degree] using Fintype.card_le_of_injective neighbor injective
    exact (by omega : ¬ H.degree center ≤ 2) (degreeTwo center (coordinate 0).property)

private theorem denseLastComponent_injective {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) :
    Function.Injective (denseLastComponent matched) := by
  intro t u same
  have on : denseLastCell matched t 0 ∈ (denseLastComponent matched t).supp := rfl
  obtain ⟨x,eq⟩ := (denseLastComponent_mem_iff matched u).mp (same ▸ on)
  have owner : u.1 = t.1 := congrArg (fun a => a.val.2.1) eq
  have row : denseIndexedTileRow u 2 = denseIndexedTileRow t 2 := congrArg (fun a => a.val.1) eq
  have outer := (denseRowOrder s w).symm.injective row
  have inner : u.2 = t.2 := congrArg Prod.fst (finProdFinEquiv.injective
    (congrArg (fun r : OmittedTileOuterRow s w => (ofLex r).1) outer))
  exact Prod.ext owner.symm inner.symm

/-- Each nested tile contributes four incidences from an entire component
that admits none of the three local certificates. -/
theorem omittedTileIndexedRows_component_loss {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) :
    4 * Fintype.card (DenseTile s w) ≤
      ∑ c ∈ uncertifiedResidualComponents (omittedTileIndexedRows s w) marks, phaseComponentSize c := by
  let send := denseLastComponent matched
  have sizes (t : DenseTile s w) : phaseComponentSize (send t) = 4 := by
    change phaseComponentSize (denseLastComponent matched t) = 4
    rw [← Fintype.card_fin 4,Fintype.card_congr (denseLastComponentCoord matched t),
      phaseComponentSize,Fintype.card_of_subtype]
    intro a
    simp only [mem_filter,mem_univ,true_and]
  have inside : (univ.image send) ⊆ uncertifiedResidualComponents (omittedTileIndexedRows s w) marks := by
    intro c hc
    obtain ⟨t,_,rfl⟩ := mem_image.mp hc
    refine mem_filter.mpr ⟨mem_univ _,noLocalResidualMask_of_fourClique (denseLastComponentCoord matched t) ?_⟩
    exact fun x y apart => denseLastCell_adj matched t x y apart
  calc
    _ = ∑ t : DenseTile s w, phaseComponentSize (send t) := by
      rw [sum_congr rfl (fun t _ => sizes t),sum_const,card_univ,smul_eq_mul,Nat.mul_comm]
    _ = ∑ c ∈ univ.image send, phaseComponentSize c := (sum_image (denseLastComponent_injective matched).injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => Nat.zero_le _)


private theorem indexedTile_mass (s w : ℕ) :
    (∑ i, (omittedTileIndexedRows s w i).length) = 11 * Fintype.card (DenseTile s w) := by
  calc
    _ = ∑ i, (omittedTileDenseRows s w i).length :=
      Fintype.sum_equiv (denseRowOrder s w).toEquiv _ _ (fun _ => rfl)
    _ = _ := by
      rw [omittedTileDenseRows,rectangularLayeredRows_mass,supportTemplateRows_total_length,omittedTile_mass]
      simp only [DenseTile,DenseOwner,LayeredOwner,Fintype.card_prod,Fintype.card_fin]
      ring

private theorem indexedTile_protected_zero {marks : DenseMarks s w}
    (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) :
    protectedIncidenceCount (omittedTileIndexedRows s w) marks = 0 := by
  apply sum_eq_zero
  intro i _
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x on
  have h := mem_filter.mp on
  exact h.2 (indexedRows_forced_unmarked matched i x (List.mem_toFinset.mp h.1))

/-- On the unmodified dense family all occupied incidences are forced
unmarked, and the uncertified components exceed the omission budget. -/
theorem omittedTileIndexedRows_omission_budget_fails (sPositive : 0 < s) (wPositive : 0 < w)
    {marks : DenseMarks s w} (matched : MarkedOppositeCohorts (omittedTileIndexedRows s w) marks) :
    let rows := omittedTileIndexedRows s w
    (∑ i, (rows i).length) + 80*protectedIncidenceCount rows marks <
      120*(∑ c ∈ uncertifiedResidualComponents rows marks, phaseComponentSize c) := by
  dsimp only
  rw [indexedTile_mass,indexedTile_protected_zero matched,mul_zero,add_zero]
  have count : 0 < Fintype.card (DenseTile s w) := by
    let a : DenseOwner s w := (⟨0,wPositive⟩,1)
    let g : Fin (omittedTileOwnerCount s) := Fintype.equivFin _ (⟨0,sPositive⟩,1)
    exact Fintype.card_pos_iff.mpr ⟨(a,g)⟩
  have cost := omittedTileIndexedRows_component_loss matched
  omega

/-- The chronological relabeling retains half-five exclusion and the
original lower bounds on both incidence averages. -/
theorem omittedTileIndexedRows_conditions (wAtLeastTwo : 2 ≤ w) (B : ℕ)
    (enoughColors : 5*B ≤ 11*s) (enoughWidth : 3*B ≤ 11*w) :
    let rows := omittedTileIndexedRows s w
    Function.Injective rows ∧ (∀ i, (rows i).Nodup ∧ rows i ≠ []) ∧ HalfBridgeFree (BeforeIn rows) 5 ∧
      B*Fintype.card (OmittedTileOuterVertex s w) ≤ (∑ i, (rows i).length) ∧
      B*DenseRowCount s w ≤ (∑ i, (rows i).length) := by
  dsimp only
  have lengths : (∑ i, (omittedTileIndexedRows s w i).length) = ∑ i, (omittedTileDenseRows s w i).length :=
    Fintype.sum_equiv (denseRowOrder s w).toEquiv _ _ (fun _ => rfl)
  obtain ⟨degreeBound,lengthBound⟩ := omittedTileDenseRows_widths B s w enoughColors enoughWidth
  refine ⟨(omittedTileDenseRows_distinct s w wAtLeastTwo).comp (denseRowOrder s w).injective,?_,?_,
    lengths ▸ degreeBound,lengths ▸ lengthBound⟩
  · intro i
    let ownerRows := supportTemplateRows omittedTileRows (omittedTileLabelMap s)
    have simple (i : Fin (omittedTileOwnerCount s*3)) : (ownerRows i).Nodup :=
      ((omittedTile_valid.2 (finProdFinEquiv.symm i).2).2).map (omittedTileLabelMap s _).injective
    have nonempty (i : Fin (omittedTileOwnerCount s*3)) : ownerRows i ≠ [] :=
      fun empty => (omittedTile_valid.2 (finProdFinEquiv.symm i).2).1 (List.map_eq_nil_iff.mp empty)
    refine ⟨rectangularLayeredRows_simple simple (denseRowOrder s w i),List.length_pos_iff.mp ?_⟩
    change 0 < (rectangularLayeredRows ownerRows (denseRowOrder s w i)).length
    rw [rectangularLayeredRows_length]
    exact Nat.mul_pos (by omega) (List.length_pos_iff.mpr (nonempty _))
  · intro k fit b early
    have free := omittedTileDenseRows_halfFree s w
    let order := denseRowOrder s w
    let transport : Bridge (BeforeIn (omittedTileDenseRows s w)) k :=
      b.mapPaths order order.injective fun _ _ _ step => step
    exact free fit transport (order.strictMono early)


/-- Maximal compatible marking cannot make the zero-erasure test pass on
this arbitrarily dense half-five-free family. -/
theorem omittedTileIndexedRows_canonical_budget_fails (sPositive : 0 < s) (wPositive : 0 < w) :
    let rows := omittedTileIndexedRows s w
    let marks := maximalCompatibleOppositeMarks rows
    (∑ i, (rows i).length) + 80*protectedIncidenceCount rows marks <
      120*(∑ c ∈ uncertifiedResidualComponents rows marks, phaseComponentSize c) := by
  dsimp only
  have matched := maximalCompatibleOppositeMarks_compatible (omittedTileIndexedRows s w)
  have instances : (fun a b => LinearOrder.toDecidableEq a b : DecidableEq (OmittedTileOuterVertex s w)) =
      (inferInstance : DecidableEq (OmittedTileOuterVertex s w)) := Subsingleton.elim _ _
  apply omittedTileIndexedRows_omission_budget_fails sPositive wPositive
  exact Eq.mp (congrArg (fun d => @MarkedOppositeCohorts _ _ d (omittedTileIndexedRows s w)
    (maximalCompatibleOppositeMarks (omittedTileIndexedRows s w))) instances) matched

end

end OnlineReachabilityPreservers.SourceAudit
