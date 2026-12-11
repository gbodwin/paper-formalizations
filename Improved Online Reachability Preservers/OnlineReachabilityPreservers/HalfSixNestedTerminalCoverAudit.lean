import OnlineReachabilityPreservers.HalfSixNestedTerminalCover

/-! Two nested returns with one shared final incidence. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- Two nested rivers can use the same final arc at the same terminal. -/
def twinNestedOriginal : Fin 9 → List (Fin 10) :=
  ![[3,5], [5,2], [4,1], [7,9], [9,6], [8,1], [1,0], [2,3,0,4], [6,7,0,8]]

def twinNestedPieces : Fin 11 → List (Fin 10) :=
  ![[3,5], [5,2], [4,1], [7,9], [9,6], [8,1], [1,0], [2,4], [3,0], [6,8], [7,0]]

def twinNestedParent : Fin 11 → Fin 9 := ![0,1,2,3,4,5,6,7,7,8,8]

local instance twinNestedDecidableBefore {n : ℕ} (rows : Fin n → List (Fin 10))
    (i : Fin n) (x y : Fin 10) : Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

private def twinNestedOutsideRiverRegion (river : Fin 9) (start : Fin 10) : Finset (Fin 10) :=
  if river = 0 then univ.erase 5
  else if river = 3 then univ.erase 9
  else if river = 7 then
    if start = 3 then {2,3,5} else if start = 0 then {0,1,8} else {start}
  else if river = 8 then
    if start = 7 then {6,7,9} else if start = 0 then {0,1,4} else {start}
  else {start}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem twinNestedOutsideRiverRegion_spec :
    ∀ (r : Fin 9) (x y : Fin 10), BeforeIn twinNestedOriginal r x y →
      x ∈ twinNestedOutsideRiverRegion r x ∧ y ∉ twinNestedOutsideRiverRegion r x ∧
      (∀ (i : Fin 9) (a b : Fin 10), i ≠ r → a ∈ twinNestedOutsideRiverRegion r x →
        BeforeIn twinNestedOriginal i a b → b ∈ twinNestedOutsideRiverRegion r x) := by
  decide +kernel

/-- Without the river row, the start stays in a closed set that excludes
the terminal. Thus the input excludes full bridges at every size. -/
theorem twinNestedOriginal_fullFree (k : ℕ) : IsEmpty (Bridge (BeforeIn twinNestedOriginal) k) := by
  constructor
  intro b
  obtain ⟨start,finish,step⟩ := twinNestedOutsideRiverRegion_spec b.river _ _ b.riverStep
  exact finish (Fin.induction (motive := fun i => b.vertex i ∈
    twinNestedOutsideRiverRegion b.river (b.vertex 0)) start
    (fun i on => step _ _ _ (b.river_ne_arc i).symm on (b.arcStep i)) (Fin.last (k+1)))

private theorem twinNested_same_siblings :
    ∀ i j, i ≠ j → twinNestedParent i = twinNestedParent j →
      (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) ∨ (i = 9 ∧ j = 10) ∨ (i = 10 ∧ j = 9) := by
  decide +kernel

private theorem twinNestedEndpoints :
    ∀ (i : Fin 11) (x y : Fin 10), BeforeIn twinNestedPieces i x y →
      x = ![3,5,4,7,9,8,1,2,3,6,7] i ∧ y = ![5,2,1,9,6,1,0,4,0,8,0] i := by
  decide +kernel

private theorem twinNested_nested_shape {i j : Fin 11} {u v s t : Fin 10}
    (apart : i ≠ j) (same : twinNestedParent i = twinNestedParent j)
    (outer : BeforeIn twinNestedPieces i u v) (inner : BeforeIn twinNestedPieces j s t)
    (enter : BeforeIn twinNestedOriginal (twinNestedParent i) u s) :
    ((j = 8 ∧ v = 4) ∨ (j = 10 ∧ v = 8)) ∧ t = 0 := by
  obtain ⟨uStart,vEnd⟩ := twinNestedEndpoints i u v outer
  obtain ⟨sStart,tEnd⟩ := twinNestedEndpoints j s t inner
  rcases twinNested_same_siblings i j apart same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨Or.inl ⟨rfl,vEnd⟩,tEnd⟩
  · change u = 3 at uStart
    change s = 2 at sStart
    subst u
    subst s
    exact ((by decide : ¬ BeforeIn twinNestedOriginal 7 3 2) enter).elim
  · exact ⟨Or.inr ⟨rfl,vEnd⟩,tEnd⟩
  · change u = 7 at uStart
    change s = 6 at sStart
    subst u
    subst s
    exact ((by decide : ¬ BeforeIn twinNestedOriginal 8 7 6) enter).elim

private theorem twinNested_return_row :
    ∀ a c v z, (v = 4 ∨ v = 8) → BeforeIn twinNestedPieces a v z →
      BeforeIn twinNestedPieces c z 0 → c = 6 := by
  decide +kernel

private theorem twinNested_pair_eight :
    EarlierNestedReturnTerminalPair twinNestedOriginal twinNestedPieces twinNestedParent 8 6 0 :=
  ⟨7,2,2,3,4,1,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide⟩

private theorem twinNested_pair_ten :
    EarlierNestedReturnTerminalPair twinNestedOriginal twinNestedPieces twinNestedParent 10 6 0 :=
  ⟨9,5,6,7,8,1,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- The two river incidences are both paired to the same final-arc incidence. -/
theorem twinNested_terminal_pairs (j c : Fin 11) (t : Fin 10) :
    EarlierNestedReturnTerminalPair twinNestedOriginal twinNestedPieces twinNestedParent j c t ↔
      (j = 8 ∨ j = 10) ∧ c = 6 ∧ t = 0 := by
  constructor
  · rintro ⟨i,a,u,s,v,z,apart,same,ia,ic,ac,outer,inner,enter,leave,first,last,early⟩
    obtain ⟨shape,rfl⟩ := twinNested_nested_shape apart same outer inner enter
    have isC := twinNested_return_row a c v z (shape.imp And.right And.right) first last
    exact ⟨shape.imp And.left And.left,isC,rfl⟩
  · rintro ⟨rfl | rfl,rfl,rfl⟩
    · exact twinNested_pair_eight
    · exact twinNested_pair_ten

/-- In this completely full-free input, using return incidences reduces
the erasure budget from two river terminals to one occupied incidence. -/
theorem twinNested_terminal_cover_strict :
    earlierNestedRiverTerminals twinNestedOriginal twinNestedPieces twinNestedParent =
      {(8,0),(10,0)} ∧
    earlierNestedReturnArcTerminals twinNestedOriginal twinNestedPieces twinNestedParent = {(6,0)} := by
  classical
  constructor
  · ext x
    obtain ⟨j,t⟩ := x
    constructor
    · intro on
      obtain ⟨c,edge⟩ := (mem_filter.mp on).2
      rcases (twinNested_terminal_pairs j c t).mp edge with ⟨rfl | rfl,rfl,rfl⟩ <;> decide
    · intro on
      rcases mem_insert.mp on with equal | other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
        exact earlierNestedRiverTerminals_cover _ _ _ _ _ _ twinNested_pair_eight
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp other)
        exact earlierNestedRiverTerminals_cover _ _ _ _ _ _ twinNested_pair_ten
  · ext x
    obtain ⟨c,t⟩ := x
    constructor
    · intro on
      obtain ⟨j,edge⟩ := mem_earlierNestedReturnArcTerminals.mp on
      obtain ⟨_,rfl,rfl⟩ := (twinNested_terminal_pairs j c t).mp edge
      exact mem_singleton_self _
    · intro on
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp on)
      exact earlierNestedReturnArcTerminals_cover _ _ _ _ _ _ twinNested_pair_eight

private theorem twinNestedPieces_ordered : Monotone twinNestedParent := by
  change ∀ i j : Fin 11, i ≤ j → twinNestedParent i ≤ twinNestedParent j
  decide +kernel

private theorem twinNestedPieces_step :
    ∀ i x y, BeforeIn twinNestedPieces i x y →
      BeforeIn twinNestedOriginal (twinNestedParent i) x y := by
  decide +kernel

private theorem twinNestedPieces_disjoint :
    ∀ i j x, i ≠ j → twinNestedParent i = twinNestedParent j →
      x ∈ twinNestedPieces i → x ∈ twinNestedPieces j → False := by
  decide +kernel

private theorem twinNestedPieces_no_opposite :
    ∀ i q x y, twinNestedParent i ≠ twinNestedParent q →
      BeforeIn twinNestedOriginal (twinNestedParent i) x y → ¬ BeforeIn twinNestedPieces q y x := by
  decide +kernel

/-- Erasing the one shared final incidence restores half-six exclusion
and retains twenty-one of the twenty-two incidences. -/
theorem twinNested_shared_return_erasure :
    let kept := erasePieceIncidences twinNestedPieces ({(6,0)} : Finset (Fin 11 × Fin 10))
    HalfBridgeFree (BeforeIn kept) 6 ∧ (∑ i, (kept i).length) = 21 := by
  classical
  have simple : ∀ i, (twinNestedPieces i).Nodup := by decide +kernel
  have cover (j c : Fin 11) (t : Fin 10)
      (edge : EarlierNestedReturnTerminalPair twinNestedOriginal twinNestedPieces twinNestedParent j c t) :
      (j,t) ∈ ({(6,0)} : Finset (Fin 11 × Fin 10)) ∨ (c,t) ∈ ({(6,0)} : Finset (Fin 11 × Fin 10)) := by
    obtain ⟨_,rfl,rfl⟩ := (twinNested_terminal_pairs j c t).mp edge
    exact Or.inr (mem_singleton_self _)
  have keptTogether {i j q : Fin 11} {x y : Fin 10} (_same : twinNestedParent i = twinNestedParent j)
      (diff : twinNestedParent i ≠ twinNestedParent q)
      (forward : BeforeIn twinNestedOriginal (twinNestedParent i) x y)
      (back : BeforeIn twinNestedPieces q y x) (_onX : x ∈ twinNestedPieces i)
      (_onY : y ∈ twinNestedPieces j) : i = j :=
    (twinNestedPieces_no_opposite i q x y diff forward back).elim
  have fullAt {k : ℕ} : BridgeFree (BeforeIn twinNestedOriginal) k := fun _ _ => twinNestedOriginal_fullFree _
  obtain ⟨safe, count⟩ := halfSix_erase_nested_terminal_cover twinNestedParent twinNestedPieces_ordered simple
    (fun {i x y} => twinNestedPieces_step i x y) (fun {i j x} => twinNestedPieces_disjoint i j x)
    (fun {_ _ _ _ _} => keptTogether) fullAt.halfFree fullAt {(6,0)} cover
  have support : ({(6,0)} : Finset (Fin 11 × Fin 10)) ⊆ pieceIncidences twinNestedPieces univ := by
    rw [singleton_subset_iff]
    exact mem_pieceIncidences.mpr ⟨mem_univ _,by decide⟩
  have mass : (∑ i, (twinNestedPieces i).length) = 22 := by decide +kernel
  dsimp only
  rw [inter_eq_right.mpr support, card_singleton, mass] at count
  exact ⟨safe,by omega⟩

end OnlineReachabilityPreservers.SourceAudit
