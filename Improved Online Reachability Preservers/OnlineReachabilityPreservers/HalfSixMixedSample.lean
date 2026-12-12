import OnlineReachabilityPreservers.HalfSixMixedCorners

/-! Sample the unions of the two incidence sets, counting each union once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {n p r : ℕ} {rows : Fin p → List (Fin n)}

def cells (b : Bridge (Before rows) 1) (t : DirectedRowTriangle rows) :=
  corners (b.arc 0) (b.arc 1) b.river (b.vertex 0) (b.vertex 1) (b.vertex 2) ∪
    corners (t.row 0) (t.row 1) (t.row 2) (t.vertex 0) (t.vertex 1) (t.vertex 2)

/-- A transitive triangle and a directed cycle share a row or the
terminal label of the transitive triangle is a corner of the cycle. -/
noncomputable def mixedSets (rows : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter fun e => ∃ (b : Bridge (Before rows) 1) (t : DirectedRowTriangle rows)
    (j : Fin 3), (b.vertex 2 = t.vertex j ∨ b.UsesRow (t.row j)) ∧ e = cells b t

theorem mixedSets_large (one : LinearRows rows) :
    ∀ e ∈ mixedSets rows, 8+1 ≤ e.card := by
  classical
  intro e he
  obtain ⟨b,t,_,_,rfl⟩ := (mem_filter.mp he).2
  have h : TransitiveTriple rows (b.arc 0) (b.arc 1) b.river (b.vertex 0) (b.vertex 1) (b.vertex 2) :=
    ⟨b.distinctArcs.ne (by decide),(b.river_ne_arc _).symm,(b.river_ne_arc _).symm,
      b.arcStep 0,b.arcStep 1,b.riverStep⟩
  exact mixed_nine h one (t.step 0) (t.step 1) (t.step 2)
    (t.distinctRows.ne (by decide)) (t.distinctRows.ne (by decide)) (t.distinctRows.ne (by decide))

theorem mixedSets_cover {D : Finset (Fin p × Fin n)}
    (hit : ∀ e ∈ mixedSets rows, ∃ x ∈ e, x ∈ D) :
    FullThreeTriangleIncidenceCover rows D := by
  classical
  intro b t j share survive
  obtain ⟨x,hx,on⟩ := hit (cells b t) (mem_filter.mpr ⟨mem_univ _,b,t,j,share,rfl⟩)
  simp only [cells,mem_union,corners,mem_insert,mem_singleton] at hx
  obtain ⟨⟨⟨r,s⟩,arc⟩,cyc⟩ := survive
  rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl)
  exacts [(arc 0).1 on,(arc 0).2 on,(arc 1).1 on,(arc 1).2 on,s on,r on,
    (cyc 0).1 on,(cyc 0).2 on,(cyc 1).1 on,(cyc 1).2 on,(cyc 2).1 on,(cyc 2).2 on]

theorem pruned_mixed_sample (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (pos : 0 < r)
    (few : let base := removeOppositeIntersections rows
           2*(mixedSets base).card ≤ r^8*(∑ i, (base i).length)) :
    let base := removeOppositeIntersections rows
    ∃ D, HalfSixArrivalTriangleIncidenceCover base D ∧
      (∑ i, (rows i).length) + 4*r*(pieceIncidences base univ ∩ D).card ≤ 4*r*∑ i, (base i).length := by
  let base := removeOppositeIntersections rows
  have nd (i) : (base i).Nodup := (removeOppositeIntersections_sublist rows i).nodup (ss i)
  have lin : LinearRows base :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique ss free (by decide) ne
  obtain ⟨D,cost,hit⟩ := avoid (pieceIncidences base univ) (mixedSets base) pos
    (mixedSets_large lin) (by rw [pieceIncidences_card nd]; exact few)
  refine ⟨D,(mixedSets_cover hit).arrivalCover,?_⟩
  rw [pieceIncidences_card nd] at cost
  have half : (∑ i, (rows i).length) ≤ 2*∑ i, (base i).length :=
    removeOppositeIntersections_mass ss free (by decide)
  linarith only [cost,half]

end OnlineReachabilityPreservers.IncidenceSample
