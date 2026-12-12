import OnlineReachabilityPreservers.HalfSixIntervalAnchor

/-! Every relevant return interval gives a twelve-cell union. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def intervalSets (rows : Fin p → List (Fin n)) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter fun e => ∃ (b : Bridge (Before rows) 1) (t : DirectedRowTriangle rows)
    (j : Fin 3), b.UsesReturnInterval (t.row j) (t.vertex j) (t.vertex (j+1)) ∧ e = cells b t

theorem intervalSets_subset : intervalSets rows ⊆ mixedSets rows := by
  classical
  intro e he
  obtain ⟨b,t,j,h,eq⟩ := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _,b,t,j,Or.inr h.usesRow,eq⟩

private theorem chain_ne {i : Fin p} {x y z : Fin n} (xy : Before rows i x y)
    (yz : Before rows i y z) : x ≠ z := by
  intro same
  subst z
  exact (xy.2.2.trans yz.2.2).false

theorem intervalSets_card (one : LinearRows rows) :
    ∀ e ∈ intervalSets rows, e.card = 12 := by
  classical
  intro e he
  obtain ⟨b,t,j,h,rfl⟩ := (mem_filter.mp he).2
  have tri : TransitiveTriple rows (b.arc 0) (b.arc 1) b.river (b.vertex 0) (b.vertex 1) (b.vertex 2) :=
    ⟨b.distinctArcs.ne (by decide),(b.river_ne_arc _).symm,(b.river_ne_arc _).symm,
      b.arcStep 0,b.arcStep 1,b.riverStep⟩
  have ab : t.row 0 ≠ t.row 1 := t.distinctRows.ne (by decide)
  have ac : t.row 0 ≠ t.row 2 := t.distinctRows.ne (by decide)
  have bc : t.row 1 ≠ t.row 2 := t.distinctRows.ne (by decide)
  have xy : Before rows (t.row 0) (t.vertex 0) (t.vertex 1) := t.step 0
  have yz : Before rows (t.row 1) (t.vertex 1) (t.vertex 2) := t.step 1
  have zx : Before rows (t.row 2) (t.vertex 2) (t.vertex 0) := t.step 2
  have cyc := anchors ab ac bc xy yz zx.1 zx.2.1
  have anchor : Anchored rows (corners (t.row 0) (t.row 1) (t.row 2)
      (t.vertex 0) (t.vertex 1) (t.vertex 2)) (t.row j) (t.vertex j) (t.vertex (j+1)) := by
    fin_cases j
    exacts [cyc.1,cyc.2.1,cyc.2.2]
  have sides := anchors tri.pq tri.pt tri.qt tri.xy tri.yz tri.xz.2.1 tri.xz.1
  unfold cells
  rw [card_union_of_disjoint,transitive_card tri]
  · simp [corners,card_insert_of_notMem,ab,ac,bc,listBefore_ne xy,listBefore_ne yz,listBefore_ne zx]
  rcases h with ⟨i,eq,l,r⟩|⟨eq,l,m,r⟩
  · have edge := b.arcStep i
    have arc : Anchored rows (corners (b.arc 0) (b.arc 1) b.river (b.vertex 0)
        (b.vertex 1) (b.vertex 2)) (b.arc i) (b.vertex i.castSucc) (b.vertex i.succ) := by
      fin_cases i
      exacts [sides.1,sides.2.1]
    rw [eq] at arc edge
    exact arc.disjoint anchor one (listBefore_ne l).symm (chain_ne edge r)
      (chain_ne l edge).symm (listBefore_ne r)
  have river := sides.2.2.swap
  rw [eq] at river ⊢
  exact river.disjoint anchor one (listBefore_ne l) (chain_ne l (t.step j))
    (listBefore_ne m).symm (listBefore_ne r)

end OnlineReachabilityPreservers.IncidenceSample
