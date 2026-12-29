import LengthExpander.GenericUnion

/-! Approved A.1–A.2. Each directed unit joins an outgoing representative
to an incoming representative. Selecting one role per copy preserves the
actual reverse stage labels on the induced graph of the original order. -/
namespace LengthExpander
open SimpleGraph Generic
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] {A : NodeWeight V}

/-- Exact ordered-pair count in the graph of any valid allocation. -/
theorem approved_A1 {D : Demand V} (a : DemandAllocation D A) (u v : V) :
    Fintype.card {p : DemandCopies A × DemandCopies A //
      p.1.1 = u ∧ p.2.1 = v ∧ a.graph.Adj (.inl p.1) (.inr p.2)} = D u v := by
  let P := {p : DemandCopies A × DemandCopies A //
    p.1.1 = u ∧ p.2.1 = v ∧ a.graph.Adj (.inl p.1) (.inr p.2)}
  let f : Fin (D u v) → P := fun i =>
    let t : DemandUnits D := ⟨u,v,i⟩
    ⟨(a.source t,a.target t),a.source_vertex t,a.target_vertex t,t,Or.inl ⟨rfl,rfl⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j h
      have he := a.source.injective (congrArg (fun p : P => p.val.1) h :
        a.source ⟨u,v,i⟩ = a.source ⟨u,v,j⟩)
      exact Fin.ext (congrArg (fun t : DemandUnits D => t.2.2.val) he)
    · rintro ⟨⟨x,y⟩,hx,hy,t,h | h⟩
      · obtain ⟨hxout,hyin⟩ := h
        have ex : x = a.source t := Sum.inl.inj hxout
        have ey : y = a.target t := Sum.inr.inj hyin
        subst x
        subst y
        obtain ⟨b,c,i⟩ := t
        have eb : b = u := (a.source_vertex ⟨b,c,i⟩).symm.trans hx
        have ec : c = v := (a.target_vertex ⟨b,c,i⟩).symm.trans hy
        subst b
        subst c
        exact ⟨i,rfl⟩
      · cases h.1
  exact (Fintype.card_congr (Equiv.ofBijective f hb)).symm.trans (Fintype.card_fin _)

/-- A.2 at real slack for the whole graph and every one-role selection.
The geometry uses lengths immediately before and after each actual cut. -/
theorem approved_A2 {k : ℕ} {D : Fin k → Demand V}
    {G : SimpleGraph V} {w : ℕ → EdgeLength V} {h s : ℝ}
    (a : ∀ i, DemandAllocation (D i) A)
    (geo : RealSequentialDemandGeometry G w h s D) (hh : 0 ≤ h) (hs : 2 ≤ s) :
    Fintype.card (DirectedCopies A) = 2 * weightSize A ∧
    IsRealParallelGreedy (familyGraph a) (reverseIndex a) s ∧
    Fintype.card (DemandCopies A) = weightSize A ∧
    ∀ f : DemandCopies A → Bool, IsRealParallelGreedy ((familyGraph a).comap (role f))
      (fun e => reverseIndex a (e.map (role f))) s := by
  have hs0 : 0 ≤ s := by linarith
  have hfloor := (floor_threshold_bounds hs).1
  have hp := (geo.toFloor hh hs0).parallelGreedy a hh (by omega)
  exact ⟨card_directedCopies A,(real_parallelGreedy_iff_floor hs0).mpr hp,cap_order A,
    fun f => (real_parallelGreedy_iff_floor hs0).mpr (parallelGreedy_comap hp _ (role_inj f))⟩

end LengthExpander
