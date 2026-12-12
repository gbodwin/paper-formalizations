import DirectedFlowCutGap.JointPriceReport

/-! When a forbidden arc can be replaced by a walk on protected arcs,
restoring that arc to the residual graph creates no new connectivity. -/
namespace DirectedFlowCutGap.ForbiddenReach
variable {V : Type} [DecidableEq V] {G : Digraph V} {B C X : Finset (V × V)}

def keep (G : Digraph V) (C : Finset (V × V)) : Digraph V where
  Adj s t := G.Adj s t ∧ (s,t) ∈ C

def Covers (G : Digraph V) (B C : Finset (V × V)) : Prop :=
  ∀ s t, G.Adj s t → (s,t) ∈ B → Nonempty (DirectedWalk (keep G C) s t)

omit [DecidableEq V] in
theorem replace {F H : Digraph V} (moves : ∀ s t, F.Adj s t → Nonempty (DirectedWalk H s t))
    {s t : V} (w : DirectedWalk F s t) : Nonempty (DirectedWalk H s t) := by
  induction w with
  | refl => exact ⟨.refl _⟩
  | cons edge _ ih =>
    obtain ⟨first⟩ := moves _ _ edge
    obtain ⟨last⟩ := ih
    exact ⟨first.append last⟩

omit [DecidableEq V] in
theorem self (G : Digraph V) (B : Finset (V × V)) : Covers G B B :=
  fun _ _ adj mem => ⟨.cons ⟨adj,mem⟩ (.refl _)⟩

omit [DecidableEq V] in
theorem trans {D : Finset (V × V)} (bc : Covers G B C) (cd : Covers G C D) :
    Covers G B D := by
  intro s t adj mem
  obtain ⟨p⟩ := bc s t adj mem
  exact replace (F:=keep G C) (fun u v h => cd u v h.1 h.2) p

theorem restore (routes : Covers G B C) (protectedArcs : Disjoint X C)
    {D : Set (V × V)} (valid : IsIntegralEdgeCut G X D) :
    IsIntegralEdgeCut G (X \ B) D := by
  intro s t demand
  apply (edgeCutsPair_iff_no_deleted_walk ..).mpr
  rintro ⟨walk⟩
  apply (edgeCutsPair_iff_no_deleted_walk ..).mp (valid s t demand)
  refine replace ?_ walk
  intro u v arc
  by_cases blocked : (u,v) ∈ B
  · obtain ⟨alt⟩ := routes u v arc.1 blocked
    refine replace ?_ alt
    intro i j step
    exact ⟨.cons ⟨step.1,fun cut => Finset.disjoint_left.mp protectedArcs cut step.2⟩ (.refl _)⟩
  · exact ⟨.cons ⟨arc.1,fun cut => arc.2 (Finset.mem_sdiff.mpr ⟨cut,blocked⟩)⟩ (.refl _)⟩

end DirectedFlowCutGap.ForbiddenReach
