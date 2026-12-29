import SubsetFT.BareFailure
namespace SubsetFT.Intersection
open Scale Review Select Std
variable {n : Nat} {r s x y z u v : Fin n} {G H : Rel n} {p q : Fin n → Fin n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w W : Cost n A}
variable {U O : Fin n → Prop}

/- Intersection by endpoints and price, forgetting edge provenance.
Use the orientation away from the root to count an undirected tree edge once. -/
def common (G : Rel n) (w : Cost n A) (s : Fin n) (U O : Fin n → Prop)
    (W : Cost n A) (q : Fin n → Fin n) : Rel n :=
  fun u v => tree (Aux G w s U O) q u v ∧ G u v ∧ W u v = w u v

def incident (H : Rel n) (v : Fin n) := ∃ u, H v u ∨ H u v

omit [Scale A] in
theorem endpoints (h : common G w s U O W q u v) :
    (O u ∨ u = s) ∧ O v ∧ q v = u := by
  refine ⟨?_,h.1.1.1,h.1.2⟩
  rcases h.1.1.2 with a|a
  · exact .inl a.1
  exact .inr a.1

/- Line 515 holds for incident vertices exactly when no source entry
survives the intersection. This includes the convention of tagging entries. -/
omit [Scale A] in
theorem inclusionIff (ns : ¬ O s) (sub : Sub H (common G w s U O W q)) :
    (∀ i, incident H i → O i) ↔ ∀ j, ¬H s j := by
  constructor
  · exact fun h j e => ns (h s ⟨j,.inl e⟩)
  rintro no i ⟨j,e|e⟩
  · rcases (endpoints (sub e)).1 with h|rfl
    · exact h
    exact False.elim (no _ e)
  exact (endpoints (sub e)).2.1

/- Synthetic arcs removed by provenance still leave all internal arcs. -/
omit [Scale A] in
theorem internal (ns : ¬ O s) (price : Prices G w s U O W) :
    ∀ i j, tree (Aux G w s U O) q i j → O i →
      common G w s U O W q i j ∧ i ≠ s := by
  intro i j h oi
  have ne : i ≠ s := fun e => ns (e ▸ oi)
  exact ⟨⟨h,(h.1.2.resolve_right (fun e => ne e.1)).2,price.1 i j oi⟩,ne⟩

/- Count even an endpoint-only intersection, one slot per offshoot head. -/
omit [Scale A] in
theorem oneTree (sub : Sub H (tree (Aux G w s U O) q)) (D : Hit.V n)
    (cover : ∀ i, O i → i ∈ D) : AtMost true H D.length := by
  refine ⟨D.map (fun i => (q i,i)),?_,by simp⟩
  intro i j e
  exact .inl (List.mem_map.mpr ⟨j,cover j (sub e).1.1,by rw [(sub e).2]⟩)

end SubsetFT.Intersection
