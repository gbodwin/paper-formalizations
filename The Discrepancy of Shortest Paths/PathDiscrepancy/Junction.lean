import PathDiscrepancy.CrossConnect

/-! Remark 6.4. A removable subdivision vertex belongs to just one original edge. -/
namespace PathDiscrepancy.Grid
open Finset Ordered Drawing
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {K : Finset (Site C)} {E : Finset Edge}
variable {p q r : Site C} {e f : Edge} {B D : Site C → Prop}

structure Protected (ψ : ℕ → R) (E : Finset Edge) (K : Finset (Site C)) : Prop where
  hits : keepsHits ψ E K
  ends : ∀ e ∈ E, ∀ p : Site C, p = mark ψ e p.1 →
    (p.1.val = (e.1.1:R) ∨ p.1.val = (e.1.1:R)+1) → p ∈ K

def along (ψ : ℕ → R) (e : Edge) (p : Site C) : Prop :=
  p = mark ψ e p.1 ∧ (e.1.1:R) ≤ p.1.val ∧ p.1.val ≤ (e.1.1:R)+1

omit [IsStrictOrderedRing R] in
theorem sectionOf.ends (a : sectionOf ψ e B p q) : along ψ e p ∧ along ψ e q :=
  ⟨⟨a.2.1,a.1.1,a.1.2.1.le.trans a.1.2.2⟩,⟨a.2.2.1,a.1.1.trans a.1.2.1.le,a.1.2.2⟩⟩

theorem Protected.inner (g : Protected ψ E K) (out : q ∉ K) (he : e ∈ E)
    (a : along ψ e q) : ∃ t, 0 < t ∧ t < 1 ∧ point ψ e t = xy q := by
  have l := a.2.1.lt_of_ne (fun h => out (g.ends e he q a.1 (.inl h.symm)))
  have u := a.2.2.lt_of_ne (fun h => out (g.ends e he q a.1 (.inr h)))
  refine ⟨q.1.val - e.1.1,sub_pos.mpr l,by linarith,?_⟩
  rw [mark_point]
  exact Prod.ext rfl (congrArg (@Prod.snd C R) a.1.symm)

theorem Protected.unique (g : Protected ψ E K) (out : q ∉ K) (he : e ∈ E)
    (hf : f ∈ E) (a : along ψ e q) (b : along ψ f q) : e = f := by
  by_contra ne
  obtain ⟨t,tl,tu,te⟩ := g.inner out he a
  obtain ⟨u,ul,uu,ue⟩ := g.inner out hf b
  obtain ⟨v,hv,eq⟩ := g.hits e he f hf (xy q) ⟨ne,t,u,tl,tu,ul,uu,te,ue⟩
  exact out ((plane g.hits).injective eq ▸ hv)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem aligned (a : p = mark ψ e p.1) (b : q = mark ψ e q.1)
    (x : p.1.val = q.1.val) : p = q :=
  a.trans ((congrArg (mark ψ e) (Subtype.ext x)).trans b.symm)

omit [IsStrictOrderedRing R] in
theorem sectionOf.incoming (h : sectionOf ψ e B p q) (k : sectionOf ψ e B r q) : p = r := by
  rcases lt_trichotomy p.1.val r.1.val with l|l|l
  · exact (h.2.2.2.2.2 r.1 l k.1.2.1 k.2.2.2.1).elim
  · exact aligned h.2.1 k.2.1 l
  exact (k.2.2.2.2.2 p.1 l h.1.2.1 h.2.2.2.1).elim

omit [IsStrictOrderedRing R] in
theorem sectionOf.outgoing (h : sectionOf ψ e B q p) (k : sectionOf ψ e B q r) : p = r := by
  rcases lt_trichotomy p.1.val r.1.val with l|l|l
  · exact (k.2.2.2.2.2 p.1 h.1.2.1 l h.2.2.2.2.1).elim
  · exact aligned h.2.2.1 k.2.2.1 l
  exact (h.2.2.2.2.2 r.1 k.1.2.1 l k.2.2.2.2.1).elim

end PathDiscrepancy.Grid
